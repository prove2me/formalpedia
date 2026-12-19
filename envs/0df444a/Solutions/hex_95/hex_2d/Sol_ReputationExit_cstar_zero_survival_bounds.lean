-- Prove2me | solution 1 for ReputationExit.cstar_zero_survival_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:29:22.804868+00:00
-- url     : https://prove2.me/submissions/af0bea02-932f-42f0-ba49-f7ad1c58ba9e

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_00.hex_b6.Thm_ReputationExit_cstar_zero_maximizes_limit_value
import Theorems.hex_16.hex_5e.Thm_ReputationExit_commitment_actions_affordable

set_option autoImplicit false



namespace ReputationExit.T2

open MeasureTheory Set Filter

noncomputable section

variable (G : RegimeGame)

lemma tail_le (hpi : Integrable G.p) (hp0 : ∀ θ, 0 ≤ G.p θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η) (T : Set ℝ)
    (hT : MeasurableSet T) (hTη : ∀ θ ∈ T, η ≤ |θ - G.mu|) :
    ∫ θ in T, G.p θ ≤ G.variance / η ^ 2 := by
  have hη2 : 0 < η ^ 2 := by positivity
  have hg : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ / η ^ 2) := hvar.div_const _
  calc ∫ θ in T, G.p θ ≤ ∫ θ in T, (θ - G.mu) ^ 2 * G.p θ / η ^ 2 := by
        refine setIntegral_mono_on hpi.integrableOn hg.integrableOn hT (fun θ hθ => ?_)
        have h1 := hTη θ hθ
        have h2 : η ^ 2 ≤ (θ - G.mu) ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg (θ - G.mu), neg_abs_le (θ - G.mu)]) h1
          rwa [sq_abs] at this
        rw [le_div_iff₀ hη2]
        have := hp0 θ
        nlinarith
    _ ≤ ∫ θ, (θ - G.mu) ^ 2 * G.p θ / η ^ 2 :=
        setIntegral_le_integral hg (Eventually.of_forall (fun θ =>
          div_nonneg (mul_nonneg (sq_nonneg _) (hp0 θ)) hη2.le))
    _ = G.variance / η ^ 2 := by unfold RegimeGame.variance; rw [integral_div]

/-- **Chebyshev bounds on the survival probability** (proof of Theorem 2, pp. 36–37). If the
regime survives every strength `θ ≥ μ - η`, its survival probability is at least
`1 - var(θ)/η²`; if it falls at every strength `θ ≤ μ + η`, the survival probability is at most
`var(θ)/η²`. -/
theorem survival_chebyshev (hpi : Integrable G.p) (hp0 : ∀ θ, 0 ≤ G.p θ)
    (hp1 : ∫ θ, G.p θ = 1) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    {η : ℝ} (hη : 0 < η) (ς : ℝ) (π : ℝ → ℝ) :
    ((∀ θ, G.mu - η ≤ θ → G.attackMass ς π θ ≤ θ) →
        1 - G.variance / η ^ 2 ≤ G.survivalProb ς π) ∧
    ((∀ θ, θ ≤ G.mu + η → θ < G.attackMass ς π θ) →
        G.survivalProb ς π ≤ G.variance / η ^ 2) := by
  constructor
  · intro hsurv
    have h1 : ∫ θ in Ici (G.mu - η), G.p θ ≤ G.survivalProb ς π := by
      unfold RegimeGame.survivalProb
      refine setIntegral_mono_set hpi.integrableOn
        (Eventually.of_forall (fun θ => hp0 θ)) (Eventually.of_forall (fun θ hθ => ?_))
      exact hsurv θ hθ
    have h2 := integral_add_compl (measurableSet_Iio : MeasurableSet (Iio (G.mu - η))) hpi
    rw [compl_Iio, hp1] at h2
    have h3 := tail_le G hpi hp0 hvar hη (Iio (G.mu - η)) measurableSet_Iio (fun θ hθ => by
      have : θ < G.mu - η := hθ
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
    linarith
  · intro hfall
    have h1 : G.survivalProb ς π ≤ ∫ θ in Ioi (G.mu + η), G.p θ := by
      unfold RegimeGame.survivalProb
      refine setIntegral_mono_set hpi.integrableOn
        (Eventually.of_forall (fun θ => hp0 θ)) (Eventually.of_forall (fun θ hθ => ?_))
      by_contra hc
      have : θ ≤ G.mu + η := not_lt.1 hc
      have := hfall θ this
      have h' : G.attackMass ς π θ ≤ θ := hθ
      linarith
    have h3 := tail_le G hpi hp0 hvar hη (Ioi (G.mu + η)) measurableSet_Ioi (fun θ hθ => by
      have : G.mu + η < θ := hθ
      rw [abs_of_pos (by linarith)]; linarith)
    linarith

end

end ReputationExit.T2



namespace ReputationExit.SVBAux

open ReputationExit MeasureTheory Set Filter Topology

theorem mem_Icc (G : RegimeGame) {c : ℝ} (hc : c ∈ G.cstarZero) : c ∈ Icc 0 G.cmax := by
  obtain ⟨ςn, cn, -, hcn, hlim⟩ := hc
  refine isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  obtain ⟨cc, _, hcc⟩ := hcn k
  rw [← hcc]; exact cc.2

theorem tail_eq'' (p : ℝ → ℝ) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) :
    1 - ∫ θ in Iic t, p θ = ∫ θ in Ici t, p θ := by
  have h := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (f := p) (b := t)
    hpi.integrableOn hpi.integrableOn
  rw [integral_Ici_eq_integral_Ioi]
  linarith

theorem tail_lt_one' (p : ℝ → ℝ) (hpc : Continuous p) (hppos : ∀ x, 0 < p x)
    (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) : ∫ θ in Ici t, p θ < 1 := by
  have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := p) (a := t - 1) (b := t)
    hpi.integrableOn hpi.integrableOn
  have hpos : 0 < ∫ x in (t - 1)..t, p x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hpc.intervalIntegrable _ _)
      (fun x _ => hppos x) (by linarith)
  have hle : ∫ θ in Ici (t - 1), p θ ≤ ∫ θ, p θ :=
    setIntegral_le_integral hpi (Eventually.of_forall fun x => (hppos x).le)
  linarith

theorem main (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) :
    (∀ c1 ∈ Set.Icc 0 G.cmax, G.kappa c1 < 1 → ∀ η > 0, 1 / (1 + c1) + η ≤ G.mu →
      G.variance ≤ η ^ 2 / 2 →
      ∀ c ∈ G.cstarZero,
        1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ ≤ 2 * G.variance / (η ^ 2 * (1 - G.kappa c1))) ∧
    (∀ η > 0, (∀ c ∈ Set.Icc 0 G.cmax, G.kappa c < 1 → G.mu + η ≤ 1 / (1 + c)) →
      ∀ c ∈ G.cstarZero, ∫ θ in Set.Ici (1 / (1 + c)), G.p θ ≤ G.variance / η ^ 2) := by
  have hκ' := hκ
  obtain ⟨-, hκm, hκ0, -⟩ := hκ'
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hp0 : ∀ θ, 0 ≤ G.p θ := fun θ => (hppos θ).le
  have hvar0 : 0 ≤ G.variance :=
    integral_nonneg fun θ => mul_nonneg (sq_nonneg _) (hp0 θ)
  have hAff := (commitment_actions_affordable G hκ ς1 hς1 hA3).1
  set S : ℝ → ℝ := fun t => ∫ θ in Set.Ici t, G.p θ with hS
  have hSlt : ∀ t, S t < 1 := fun t => tail_lt_one' G.p hpc hppos hpi hp1 t
  have hS0 : ∀ t, 0 ≤ S t := fun t => integral_nonneg fun θ => hp0 θ
  refine ⟨fun c1 hc1 hκ1 η hη hc1μ hsmall c hc => ?_, fun η hη hgap c hc => ?_⟩
  · -- the deterring action survives with probability `s1 ≥ 1 - var/η²`
    set s1 := S (1 / (1 + c1)) with hs1
    have hlow : 1 - s1 ≤ G.variance / η ^ 2 := by
      rw [hs1, hS]
      simp only
      rw [← tail_eq'' G.p hpi hp1, sub_sub_cancel]
      refine ReputationExit.T2.tail_le G hpi hp0 hvar hη (Iic (1 / (1 + c1))) measurableSet_Iic
        (fun θ hθ => ?_)
      have : θ ≤ 1 / (1 + c1) := hθ
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hη2 : 0 < η ^ 2 := by positivity
    have hv2 : G.variance / η ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ hη2]; linarith
    have hs1h : 1 / 2 ≤ s1 := by linarith
    -- maximality of `c` for `W`
    have hW := cstar_zero_maximizes_limit_value G hκ ς1 hς1 hA3 c hc c1 hc1
    have hcI := mem_Icc G hc
    have hκc0 : 0 ≤ G.kappa c := by
      rw [← hκ0]; exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hcI hcI.1
    set s := S (1 / (1 + c)) with hsdef
    have hsl : s < 1 := hSlt _
    have hs0 : 0 ≤ s := hS0 _
    have hs1l : s1 < 1 := hSlt _
    have hk1 : 0 < 1 - G.kappa c1 := by linarith
    -- `W(c1) ≤ W(c) ≤ s/(1-s)`
    have hWc : s * (1 - G.kappa c) / (1 - s) ≤ s / (1 - s) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith
    have hchain : s1 * (1 - G.kappa c1) / (1 - s1) ≤ s / (1 - s) := le_trans hW hWc
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hchain
    -- `1 - s ≤ (1 - s1) / (s1 (1 - κ1))`
    have hkey : (1 - s) * (s1 * (1 - G.kappa c1)) ≤ 1 - s1 := by nlinarith
    have hpos : 0 < s1 * (1 - G.kappa c1) := by positivity
    have h1 : 1 - s ≤ (1 - s1) / (s1 * (1 - G.kappa c1)) := by
      rw [le_div_iff₀ hpos]; exact hkey
    have h2 : (1 - s1) / (s1 * (1 - G.kappa c1)) ≤
        (G.variance / η ^ 2) / ((1 / 2) * (1 - G.kappa c1)) := by
      apply div_le_div₀ (by positivity) hlow (by positivity)
      exact mul_le_mul_of_nonneg_right hs1h hk1.le
    have h3 : (G.variance / η ^ 2) / ((1 / 2) * (1 - G.kappa c1)) =
        2 * G.variance / (η ^ 2 * (1 - G.kappa c1)) := by
      field_simp
    show 1 - s ≤ _
    linarith
  · have hcI := mem_Icc G hc
    have hgc := hgap c hcI (hAff c hc)
    refine ReputationExit.T2.tail_le G hpi hp0 hvar hη (Ici (1 / (1 + c))) measurableSet_Ici
      (fun θ hθ => ?_)
    have : 1 / (1 + c) ≤ θ := hθ
    rw [abs_of_nonneg (by linarith)]
    linarith

end ReputationExit.SVBAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) :
    (∀ c1 ∈ Set.Icc 0 G.cmax, G.kappa c1 < 1 → ∀ η > 0, 1 / (1 + c1) + η ≤ G.mu →
      G.variance ≤ η ^ 2 / 2 →
      ∀ c ∈ G.cstarZero,
        1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ ≤ 2 * G.variance / (η ^ 2 * (1 - G.kappa c1))) ∧
    (∀ η > 0, (∀ c ∈ Set.Icc 0 G.cmax, G.kappa c < 1 → G.mu + η ≤ 1 / (1 + c)) →
      ∀ c ∈ G.cstarZero, ∫ θ in Set.Ici (1 / (1 + c)), G.p θ ≤ G.variance / η ^ 2) :=
  ReputationExit.SVBAux.main G hκ ς1 hς1 hA3 hvar
