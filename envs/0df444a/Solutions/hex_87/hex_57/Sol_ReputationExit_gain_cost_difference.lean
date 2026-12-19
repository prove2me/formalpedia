-- Prove2me | solution 1 for ReputationExit.gain_cost_difference
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:34:44.630573+00:00
-- url     : https://prove2.me/submissions/e58284ef-b89d-424e-be99-2c9f3798ce95

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

-- ===== part P5A =====


namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

/-- `Q(t) = ∫_{(-∞,t)} q`. -/
def Qc (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ e in Iic t, q e

variable {q : ℝ → ℝ}

lemma Qc_sub (hqi : Integrable q) (a b : ℝ) : Qc q b - Qc q a = ∫ e in a..b, q e :=
  intervalIntegral.integral_Iic_sub_Iic hqi.integrableOn hqi.integrableOn

lemma Qc_cont (hqi : Integrable q) : Continuous (Qc q) := by
  have e : Qc q = fun b => Qc q 0 + ∫ e in (0 : ℝ)..b, q e := by
    funext b; rw [← Qc_sub hqi]; ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hqi.intervalIntegrable) 0)

lemma Qc_strictMono (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) : StrictMono (Qc q) := by
  intro a b hab
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hqi.intervalIntegrable
    (fun x _ => hqpos x) hab
  rw [← Qc_sub hqi] at this; linarith

lemma Qc_nonneg (hqpos : ∀ x, 0 < q x) (t : ℝ) : 0 ≤ Qc q t :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => (hqpos x).le)

lemma Qc_le_one (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1) (t : ℝ) :
    Qc q t ≤ 1 := by
  rw [← hq1]
  exact setIntegral_le_integral hqi (Eventually.of_forall (fun x => (hqpos x).le))

/-- The aggregate attack against a cutoff profile. -/
lemma attack_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

/-- **Regime-change threshold of a cutoff profile.** If every dissident attacks exactly below
the signal `x`, the regime falls (`θ ≤ A(θ)`) exactly at the strengths `θ ≤ θ̂(x)`, and the
threshold `θ̂` is strictly increasing in the cutoff. -/
theorem cutoff_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) :
    ∃ θh : ℝ → ℝ, StrictMono θh ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
  -- `φ_x(θ) = Q((x-θ)/ς) - θ` is continuous and strictly decreasing
  set φ : ℝ → ℝ → ℝ := fun x θ => Qc G.q ((x - θ) / ς) - θ with hφ
  have hanti : ∀ x, StrictAnti (φ x) := by
    intro x a b hab
    have : (x - b) / ς < (x - a) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ]; linarith
  have hcont : ∀ x, Continuous (φ x) := fun x =>
    ((Qc_cont hqi).comp ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
  have hroot : ∀ x, ∃ θ, φ x θ = 0 := by
    intro x
    have h1 : 0 ≤ φ x (-1) := by
      simp only [hφ]; linarith [Qc_nonneg hqpos ((x - -1) / ς)]
    have h2 : φ x 2 ≤ 0 := by
      simp only [hφ]; linarith [Qc_le_one hqi hqpos hq1 ((x - 2) / ς)]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 2 by norm_num)
      (hcont x).continuousOn ⟨h2, h1⟩
    exact ⟨θ, hθ⟩
  choose θh hθh using hroot
  have hiff : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
    intro x θ
    rw [attack_cutoff G hς]
    have : θ ≤ Qc G.q ((x - θ) / ς) ↔ 0 ≤ φ x θ := by
      simp only [hφ]; constructor <;> intro h <;> linarith
    rw [this, ← hθh x]
    exact (hanti x).le_iff_ge
  refine ⟨θh, fun x y hxy => ?_, hiff⟩
  -- `θ̂(x) < θ̂(y)`
  have h1 : φ y (θh x) > 0 := by
    have hx := hθh x
    have : (x - θh x) / ς < (y - θh x) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ] at hx ⊢; linarith
  by_contra hle; push Not at hle
  have := (hanti y).antitone hle
  rw [hθh y] at this; linarith

end

end ReputationExit.P5

-- ===== part P5B =====


namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma pw_int (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    Integrable (G.postWeight ς x) := by
  obtain ⟨hqc, hpc, hqpos, hppos, ⟨Bq, hBq⟩, -, -, -, hpi, -⟩ := hA3
  unfold RegimeGame.postWeight
  refine hpi.mul_bdd (c := Bq) ?_ (Eventually.of_forall (fun θ => ?_))
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const ς)).aestronglyMeasurable
  · have h1 := hBq ⟨(x - θ) / ς, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (hqpos _)]; exact h1

lemma pw_pos (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    0 < ∫ t, G.postWeight ς x t := by
  have hint := pw_int G hς hA3 x
  obtain ⟨hqc, hpc, hqpos, hppos, -⟩ := hA3
  rw [integral_pos_iff_support_of_nonneg (f := G.postWeight ς x)
    (fun t => (mul_pos (hppos t) (hqpos _)).le) hint]
  have : Function.support (G.postWeight ς x) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (hppos t) (hqpos _)).ne'
  rw [this, Measure.measure_univ_pos]; exact NeZero.ne _

lemma pd_int (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    Integrable (G.postDensity ς x) := by
  unfold RegimeGame.postDensity
  exact (pw_int G hς hA3 x).div_const _

lemma pd_one (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    ∫ θ, G.postDensity ς x θ = 1 := by
  unfold RegimeGame.postDensity
  rw [integral_div]
  exact div_self (pw_pos G hς hA3 x).ne'

/-- The gain from attacking is affine in the cost. -/
lemma gain_eq (hς : 0 < ς) (hA3 : G.Assumption3 ς) (c : ℝ) (π : ℝ → ℝ) (x : ℝ)
    (hS : MeasurableSet {θ' | θ' < G.attackMass ς π θ'}) :
    G.gain ς c π x = (1 + c) * (∫ θ, {θ' | θ' < G.attackMass ς π θ'}.indicator (fun _ => (1 : ℝ)) θ *
      G.postDensity ς x θ) - c := by
  unfold RegimeGame.gain
  have hpd := pd_int G hς hA3 x
  set S := {θ' | θ' < G.attackMass ς π θ'}
  have hind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) :=
    hpd.bdd_mul (c := 1) ((measurable_const.indicator hS).aestronglyMeasurable)
      (Eventually.of_forall (fun θ => by
        by_cases h : θ ∈ S <;> simp [Set.indicator, h]))
  have e : (fun θ => ((1 + c) * (S.indicator (fun _ => (1 : ℝ)) θ) - c) * G.postDensity ς x θ) =
      fun θ => (1 + c) * (S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) -
        c * G.postDensity ς x θ := by
    funext θ; ring
  rw [e, integral_sub (hind.const_mul _) (hpd.const_mul _), integral_const_mul,
    integral_const_mul, pd_one G hς hA3 x, mul_one]

/-- **Raising the cost of a failed attack strictly lowers the gain from attacking** against any
cutoff profile (proof of Proposition 5, p. 35: `U(c',x,y) - U(c,x,y) = (c'-c)[F_θ(θ*(y)|x) - 1] < 0`). -/
theorem gain_cost_strict (hς : 0 < ς) (hA3 : G.Assumption3 ς) (y x : ℝ) {c c' : ℝ}
    (hcc : c < c') :
    G.gain ς c' (RegimeGame.cutoff y).1 x < G.gain ς c (RegimeGame.cutoff y).1 x := by
  have hA3' := hA3
  obtain ⟨hqc, hpc, hqpos, hppos, -, -, hqi, hq1, -, -, -, -, -, hpdpos, -⟩ := hA3'
  have hSe : {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} =
      {θ' | θ' < Qc G.q ((y - θ') / ς)} := by
    ext θ; simp only [mem_ofPred_eq, attack_cutoff G hς]
  have hS : MeasurableSet {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} := by
    rw [hSe]
    exact (isOpen_lt continuous_id ((Qc_cont hqi).comp
      ((continuous_const.sub continuous_id).div_const ς))).measurableSet
  rw [gain_eq G hς hA3 c' _ x hS, gain_eq G hς hA3 c _ x hS]
  set S := {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} with hSdef
  set J := ∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ with hJ
  have hpd := pd_int G hς hA3 x
  have hind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) :=
    hpd.bdd_mul (c := 1) ((measurable_const.indicator hS).aestronglyMeasurable)
      (Eventually.of_forall (fun θ => by
        by_cases h : θ ∈ S <;> simp [Set.indicator, h]))
  have hI : J < 1 := by
    have hpos : 0 < ∫ θ in Ici (1 : ℝ), G.postDensity ς x θ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall (fun θ => (hpdpos x θ).le)) hpd.integrableOn]
      have hsupp : Function.support (G.postDensity ς x) = univ := by
        ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpdpos x t).ne'
      rw [hsupp, univ_inter]
      simp
    have hmono : ∫ θ in Ici (1 : ℝ), G.postDensity ς x θ ≤
        ∫ θ, (G.postDensity ς x θ - S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_mono (hpd.indicator measurableSet_Ici) (hpd.sub hind) (fun θ => ?_)
      by_cases h1 : θ ∈ Ici (1 : ℝ)
      · have hnot : θ ∉ S := by
          rw [hSe]; simp only [mem_ofPred_eq, not_lt]
          exact (Qc_le_one hqi hqpos hq1 _).trans h1
        simp [Set.indicator, h1, hnot]
      · have := hpdpos x θ
        by_cases h2 : θ ∈ S
        · simp [Set.indicator, h1, h2]
        · simp [Set.indicator, h1, h2]; linarith
    rw [integral_sub hpd hind, pd_one G hς hA3 x] at hmono
    linarith
  nlinarith

end

end ReputationExit.P5

-- ===== part T4E =====


namespace ReputationExit

open MeasureTheory Set Filter Topology P5

theorem gain_cost_difference_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (y x : ℝ) (θh : ℝ → ℝ)
    (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    (∀ c, G.gain ς c (RegimeGame.cutoff y).1 x = (1 + c) * G.condCdfTheta ς x (θh y) - c) ∧
      ∀ c c', G.gain ς c' (RegimeGame.cutoff y).1 x - G.gain ς c (RegimeGame.cutoff y).1 x =
        (c' - c) * (G.condCdfTheta ς x (θh y) - 1) := by
  have hA3' := hA3
  obtain ⟨hqc, hpc, hqpos, hppos, -, -, hqi, hq1, -, -, -, -, -, hpdpos, -⟩ := hA3'
  set A : ℝ → ℝ := fun θ => G.attackMass ς (RegimeGame.cutoff y).1 θ with hA
  have hAe : ∀ θ, A θ = Qc G.q ((y - θ) / ς) := fun θ => attack_cutoff G hς y θ
  have hAanti : Antitone A := by
    intro a b hab
    rw [hAe, hAe]
    apply (Qc_strictMono hqi hqpos).monotone
    exact div_le_div_of_nonneg_right (by linarith) hς.le
  set S := {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} with hSdef
  have hSe : S = {θ' | θ' < Qc G.q ((y - θ') / ς)} := by
    ext θ; simp only [hSdef, mem_ofPred_eq, attack_cutoff G hς]
  have hS : MeasurableSet S := by
    rw [hSe]
    exact (isOpen_lt continuous_id ((Qc_cont hqi).comp
      ((continuous_const.sub continuous_id).div_const ς))).measurableSet
  have hsub1 : Iio (θh y) ⊆ S := by
    intro θ hθ
    have hle : θ ≤ A θ := (hθh y θ).2 (le_of_lt hθ)
    show θ < A θ
    by_contra hn; push Not at hn
    have h1 : θh y ≤ A (θh y) := (hθh y (θh y)).2 le_rfl
    have h2 : A (θh y) ≤ A θ := hAanti (le_of_lt hθ)
    have : θh y ≤ θ := by linarith
    exact absurd hθ (not_lt.2 this)
  have hsub2 : S ⊆ Iic (θh y) := fun θ hθ => (hθh y θ).1 (le_of_lt hθ)
  have hpd := pd_int G hς hA3 x
  have hnn : 0 ≤ᵐ[volume] G.postDensity ς x := Eventually.of_forall (fun θ => (hpdpos x θ).le)
  have hJ : ∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ =
      G.condCdfTheta ς x (θh y) := by
    have e1 : (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) =
        S.indicator (G.postDensity ς x) := by
      funext θ; by_cases h : θ ∈ S <;> simp [Set.indicator, h]
    rw [e1, integral_indicator hS]
    unfold RegimeGame.condCdfTheta
    apply le_antisymm
    · exact setIntegral_mono_set hpd.integrableOn (ae_restrict_of_ae hnn) (Eventually.of_forall hsub2)
    · rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_mono_set hpd.integrableOn (ae_restrict_of_ae hnn) (Eventually.of_forall hsub1)
  have hform : ∀ c, G.gain ς c (RegimeGame.cutoff y).1 x =
      (1 + c) * G.condCdfTheta ς x (θh y) - c := by
    intro c
    rw [gain_eq G hς hA3 c _ x hS, hJ]
  refine ⟨hform, fun c c' => ?_⟩
  rw [hform c, hform c']; ring

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (y x : ℝ) (θh : ℝ → ℝ)
    (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    (∀ c, G.gain ς c (RegimeGame.cutoff y).1 x = (1 + c) * G.condCdfTheta ς x (θh y) - c) ∧
      ∀ c c', G.gain ς c' (RegimeGame.cutoff y).1 x - G.gain ς c (RegimeGame.cutoff y).1 x =
        (c' - c) * (G.condCdfTheta ς x (θh y) - 1) :=
  ReputationExit.gain_cost_difference_main G hς hA3 y x θh hθh
