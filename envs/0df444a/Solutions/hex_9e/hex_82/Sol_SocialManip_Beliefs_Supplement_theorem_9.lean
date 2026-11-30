-- Prove2me | solution 1 for SocialManip.Beliefs.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:53:44.887801+00:00
-- url     : https://prove2.me/submissions/274a1b12-593f-4218-aafc-38abf5f73ed6

import Mathlib
import Definitions.hex_0f.hex_e7.Def_SocialManip_Beliefs_Setting
import Definitions.hex_fb.hex_95.Def_SocialManip_Beliefs_Supplement_Network
import Definitions.hex_92.hex_b8.Def_SocialManip_Beliefs_Supplement_Game

open MeasureTheory

open SocialManip
open SocialManip.Beliefs
open SocialManip.Beliefs.Supplement

open SocialManip.Beliefs
set_option maxHeartbeats 0

/-- Theorem 9 under the genericity of Theorem 1, and its printed boundary refuted.
(1) Outside a Lebesgue-null set of `(ε, λ, b)`, a network satisfying Assumption 1 is impervious
if and only if the zero vector belongs to the argmax `Γ*` of the principal's integer program
(p. 36); the proof on p. 57 rests on the pinned-down equilibrium play of Theorem 1.
(2) Without genericity the characterization fails. The Bayesian is agent 0; agent 1 gives
weight 1/2 to personal experience and 1/2 to the Bayesian. Every finite-time personal posterior
is strictly between 0 and 1, so the DeGroot always takes the correct action after the first
update. Nevertheless, the printed IP admits r₁ = γ₁ = 1 with profit 1/2. -/
theorem solution :
    (∀ {n : ℕ} (M : Model n), M.Standing → (0 < M.q ∧ M.q < 1) → 0 < M.lamStar →
      ∀ adj : Fin n → Fin n → Prop,
      ∃ Pset : Set (ℝ × ℝ × ℝ), Pset ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.Ioo (-1) 1 ∧
        volume Pset = 0 ∧
        ∀ e l c : ℝ, 0 < e → 0 < l → -1 < c → c < 1 → (e, l, c) ∉ Pset →
          ({ M with ε := e, lam := l, b := c } : Model n).Assumption1 adj →
          (Impervious ({ M with ε := e, lam := l, b := c } : Model n) ↔
            ((fun _ => false, fun _ => false) ∈
              ipArgmax ({ M with ε := e, lam := l, b := c } : Model n)))) ∧
    (let M : Model 2 :=
      { B := {0}
        θ := fun _ => 1 / 2
        α := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 / 2 else 0
        p := fun _ => 3 / 4
        q := 1 / 2
        lam := 1
        lamStar := 1
        ε := 1 / 2
        b := 0 }
    M.Standing ∧ M.GameDomain ∧ M.Assumption1 (fun i j => i ≠ j) ∧
      Impervious M ∧ ((fun _ => false, fun _ => false) ∉ ipArgmax M)) := by
        refine ⟨?_, ?_⟩
        · intro n M hS hq hlS adj
          classical
          let Ebad : Set ℝ := Set.range ((↑) : ℚ → ℝ)
          let Cbad : Set ℝ := Set.range (fun t : Bool × (Fin n → Bool) × Fin n =>
            if t.1 then 1 - 2 * (centrality M.B M.θ M.α (boolVec t.2.1) t.2.2).toReal
            else 2 * (centrality M.B M.θ M.α (boolVec t.2.1) t.2.2).toReal - 1)
          have hE : volume Ebad = 0 := (Set.countable_range _).measure_zero _
          have hC : volume Cbad = 0 := (Set.finite_range _).countable.measure_zero _
          refine ⟨(Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.Ioo (-1) 1) ∩
              ((Ebad ×ˢ (Set.univ : Set (ℝ × ℝ))) ∪ (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ Cbad)),
            Set.inter_subset_left, ?_, ?_⟩
          · apply measure_mono_null Set.inter_subset_right
            apply measure_union_null
            · rw [Measure.volume_eq_prod, Measure.prod_prod, hE, zero_mul]
            · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
                hC, mul_zero, mul_zero]
          · intro e l c he hl hc1 hc2 hP hA
            have heQ : ∀ r : ℚ, (r : ℝ) ≠ e := fun r hr =>
              hP ⟨⟨he, hl, hc1, hc2⟩, Or.inl ⟨⟨r, hr⟩, trivial⟩⟩
            have hcC : ∀ t : Bool × (Fin n → Bool) × Fin n, (if t.1 then 1 - 2 * (centrality M.B M.θ M.α (boolVec t.2.1) t.2.2).toReal
                else 2 * (centrality M.B M.θ M.α (boolVec t.2.1) t.2.2).toReal - 1) ≠ c :=
              fun t ht => hP ⟨⟨he, hl, hc1, hc2⟩, Or.inr ⟨trivial, trivial, ⟨t, ht⟩⟩⟩
            clear hP
            classical
            set M' : Model n := { M with ε := e, lam := l, b := c } with hM'
            set thr : ℝ := (1 - c) / 2 with hthr
            let D : (Fin n → Bool) → Fin n → ℝ := fun x i => (centrality M.B M.θ M.α (boolVec x) i).toReal
            let L : State → State → (Fin n → Bool) → Fin n → ℝ := fun y yh x i =>
              if y = State.R then (if yh = State.R then 1 else 1 - D x i) else (if yh = State.R then D x i else 0)
            have MEAS : ∀ y yh x T i, Measurable (fun ω => beliefR M' y yh x ω T i) := by
              have MEASg : ∀ N : Model n, ∀ y yh x T i, Measurable (fun ω => beliefR N y yh x ω T i) := by
                intro N
                have hnc : ∀ (A : ℕ → Set (Sample n)), (∀ k, MeasurableSet (A k)) →
                    Measurable (fun ω => {k : ℕ | ω ∈ A k}.ncard) := by
                  intro A hA
                  classical
                  have hF : ∀ F : Finset ℕ, MeasurableSet {ω | {k : ℕ | ω ∈ A k} = ↑F} := by
                    intro F
                    have : {ω | {k : ℕ | ω ∈ A k} = ↑F} = ⋂ k, (if k ∈ F then A k else (A k)ᶜ) := by
                      ext ω
                      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.ext_iff, Finset.mem_coe]
                      refine forall_congr' fun k => ?_
                      split_ifs with h <;> simp [h]
                    rw [this]
                    exact MeasurableSet.iInter fun k => by split_ifs; exacts [hA k, (hA k).compl]
                  refine measurable_to_countable' fun m => ?_
                  have : (fun ω => {k : ℕ | ω ∈ A k}.ncard) ⁻¹' {m} =
                      (⋃ F : Finset ℕ, {ω | {k : ℕ | ω ∈ A k} = ↑F ∧ F.card = m}) ∪
                      ((⋃ F : Finset ℕ, {ω | {k : ℕ | ω ∈ A k} = ↑F})ᶜ ∩ {_ω | m = 0}) := by
                    ext ω
                    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
                      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists]
                    constructor
                    · intro h
                      by_cases hfin : {k : ℕ | ω ∈ A k}.Finite
                      · left; exact ⟨hfin.toFinset, by simp, by rw [← h, Set.ncard_eq_toFinset_card _ hfin]⟩
                      · right
                        refine ⟨fun F hF => hfin (hF ▸ F.finite_toSet), ?_⟩
                        rw [← h]; exact Set.Infinite.ncard hfin
                    · rintro (⟨F, hF, hc⟩ | ⟨h1, h2⟩)
                      · rw [hF, Set.ncard_coe_finset, hc]
                      · have hinf : {k : ℕ | ω ∈ A k}.Infinite := fun hfin =>
                          h1 hfin.toFinset (by simp)
                        rw [hinf.ncard, h2]
                  rw [this]
                  refine MeasurableSet.union (MeasurableSet.iUnion fun F => ?_) ?_
                  · by_cases h : F.card = m
                    · simpa [h] using hF F
                    · simp [h]
                  · refine MeasurableSet.inter ?_ ?_
                    · exact (MeasurableSet.iUnion hF).compl
                    · by_cases h : m = 0 <;> simp [h]
                intro y yhat x T i
                have hcA : ∀ j t s, Measurable (fun ω : Sample n => countAt N yhat x ω j t s) := by
                  intro j t s
                  have h1 : Measurable (fun ω : Sample n =>
                      {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.1 N.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard) := by
                    refine hnc _ fun k => MeasurableSet.inter ?_ ?_
                    · exact measurableSet_le (f := fun ω : Sample n => arrivalTime ω.2.1 N.lam k)
                        (g := fun _ => t) (by unfold arrivalTime; fun_prop) measurable_const
                    · exact (show Measurable fun ω : Sample n => ω.1 (j, k) by fun_prop) (measurableSet_singleton s)
                  have h2 : Measurable (fun ω : Sample n =>
                      {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.2 N.lamStar k ≤ t}}.ncard) := by
                    refine hnc _ fun k => ?_
                    exact measurableSet_le (f := fun ω : Sample n => arrivalTime ω.2.2 N.lamStar k)
                        (g := fun _ => t) (by unfold arrivalTime; fun_prop) measurable_const
                  by_cases hc : x j = true ∧ yhat = s
                  · have : (fun ω => countAt N yhat x ω j t s) = fun ω =>
                        {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.1 N.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard +
                        {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.2 N.lamStar k ≤ t}}.ncard := by
                      funext ω; simp only [countAt, if_pos hc]; rfl
                    rw [this]
                    exact (measurable_of_countable (fun z : ℕ × ℕ => z.1 + z.2)).comp (h1.prodMk h2)
                  · have : (fun ω => countAt N yhat x ω j t s) = fun ω =>
                        {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.1 N.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard := by
                      funext ω; simp only [countAt, if_neg hc, add_zero]; rfl
                    rw [this]; exact h1
                have hpers : ∀ j t, Measurable fun ω : Sample n => personalR N yhat x ω j t := by
                  intro j t
                  unfold personalR
                  exact measurable_const.sub ((measurable_of_countable
                    (fun z : ℕ × ℕ => BUS (N.p j) N.q z.1 z.2)).comp ((hcA j t _).prodMk (hcA j t _)))
                have hg : ∀ k j, Measurable fun ω : Sample n => gridBeliefR N y yhat x ω k j := by
                  intro k
                  induction k with
                  | zero => intro j; simp only [gridBeliefR]; exact measurable_const
                  | succ k ih =>
                    intro j
                    by_cases hj : j ∈ N.B
                    · simp only [gridBeliefR, hj, if_true]; exact measurable_const
                    · simp only [gridBeliefR, hj, if_false]
                      exact ((hpers j _).const_mul _).add (Finset.measurable_sum _ fun l _ => (ih l).const_mul _)
                unfold beliefR
                by_cases hi : i ∈ N.B
                · simp only [hi, if_true]; exact measurable_const
                by_cases hT : T ≤ 0
                · simp only [hi, hT, if_true, if_false]; exact measurable_const
                simp only [hi, hT, if_false]
                exact ((hpers i T).const_mul _).add (Finset.measurable_sum _ fun l _ => (hg _ l).const_mul _)
              exact MEASg M'
            have CONV : ∀ y yh x i, i ∉ M.B → ∀ δ > 0, Filter.Tendsto (fun T => (sampleMeasure M' y).real
                {ω | δ ≤ |beliefR M' y yh x ω T i - L y yh x i|}) Filter.atTop (nhds 0) := by
              open Filter Topology ProbabilityTheory in
              classical
              -- limiting personal belief in `R` of agent `i`, given state `y`, report `yh`, targeting `x`
              let uLim : State → State → (Fin n → Bool) → Fin n → ℝ := fun y yh x i =>
                if M.p i = 1 / 2 then 1 - M.q else truth (if x i then yh else y) State.R
              -- the deterministic DeGroot recursion driven by the limiting personal beliefs
              let gLim : State → State → (Fin n → Bool) → ℕ → Fin n → ℝ := fun y yh x =>
                fun k => Nat.rec (motive := fun _ => Fin n → ℝ)
                  (fun i => if i ∈ M.B then truth y State.R else priorOf M.q State.R)
                  (fun _ g i => if i ∈ M.B then truth y State.R else M.θ i * uLim y yh x i + ∑ j, M.α i j * g j) k
              have hlamStar := hlS
              have hαnn : ∀ j ∉ M.B, ∀ l, 0 ≤ M.α j l := hS.2.2.1
              have hθnn : ∀ j ∉ M.B, 0 ≤ M.θ j := hS.2.1
              have hsum1 : ∀ j ∉ M.B, M.θ j + ∑ l, M.α j l = 1 := hS.2.2.2
              have hadj : ∀ i ∉ M.B, ∀ j, adj i j ↔ 0 < M.α i j := hA.2.1
              have hconn : ∀ i j, i ≠ j → Relation.TransGen adj i j := hA.2.2.1
              have hθp : ∀ i ∉ M.B, (0 < M.θ i ↔ 1 / 2 < M.p i) := hA.2.2.2.1
              have hp5 : ∃ i, 1 / 2 < M.p i := hA.2.2.2.2
              have hA1 : ∀ i, M.p i < (M.lamStar + l) / (2 * l) := hA.1
              have AS : ∀ y yh x, ∀ᵐ ω ∂(sampleMeasure M' y), ∀ i, i ∉ M.B → 0 < M.θ i →
                  Tendsto (fun T : ℝ => personalR M' yh x ω i T) atTop
                    (𝓝 (truth (if x i then yh else y) State.R)) := by
                intro y yh x
                have hp := hS.1
                have hq0 := hq.1
                have hq1 := hq.2
                have hlamS := hlamStar
                have hlam : 0 < l := hl

                have hgen : ∀ (ι X : Type) [MeasurableSpace X] (P : ι → Measure X)
                    [∀ i, IsProbabilityMeasure (P i)] (g : ℕ → ι) (_ : Function.Injective g)
                    (_ : ∀ k, P (g k) = P (g 0)) (φ : X → ℝ) (_ : Measurable φ)
                    (_ : Integrable φ (P (g 0))),
                    ∀ᵐ ω ∂(Measure.infinitePi P), Tendsto (fun m : ℕ =>
                      (∑ k ∈ Finset.range m, φ (ω (g k))) / m) atTop (𝓝 (∫ z, φ z ∂(P (g 0)))) := by
                  intro ι X _ P _ g hg hP φ hφ hint
                  have hind := iIndepFun_infinitePi (P := P) (X := fun _ => φ) (fun _ => hφ)
                  have hmap : ∀ k, (Measure.infinitePi P).map (fun ω => φ (ω (g k))) = (P (g 0)).map φ := by
                    intro k
                    rw [← hP k, ← Measure.infinitePi_map_eval P (g k), Measure.map_map hφ (by fun_prop)]
                    rfl
                  have hint0 : Integrable (fun ω : (i : ι) → X => φ (ω (g 0))) (Measure.infinitePi P) := by
                    have := (integrable_map_measure (f := fun ω : (i : ι) → X => ω (g 0)) (g := φ)
                      (by rw [Measure.infinitePi_map_eval P (g 0)]; exact hφ.aestronglyMeasurable)
                      (measurable_pi_apply (g 0)).aemeasurable).1
                    rw [Measure.infinitePi_map_eval P (g 0)] at this
                    exact this hint
                  have h := strong_law_ae_real (μ := Measure.infinitePi P)
                    (fun k ω => φ (ω (g k))) hint0
                    (fun a b hab => hind.indepFun (hg.ne hab))
                    (fun k => ⟨(hφ.comp (measurable_pi_apply (g k))).aemeasurable,
                      (hφ.comp (measurable_pi_apply (g 0))).aemeasurable, by rw [hmap k, hmap 0]⟩)
                  have hmean : ∫ ω, φ (ω (g 0)) ∂(Measure.infinitePi P) = ∫ z, φ z ∂(P (g 0)) := by
                    have := integral_map (μ := Measure.infinitePi P) (φ := fun ω : (i : ι) → X => ω (g 0)) (f := φ)
                      (measurable_pi_apply (g 0)).aemeasurable
                      (by rw [Measure.infinitePi_map_eval P (g 0)]; exact hφ.aestronglyMeasurable)
                    rw [Measure.infinitePi_map_eval P (g 0)] at this
                    exact this.symm
                  rw [hmean] at h
                  exact h
                have hexp_nn : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x := by
                  rw [ae_iff]
                  simp only [not_le]
                  show gammaMeasure 1 1 (Set.Iio 0) = 0
                  rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
                  exact lintegral_gammaPDF_of_nonpos le_rfl
                have hexp_int : Integrable (fun x : ℝ => x) (expMeasure 1) := by
                  show Integrable (fun x : ℝ => x) (volume.withDensity (gammaPDF 1 1))
                  rw [MeasureTheory.integrable_withDensity_iff_integrable_smul' (f := gammaPDF 1 1) (measurable_gammaPDFReal 1 1).ennreal_ofReal
                    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
                  have h2 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
                  have h3 : (fun x : ℝ => (gammaPDF 1 1 x).toReal • x) =
                      Set.indicator (Set.Ioi 0) (fun x : ℝ => Real.exp (-x) * x ^ ((2:ℝ) - 1)) := by
                    funext x
                    simp only [gammaPDF, gammaPDFReal, smul_eq_mul, Set.indicator_apply, Set.mem_Ioi]
                    rcases lt_trichotomy x 0 with h | h | h
                    · simp [not_le.2 h, not_lt.2 h.le]
                    · simp [h]
                    · rw [if_pos h.le, if_pos h, ENNReal.toReal_ofReal (by positivity)]
                      norm_num
                  rw [h3]
                  exact h2.integrable_indicator measurableSet_Ioi
                have hexp_pos : 0 < ∫ x, x ∂(expMeasure 1) := by
                  rw [integral_pos_iff_support_of_nonneg_ae hexp_nn hexp_int]
                  have hsupp : Function.support (fun x : ℝ => x) = {0}ᶜ := by
                    ext x; simp
                  rw [hsupp]
                  have h0 : expMeasure 1 {0} = 0 := by
                    show gammaMeasure 1 1 {0} = 0
                    rw [gammaMeasure]
                    exact withDensity_absolutelyContinuous _ _ (by simp)
                  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
                  rw [prob_compl_eq_one_sub (measurableSet_singleton 0), h0]
                  simp
                have hrenew : ∀ (e : ℕ → ℝ) (μ r ρ : ℝ) (φ : ℕ → Prop) [DecidablePred φ], 0 < μ → 0 < r →
                    Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, e l) / m) atTop (𝓝 μ) →
                    Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, if φ k then (1:ℝ) else 0) / K) atTop (𝓝 ρ) →
                    Tendsto (fun t : ℝ => ({k : ℕ | (∑ l ∈ Finset.range (k + 1), e l) / r ≤ t ∧ φ k}.ncard : ℝ)
                      / t) atTop (𝓝 (r * ρ / μ)) := by
                  intro e μ r ρ φ _ hμ hr hS hC
                  set C : ℕ → ℝ := fun K => ∑ k ∈ Finset.range K, if φ k then (1:ℝ) else 0 with hCdef
                  have hCcard : ∀ K, C K = (((Finset.range K).filter φ).card : ℝ) := by
                    intro K; simp [hCdef, Finset.sum_boole]
                  have hρ : 0 ≤ ρ := ge_of_tendsto' hC fun K => div_nonneg
                    (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
                  have hCcomp : ∀ (g : ℝ → ℕ) (c : ℝ), Tendsto g atTop atTop →
                      Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 c) →
                      Tendsto (fun t => C (g t) / t) atTop (𝓝 (ρ * c)) := by
                    intro g c hg hgc
                    refine ((hC.comp hg).mul hgc).congr fun t => ?_
                    simp only [Function.comp]
                    rcases Nat.eq_zero_or_pos (g t) with h | h
                    · simp [h, hCdef]
                    · have : (g t : ℝ) ≠ 0 := by positivity
                      field_simp
                      rfl
                  set Sx : ℝ → Set ℕ := fun t => {k : ℕ | (∑ l ∈ Finset.range (k + 1), e l) / r ≤ t ∧ φ k}
                    with hSx
                  have hup : ∀ ε, 0 < ε → ε < μ → ∃ M' : ℕ, ∀ t, Sx t ⊆
                      ↑((Finset.range (M' + ⌊(r / (μ - ε)) * t⌋₊ + 1)).filter φ) := by
                    intro ε hε hεμ
                    obtain ⟨M', hM'⟩ := eventually_atTop.1 (hS.eventually (lt_mem_nhds (show μ - ε < μ by linarith)))
                    refine ⟨M', fun t k hk => ?_⟩
                    obtain ⟨hk1, hk2⟩ := hk
                    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
                    refine ⟨?_, hk2⟩
                    by_cases hkM : M' ≤ k + 1
                    · have h1 := hM' (k+1) hkM
                      have hpos : (0:ℝ) < (k+1 : ℕ) := by positivity
                      rw [lt_div_iff₀ hpos] at h1
                      rw [div_le_iff₀ hr] at hk1
                      have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r / (μ - ε)) * t := by
                        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; push_cast at h1 ⊢; linarith only [h1, hk1]
                      have h3 := Nat.le_floor h2
                      omega
                    · omega
                  have hfin : ∀ t, (Sx t).Finite := by
                    obtain ⟨M', hM'⟩ := hup (μ/2) (by linarith) (by linarith)
                    exact fun t => (Finset.finite_toSet _).subset (hM' t)
                  rw [tendsto_order]
                  constructor
                  · intro a ha
                    have hcont : Tendsto (fun ε => r * ρ / (μ + ε)) (𝓝[>] 0) (𝓝 (r * ρ / μ)) := by
                      apply tendsto_nhdsWithin_of_tendsto_nhds
                      have : ContinuousAt (fun ε => r * ρ / (μ + ε)) 0 :=
                        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simp; linarith)
                      simpa using this.tendsto
                    obtain ⟨ε, hε1, hε2⟩ := ((hcont.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
                    change 0 < ε at hε2
                    obtain ⟨M, hM⟩ := eventually_atTop.1 (hS.eventually (gt_mem_nhds (show μ < μ + ε by linarith)))
                    set g : ℝ → ℕ := fun t => ⌊(r / (μ + ε)) * t⌋₊ with hg
                    have hgt : Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 (r / (μ + ε))) :=
                      tendsto_nat_floor_mul_div_atTop (by positivity)
                    have hgtop : Tendsto g atTop atTop :=
                      tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
                    have hlow := (hCcomp g _ hgtop hgt).sub ((tendsto_const_nhds (x := (M:ℝ))).div_atTop tendsto_id)
                    have hlim : a < ρ * (r / (μ + ε)) - 0 := by
                      have h' : a < r * ρ / (μ + ε) := hε1
                      rw [sub_zero]; linarith [show ρ * (r/(μ+ε)) = r*ρ/(μ+ε) by ring]
                    filter_upwards [hlow.eventually (lt_mem_nhds hlim), eventually_gt_atTop (0:ℝ)] with t ht htpos
                    refine lt_of_lt_of_le ht ?_
                    simp only [id, ← sub_div]
                    apply div_le_div_of_nonneg_right _ htpos.le
                    have hsub : ↑((Finset.range (g t)).filter φ \ Finset.range M) ⊆ Sx t := by
                      intro k hk
                      simp only [Finset.coe_sdiff, Finset.coe_filter, Finset.mem_range, Set.mem_diff,
                        Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio, not_lt] at hk
                      obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
                      refine ⟨?_, hk2⟩
                      have h1 := hM (k+1) (by omega)
                      have hpos : (0:ℝ) < (k+1 : ℕ) := by positivity
                      rw [div_lt_iff₀ hpos] at h1
                      rw [div_le_iff₀ hr]
                      have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r / (μ + ε)) * t := by
                        have := Nat.floor_le (show 0 ≤ (r / (μ + ε)) * t by positivity)
                        have h4 : k + 1 ≤ g t := hk1
                        exact le_trans (by exact_mod_cast h4) this
                      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h2
                      push_cast at h1 h2; linarith only [h1, h2]
                    have h5 := Set.ncard_le_ncard hsub (hfin t)
                    rw [Set.ncard_coe_finset] at h5
                    have h6 := Finset.le_card_sdiff (Finset.range M) ((Finset.range (g t)).filter φ)
                    rw [Finset.card_range] at h6
                    rw [hCcard]
                    have : (((Finset.range (g t)).filter φ).card : ℝ) ≤ (Sx t).ncard + M := by
                      exact_mod_cast (by omega : ((Finset.range (g t)).filter φ).card ≤ (Sx t).ncard + M)
                    linarith
                  · intro b hb
                    have hcont : Tendsto (fun ε => r * ρ / (μ - ε)) (𝓝[>] 0) (𝓝 (r * ρ / μ)) := by
                      apply tendsto_nhdsWithin_of_tendsto_nhds
                      have : ContinuousAt (fun ε => r * ρ / (μ - ε)) 0 :=
                        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)
                      simpa using this.tendsto
                    obtain ⟨ε, ⟨hε1, hε3⟩, hε2⟩ := (((hcont.eventually (gt_mem_nhds hb)).and
                      (Ioo_mem_nhdsGT hμ))).and self_mem_nhdsWithin |>.exists
                    change 0 < ε at hε2
                    change 0 < ε ∧ ε < μ at hε3
                    obtain ⟨M', hM'⟩ := hup ε hε2 hε3.2
                    set g : ℝ → ℕ := fun t => M' + ⌊(r / (μ - ε)) * t⌋₊ + 1 with hg
                    have hgt : Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 (0 + r / (μ - ε))) := by
                      have h1 := (tendsto_const_nhds (x := ((M' + 1 : ℕ) : ℝ))).div_atTop tendsto_id
                      have h2 : Tendsto (fun t : ℝ => (⌊(r / (μ - ε)) * t⌋₊ : ℝ) / t) atTop (𝓝 (r / (μ - ε))) :=
                        tendsto_nat_floor_mul_div_atTop (by have := hε3.2; positivity)
                      refine (h1.add h2).congr fun t => ?_
                      simp only [hg, id]; push_cast; ring
                    rw [zero_add] at hgt
                    have hgtop : Tendsto g atTop atTop := by
                      refine tendsto_atTop_mono (fun t => ?_) (tendsto_nat_floor_atTop.comp
                        (tendsto_id.const_mul_atTop (show 0 < r / (μ - ε) by have := hε3.2; positivity)))
                      simp only [hg, Function.comp, id]; omega
                    have hlim : ρ * (r / (μ - ε)) < b := by
                      have h' : r * ρ / (μ - ε) < b := hε1
                      linarith [show ρ * (r/(μ-ε)) = r*ρ/(μ-ε) by ring]
                    filter_upwards [(hCcomp g _ hgtop hgt).eventually (gt_mem_nhds hlim),
                      eventually_gt_atTop (0:ℝ)] with t ht htpos
                    refine lt_of_le_of_lt ?_ ht
                    apply div_le_div_of_nonneg_right _ htpos.le
                    have h5 := Set.ncard_le_ncard (hM' t) (Finset.finite_toSet _)
                    rw [Set.ncard_coe_finset] at h5
                    rw [hCcard]; exact_mod_cast h5
                have hmarks0 : ∀ j : Fin n, ∀ s : State, ∀ᵐ ω1 ∂(Measure.infinitePi fun k : Fin n × ℕ =>
                    bernoulliMeasure State.S State.R (clampProb (organicProbS (M.p k.1) y))),
                    Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, (if ω1 (j, k) = s then (1:ℝ) else 0)) / K)
                      atTop (𝓝 (if s = y then M.p j else 1 - M.p j)) := by
                  intro j s
                  have h := hgen (Fin n × ℕ) State (fun k : Fin n × ℕ =>
                    bernoulliMeasure State.S State.R (clampProb (organicProbS (M.p k.1) y))) (fun k => (j, k))
                    (fun a b h => by simpa using h) (fun k => rfl) (fun z => if z = s then (1:ℝ) else 0)
                    (measurable_of_finite _) (Integrable.of_finite)
                  have hmean : ∫ z, (if z = s then (1:ℝ) else 0) ∂(bernoulliMeasure State.S State.R
                      (clampProb (organicProbS (M.p j) y))) = if s = y then M.p j else 1 - M.p j := by
                    have e1 : (fun z : State => if z = s then (1:ℝ) else 0) = Set.indicator {s} 1 := by
                      funext z; simp [Set.indicator_apply]
                    rw [e1, integral_indicator_one (measurableSet_singleton s)]
                    have hpj := hp j
                    have hcl : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ((clampProb z : unitInterval) : ℝ) = z := by
                      intro z h0 h1; unfold clampProb; rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
                    cases s <;> cases y <;>
                      simp [bernoulliMeasure_real_apply, organicProbS, unitInterval.coe_symm_eq] <;>
                      rw [hcl] <;> linarith

                  rw [hmean] at h
                  exact h
                have hmarks : ∀ᵐ ω ∂(sampleMeasure M' y), ∀ j s, Tendsto (fun K : ℕ =>
                    (∑ k ∈ Finset.range K, (if ω.1 (j, k) = s then (1:ℝ) else 0)) / K) atTop
                      (𝓝 (if s = y then M.p j else 1 - M.p j)) := by
                  have := ae_all_iff.2 fun j => ae_all_iff.2 fun s => hmarks0 j s
                  unfold sampleMeasure
                  exact Measure.quasiMeasurePreserving_fst.ae this
                set μe : ℝ := ∫ x, x ∂(expMeasure 1) with hμe
                have hclk0 : ∀ᵐ e : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1),
                    Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, e l) / (m:ℝ)) atTop (𝓝 μe) :=
                  hgen ℕ ℝ (fun _ => expMeasure 1) id Function.injective_id (fun _ => rfl) id measurable_id
                    hexp_int
                have hclk : ∀ᵐ ω ∂(sampleMeasure M' y),
                    Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, ω.2.1 l) / (m:ℝ)) atTop (𝓝 μe) ∧
                    Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, ω.2.2 l) / (m:ℝ)) atTop (𝓝 μe) := by
                  unfold sampleMeasure
                  have h2 := (Measure.quasiMeasurePreserving_fst.ae hclk0).and
                    (Measure.quasiMeasurePreserving_snd.ae hclk0)
                  exact Measure.quasiMeasurePreserving_snd.ae h2
                filter_upwards [hmarks, hclk] with ω hmk hck
                intro i hi hθpos
                have hp2 : 1/2 < M.p i := (hθp i hi).1 hθpos
                obtain ⟨hp1, hp3⟩ := hp i
                set ρ := (1 - M.p i) / M.p i with hρ
                have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
                have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
                have hO : ∀ s : State, Tendsto (fun t : ℝ =>
                    ({k : ℕ | arrivalTime ω.2.1 l k ≤ t ∧ ω.1 (i, k) = s}.ncard : ℝ) / t) atTop
                    (𝓝 (l * (if s = y then M.p i else 1 - M.p i) / μe)) :=
                  fun s => hrenew ω.2.1 μe l _ (fun k => ω.1 (i, k) = s) hexp_pos hlam hck.1 (hmk i s)
                have hP : Tendsto (fun t : ℝ => ({k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard : ℝ) / t)
                    atTop (𝓝 (M.lamStar * 1 / μe)) := by
                  have h1 : Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K,
                      if (fun _ : ℕ => True) k then (1:ℝ) else 0) / K) atTop (𝓝 1) := by
                    refine tendsto_const_nhds.congr' ?_
                    filter_upwards [eventually_gt_atTop 0] with K hK
                    have : (K:ℝ) ≠ 0 := by positivity
                    simp [this]
                  have := hrenew ω.2.2 μe M.lamStar 1 (fun _ => True) hexp_pos hlamS hck.2 h1
                  simpa [arrivalTime] using this
                -- the dominant state z and the other state o
                set z : State := if x i then yh else y with hz
                set o : State := if z = State.S then State.R else State.S with ho
                have hzo : z ≠ o := by rw [ho]; cases z <;> simp
                have hcnt : ∀ t s, (countAt M' yh x ω i t s : ℝ) =
                    ({k | arrivalTime ω.2.1 l k ≤ t ∧ ω.1 (i, k) = s}.ncard : ℝ) +
                    (if x i = true ∧ yh = s then ({k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard : ℝ) else 0) := by
                  intro t s
                  simp only [countAt]
                  push_cast
                  split_ifs <;> rfl
                have hCs : ∀ s, Tendsto (fun t => (countAt M' yh x ω i t s : ℝ) / t) atTop
                    (𝓝 (l * (if s = y then M.p i else 1 - M.p i) / μe +
                      (if x i = true ∧ yh = s then M.lamStar * 1 / μe else 0))) := by
                  intro s
                  refine Tendsto.congr (fun t => ?_) ((hO s).add (?_ : Tendsto (fun t : ℝ =>
                    (if x i = true ∧ yh = s then ({k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard : ℝ) else 0) / t)
                    atTop _))
                  · rw [hcnt, add_div]
                  · split_ifs
                    · exact hP
                    · simp
                set D : ℝ → ℝ := fun t => (countAt M' yh x ω i t z : ℝ) - countAt M' yh x ω i t o with hD
                set L : ℝ := (l * (if z = y then M.p i else 1 - M.p i) / μe +
                      (if x i = true ∧ yh = z then M.lamStar * 1 / μe else 0)) -
                    (l * (if o = y then M.p i else 1 - M.p i) / μe +
                      (if x i = true ∧ yh = o then M.lamStar * 1 / μe else 0)) with hL
                have hDt : Tendsto (fun t => D t / t) atTop (𝓝 L) :=
                  ((hCs z).sub (hCs o)).congr fun t => by simp only [hD, sub_div]
                have hLpos : 0 < L := by
                  have h1 := hA1 i
                  rw [lt_div_iff₀ (by linarith)] at h1
                  have key : 0 < L * μe := by
                    rw [hL]
                    have hμ : μe ≠ 0 := hexp_pos.ne'
                    cases hxi : x i <;> cases yh <;> cases y <;>
                      simp [hz, ho, hxi] <;> field_simp <;> nlinarith
                  exact (pos_iff_pos_of_mul_pos key).2 hexp_pos
                have hDtop : Tendsto D atTop atTop := by
                  refine (Tendsto.pos_mul_atTop hLpos hDt tendsto_id).congr' ?_
                  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
                  simp only [id]; field_simp
                have hpost : ∀ (a b : ℕ) (w w' : ℝ), 0 < w → 0 < w' →
                    M.p i ^ a * (1 - M.p i) ^ b * w / (M.p i ^ a * (1 - M.p i) ^ b * w +
                      M.p i ^ b * (1 - M.p i) ^ a * w') = 1 / (1 + ρ ^ ((a:ℝ) - b) * (w' / w)) := by
                  intro a b w w' hw hw'
                  rw [Real.rpow_sub hρ0, Real.rpow_natCast, Real.rpow_natCast, hρ, div_pow, div_pow]
                  have : 0 < M.p i := by linarith
                  have : 0 < 1 - M.p i := by linarith
                  field_simp
                set κ : ℝ := if z = State.S then (1 - M.q) / M.q else M.q / (1 - M.q) with hκdef
                have hκ : 0 < κ := by
                  rw [hκdef]; split_ifs
                  exacts [div_pos (sub_pos.2 hq1) hq0, div_pos hq0 (sub_pos.2 hq1)]
                have hlim1 : Tendsto (fun t => 1 / (1 + ρ ^ (D t) * κ)) atTop (𝓝 1) := by
                  have h1 := (tendsto_rpow_atTop_of_base_lt_one ρ (by linarith) hρ1).comp hDtop
                  have h2 := (tendsto_const_nhds (x := (1:ℝ))).div
                    (tendsto_const_nhds.add (h1.mul_const κ)) (by norm_num : (1:ℝ) + 0 * κ ≠ 0)
                  rw [show (1:ℝ) / (1 + 0 * κ) = 1 by simp] at h2
                  exact h2
                have hpi : 0 < M.p i := by linarith
                have hpi' : 0 < 1 - M.p i := by linarith
                have hq1' : 0 < 1 - M.q := by linarith
                cases hzS : z
                · -- z = S: BUS → 1, personal → 0
                  have hoR : o = State.R := by rw [ho, hzS]; rfl
                  have hfp : ∀ t, personalR M' yh x ω i t = 1 - 1 / (1 + ρ ^ (D t) * κ) := by
                    intro t
                    simp only [personalR, BUS, hD, hκdef, hzS, hoR, if_true]
                    rw [← hpost _ _ _ _ hq0 hq1']
                  have := (tendsto_const_nhds (x := (1:ℝ))).sub hlim1
                  rw [sub_self] at this
                  simp only [truth]
                  simpa [hfp] using this
                · have hoS : o = State.S := by rw [ho, hzS]; rfl
                  have hfp : ∀ t, personalR M' yh x ω i t = 1 / (1 + ρ ^ (D t) * κ) := by
                    intro t
                    simp only [personalR, BUS, hD, hκdef, hzS, hoS, reduceCtorEq, if_false]
                    rw [← hpost _ _ _ _ hq1' hq0]
                    have hA : 0 < M.p i ^ countAt M' yh x ω i t State.S *
                      (1 - M.p i) ^ countAt M' yh x ω i t State.R * M.q := by positivity
                    have hB : 0 < M.p i ^ countAt M' yh x ω i t State.R *
                      (1 - M.p i) ^ countAt M' yh x ω i t State.S * (1 - M.q) := by positivity
                    have key : ∀ X Y : ℝ, 0 < X → 0 < Y → 1 - X / (X + Y) = Y / (Y + X) := by
                      intro X Y hX hY; rw [add_comm Y X]; field_simp; ring
                    exact key _ _ hA hB
                  simp only [truth, if_true]
                  simpa [hfp] using hlim1

              have CONTR : ∀ e δ : ℕ → Fin n → ℝ, (∀ k, ∀ j ∈ M.B, e k j = 0) →
                  (∀ k, ∀ j ∉ M.B, e (k+1) j = δ (k+1) j + ∑ l, M.α j l * e k l) →
                  (∀ j ∉ M.B, Tendsto (fun l => δ l j) atTop (𝓝 0)) →
                  ∀ j, Tendsto (fun k => e k j) atTop (𝓝 0) := by
                clear * - hαnn hθnn hsum1 hadj hconn hθp hp5
                intro e δ heB hrec hδ
                have hsα : ∀ j ∉ M.B, ∑ l, M.α j l ≤ 1 := fun j hj => by linarith [hsum1 j hj, hθnn j hj]
                have hbound : ∀ k, ∀ j ∉ M.B, |e (k+1) j| ≤ |δ (k+1) j| + ∑ l, M.α j l * |e k l| := by
                  intro k j hj
                  rw [hrec k j hj]
                  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [abs_mul, abs_of_nonneg (hαnn j hj l)]
                let H : ℕ → ℝ → ℝ → Prop := fun k E η =>
                  (∀ j, |e k j| ≤ E) ∧ (∀ l, k < l → ∀ j ∉ M.B, |δ l j| ≤ η)
                have hsumle : ∀ j ∉ M.B, ∀ k (c : ℝ), 0 ≤ c → (∀ l, |e k l| ≤ c) → ∑ l, M.α j l * |e k l| ≤ c := by
                  intro j hj k c hc hl
                  calc ∑ l, M.α j l * |e k l| ≤ ∑ l, M.α j l * c :=
                        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hl l) (hαnn j hj l)
                    _ = (∑ l, M.α j l) * c := by rw [Finset.sum_mul]
                    _ ≤ c := mul_le_of_le_one_left hc (hsα j hj)
                have hGen : ∀ k E η, 0 ≤ E → 0 ≤ η → H k E η → ∀ m : ℕ, ∀ j, |e (k+m) j| ≤ m * η + E := by
                  intro k E η hE hη hH m
                  induction m with
                  | zero => intro j; simpa using hH.1 j
                  | succ m ih =>
                    intro j
                    by_cases hj : j ∈ M.B
                    · rw [heB _ _ hj]; simp; positivity
                    · have h1 := hbound (k+m) j hj
                      have h2 := hH.2 (k + m + 1) (by omega) j hj
                      have h3 := hsumle j hj (k+m) (m * η + E) (by positivity) ih
                      show |e (k + m + 1) j| ≤ _
                      push_cast
                      linarith
                let Q : Fin n → Prop := fun i => ∃ m₀ : ℕ, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
                  ∀ k E η, 0 ≤ E → 0 ≤ η → H k E η → ∀ m : ℕ, m₀ ≤ m → |e (k+m) i| ≤ m * η + ρ * E
                have QB : ∀ i ∈ M.B, Q i := by
                  intro i hi
                  refine ⟨0, 0, le_refl _, zero_lt_one, fun k E η hE hη _ m _ => ?_⟩
                  rw [heB _ _ hi]; simp; positivity
                obtain ⟨js, hjs⟩ := hp5
                have Qs : Q js := by
                  by_cases hb : js ∈ M.B
                  · exact QB js hb
                  have hθ : 0 < M.θ js := ((hθp js hb).2 hjs)
                  have h1 := hsum1 js hb
                  refine ⟨1, 1 - M.θ js, by linarith [hαnn js hb, Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => hαnn js hb l)], by linarith,
                    fun k E η hE hη hH m hm => ?_⟩
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                  have hb1 := hbound (k+m') js hb
                  have h2 := hH.2 (k + m' + 1) (by omega) js hb
                  have hg := hGen k E η hE hη hH m'
                  have h3 : ∑ l, M.α js l * |e (k + m') l| ≤ (1 - M.θ js) * (m' * η + E) := by
                    calc ∑ l, M.α js l * |e (k + m') l| ≤ ∑ l, M.α js l * (m' * η + E) :=
                          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hg l) (hαnn js hb l)
                      _ = (1 - M.θ js) * (m' * η + E) := by rw [← Finset.sum_mul]; congr 1; linarith
                  show |e (k + m' + 1) js| ≤ _
                  push_cast
                  have : (1 - M.θ js) * (m' * η) ≤ m' * η := by
                    have : 0 ≤ (m' : ℝ) * η := by positivity
                    nlinarith
                  nlinarith
                have Qstep : ∀ i j, adj i j → Q j → Q i := by
                  intro i j hij hQj
                  by_cases hi : i ∈ M.B
                  · exact QB i hi
                  have hα : 0 < M.α i j := (hadj i hi j).1 hij
                  obtain ⟨m₀, ρ, hρ0, hρ1, hb⟩ := hQj
                  have hαle : M.α i j ≤ 1 := by
                    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => hαnn i hi l) (Finset.mem_univ j)
                    linarith [hsα i hi]
                  refine ⟨m₀ + 1, 1 - M.α i j * (1 - ρ), ?_, ?_, fun k E η hE hη hH m hm => ?_⟩
                  · nlinarith
                  · nlinarith
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                  have hb1 := hbound (k+m') i hi
                  have h2 := hH.2 (k + m' + 1) (by omega) i hi
                  have hg := hGen k E η hE hη hH m'
                  have hj := hb k E η hE hη hH m' (by omega)
                  have hsingle : M.α i j * (m' * η + E - |e (k + m') j|) ≤
                      ∑ l, M.α i l * (m' * η + E - |e (k + m') l|) :=
                    Finset.single_le_sum (f := fun l => M.α i l * (m' * η + E - |e (k + m') l|))
                      (fun l _ => mul_nonneg (hαnn i hi l) (by linarith [hg l])) (Finset.mem_univ j)
                  have hsplit : ∑ l, M.α i l * (m' * η + E - |e (k + m') l|) =
                      (∑ l, M.α i l) * (m' * η + E) - ∑ l, M.α i l * |e (k + m') l| := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun l _ => by ring
                  have hmul : (∑ l, M.α i l) * (m' * η + E) ≤ m' * η + E :=
                    mul_le_of_le_one_left (by positivity) (hsα i hi)
                  have hk : M.α i j * ((1 - ρ) * E) ≤ M.α i j * (m' * η + E - |e (k + m') j|) :=
                    mul_le_mul_of_nonneg_left (by linarith) hα.le
                  show |e (k + m' + 1) i| ≤ _
                  push_cast
                  nlinarith
                have Qall : ∀ i, Q i := by
                  intro i
                  by_cases h : i = js
                  · rw [h]; exact Qs
                  · have htg := hconn i js h
                    exact Relation.TransGen.head_induction_on htg (fun hij => Qstep _ _ hij Qs)
                      (fun hac _ hc => Qstep _ _ hac hc)
                choose m₀ ρ hρ0 hρ1 hQ using Qall
                obtain ⟨ρs, hρs0, hρs1, hρs⟩ : ∃ ρs : ℝ, 0 ≤ ρs ∧ ρs < 1 ∧ ∀ i, ρ i ≤ ρs := by
                  rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h | h
                  · exact ⟨0, le_refl _, zero_lt_one, fun i => absurd (Finset.mem_univ i) (by rw [h]; simp)⟩
                  · obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ ρ h
                    exact ⟨ρ i0, hρ0 i0, hρ1 i0, fun i => hi0 i (Finset.mem_univ i)⟩
                set N : ℕ := ∑ i, m₀ i + 1 with hNdef
                have hC : ∀ k E η, 0 ≤ E → 0 ≤ η → H k E η → ∀ j, |e (k+N) j| ≤ N * η + ρs * E := by
                  intro k E η hE hη hH j
                  have hm : m₀ j ≤ N := by
                    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => Nat.zero_le (m₀ l)) (Finset.mem_univ j)
                    omega
                  have := hQ j k E η hE hη hH N hm
                  have : ρ j * E ≤ ρs * E := mul_le_mul_of_nonneg_right (hρs j) hE
                  linarith
                have he0 : ∀ j, Tendsto (fun k => e k j) atTop (𝓝 0) := by
                  intro j
                  rw [Metric.tendsto_atTop]
                  intro ε hε
                  have hNpos : (0:ℝ) < N := by positivity
                  set η := ε * (1 - ρs) / (4 * N) with hηdef
                  have hη : 0 < η := by
                    have : 0 < 1 - ρs := by linarith
                    positivity
                  have hev : ∀ᶠ l in atTop, ∀ j, j ∉ M.B → |δ l j| ≤ η := by
                    rw [eventually_all]
                    intro j
                    by_cases hj : j ∉ M.B
                    · filter_upwards [Metric.tendsto_nhds.1 (hδ j hj) η hη] with l hl
                      intro _
                      rw [Real.dist_eq, sub_zero] at hl
                      exact hl.le
                    · exact Eventually.of_forall fun _ h => absurd h hj
                  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
                  set E0 := ∑ j, |e k0 j| with hE0
                  have hE0nn : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
                  have h1ρ : 0 < 1 - ρs := by linarith
                  let F : ℕ → ℝ := fun s => ρs ^ s * E0 + N * η / (1 - ρs)
                  have hFnn : ∀ s, 0 ≤ F s := fun s => by
                    have : 0 ≤ ρs ^ s := pow_nonneg hρs0 s
                    positivity
                  have hHδ : ∀ k, k0 ≤ k → ∀ l, k < l → ∀ j ∉ M.B, |δ l j| ≤ η :=
                    fun k hk l hl j hj => hk0 l (by omega) j hj
                  have hiter : ∀ s, ∀ j, |e (k0 + s * N) j| ≤ F s := by
                    intro s
                    induction s with
                    | zero =>
                      intro j
                      simp only [zero_mul, add_zero, F, pow_zero, one_mul]
                      have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => abs_nonneg (e k0 l)) (Finset.mem_univ j)
                      have : 0 ≤ (N:ℝ) * η / (1 - ρs) := by positivity
                      linarith
                    | succ s ih =>
                      intro j
                      have hk : k0 + (s + 1) * N = (k0 + s * N) + N := by ring
                      rw [hk]
                      have := hC (k0 + s * N) (F s) η (hFnn s) hη.le ⟨ih, hHδ _ (by omega)⟩ j
                      refine this.trans (le_of_eq ?_)
                      simp only [F]
                      field_simp
                      ring
                  obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (E0 + 1)) by positivity) hρs1
                  refine ⟨k0 + t0 * N, fun k hk => ?_⟩
                  rw [Real.dist_eq, sub_zero]
                  obtain ⟨s, hsdef⟩ : ∃ s, s = (k - k0) / N := ⟨_, rfl⟩
                  obtain ⟨r, hrdef⟩ : ∃ r, r = (k - k0) % N := ⟨_, rfl⟩
                  have hkdec : k = (k0 + s * N) + r := by
                    have := Nat.div_add_mod' (k - k0) N
                    rw [← hsdef, ← hrdef] at this
                    omega
                  have hNp : 0 < N := by omega
                  have hs : t0 ≤ s := by
                    rw [hsdef, Nat.le_div_iff_mul_le hNp]
                    omega
                  have hrN : r < N := hrdef ▸ Nat.mod_lt _ hNp
                  have h1 := hGen (k0 + s * N) (F s) η (hFnn s) hη.le ⟨hiter s, hHδ _ (by omega)⟩ r j
                  rw [← hkdec] at h1
                  have hpow : ρs ^ s ≤ ρs ^ t0 := pow_le_pow_of_le_one hρs0 hρs1.le hs
                  have hA1 : ρs ^ s * E0 < ε / 2 := by
                    have : ρs ^ t0 * (E0 + 1) < ε / 2 := by
                      rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * (E0 + 1))] at ht0
                      linarith
                    have : ρs ^ s * E0 ≤ ρs ^ t0 * (E0 + 1) := by
                      have : 0 ≤ ρs ^ s := pow_nonneg hρs0 s
                      nlinarith
                    linarith
                  have hA2 : (N:ℝ) * η / (1 - ρs) = ε / 4 := by
                    rw [hηdef]; field_simp
                  have hA3 : (r:ℝ) * η ≤ ε / 4 := by
                    have : (r:ℝ) ≤ N := by exact_mod_cast hrN.le
                    have : (r:ℝ) * η ≤ N * η := mul_le_mul_of_nonneg_right this hη.le
                    have : (N:ℝ) * η = ε * (1 - ρs) / 4 := by rw [hηdef]; field_simp
                    nlinarith
                  simp only [F] at h1
                  linarith
                exact he0
              have FIX : ∀ r : Fin n → ℝ, ∃ v : Fin n → ℝ, ∀ i,
                  v i = if i ∈ M.B then r i else r i + ∑ j, M.α i j * v j := by
                intro r
                let Wd : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i ∈ M.B then 0 else M.α i j
                have hWd : ∀ (w : Fin n → ℝ) i, (Wd.mulVec w) i = if i ∈ M.B then 0 else ∑ j, M.α i j * w j := by
                  intro w i
                  simp only [Matrix.mulVec, dotProduct, Wd, Matrix.of_apply]
                  split_ifs <;> simp
                have hker : ∀ w : Fin n → ℝ, (1 - Wd).mulVec w = 0 → w = 0 := by
                  intro w hw
                  have hw' : ∀ i, w i = (Wd.mulVec w) i := by
                    intro i
                    have := congrFun hw i
                    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
                    exact this
                  funext i
                  have h := CONTR (fun _ => w) (fun _ _ => 0) (fun k j hj => by
                      rw [hw' j, hWd, if_pos hj]) (fun k j hj => by
                      simp only [zero_add]; rw [hw' j, hWd, if_neg hj]) (fun _ _ => tendsto_const_nhds) i
                  exact tendsto_nhds_unique tendsto_const_nhds h
                have hinj : Function.Injective (1 - Wd).mulVec := fun a b h =>
                  sub_eq_zero.1 (hker _ (by rw [Matrix.mulVec_sub, h, sub_self]))
                have hsurj := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
                obtain ⟨v, hv⟩ := hsurj r
                refine ⟨v, fun i => ?_⟩
                have := congrFun hv i
                rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hWd] at this
                by_cases hi : i ∈ M.B
                · rw [if_pos hi] at this ⊢; linarith
                · rw [if_neg hi] at this ⊢; linarith
              have FIX' : ∀ y yh x, ∃ v : Fin n → ℝ, ∀ i, v i = if i ∈ M.B then truth y State.R
                  else M.θ i * uLim y yh x i + ∑ j, M.α i j * v j := by
                intro y yh x
                obtain ⟨v, hv⟩ := FIX (fun i => if i ∈ M.B then truth y State.R else M.θ i * uLim y yh x i)
                refine ⟨v, fun i => ?_⟩
                rw [hv i]
                by_cases hi : i ∈ M.B
                · rw [if_pos hi, if_pos hi, if_pos hi]
                · rw [if_neg hi, if_neg hi, if_neg hi]
              choose vF hvF using FIX'
              have gB : ∀ y yh x k, ∀ j ∈ M.B, gLim y yh x k j = truth y State.R := by
                intro y yh x k j hj
                cases k
                · show (if j ∈ M.B then truth y State.R else priorOf M.q State.R) = _
                  rw [if_pos hj]
                · show (if j ∈ M.B then truth y State.R else _) = _
                  rw [if_pos hj]
              have gS : ∀ y yh x k, ∀ j ∉ M.B, gLim y yh x (k+1) j =
                  M.θ j * uLim y yh x j + ∑ l, M.α j l * gLim y yh x k l := by
                intro y yh x k j hj
                show (if j ∈ M.B then truth y State.R else _) = _
                rw [if_neg hj]
              have GCONV : ∀ y yh x i, Tendsto (fun k => gLim y yh x k i) atTop (𝓝 (vF y yh x i)) := by
                intro y yh x i
                have h := CONTR (fun k j => gLim y yh x k j - vF y yh x j) (fun _ _ => 0) ?_ ?_
                  (fun _ _ => tendsto_const_nhds) i
                · have := h.add_const (vF y yh x i)
                  simp only [sub_add_cancel, zero_add] at this
                  exact this
                · intro k j hj
                  rw [hvF y yh x j, if_pos hj, gB y yh x k j hj, sub_self]
                · intro k j hj
                  rw [hvF y yh x j, if_neg hj, gS y yh x k j hj, zero_add, add_sub_add_left_eq_sub,
                    ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun l _ => by ring
              have DET : ∀ y yh x (ω : Sample n), (∀ i, i ∉ M.B → 0 < M.θ i →
                  Tendsto (fun T : ℝ => personalR M' yh x ω i T) atTop (𝓝 (uLim y yh x i))) →
                  ∀ i, i ∉ M.B → Tendsto (fun T => beliefR M' y yh x ω T i) atTop (𝓝 (vF y yh x i)) := by
                intro y yh x ω hP i hi
                have hδ : ∀ j ∉ M.B, Tendsto (fun k : ℕ =>
                    M.θ j * (personalR M' yh x ω j (k:ℝ) - uLim y yh x j)) atTop (𝓝 0) := by
                  intro j hj
                  rcases (hθnn j hj).eq_or_lt with h0 | hpos
                  · simp only [← h0, zero_mul]; exact tendsto_const_nhds
                  · have := (((hP j hj hpos).comp tendsto_natCast_atTop_atTop).sub_const
                      (uLim y yh x j)).const_mul (M.θ j)
                    rw [sub_self, mul_zero] at this
                    exact this
                have he := CONTR (fun k j => gridBeliefR M' y yh x ω k j - gLim y yh x k j)
                  (fun k j => M.θ j * (personalR M' yh x ω j (k:ℝ) - uLim y yh x j)) ?_ ?_ hδ
                · have hgl : ∀ j, Tendsto (fun k => gridBeliefR M' y yh x ω k j) atTop (𝓝 (vF y yh x j)) := by
                    intro j
                    have := (he j).add (GCONV y yh x j)
                    simp only [zero_add, sub_add_cancel] at this
                    exact this
                  have hidx : Tendsto (fun T : ℝ => ⌈T⌉₊ - 1) atTop atTop :=
                    (tendsto_sub_atTop_nat 1).comp tendsto_nat_ceil_atTop
                  have hθP : Tendsto (fun T : ℝ => M.θ i * personalR M' yh x ω i T) atTop
                      (𝓝 (M.θ i * uLim y yh x i)) := by
                    rcases (hθnn i hi).eq_or_lt with h0 | hpos
                    · simp only [← h0, zero_mul]; exact tendsto_const_nhds
                    · exact (hP i hi hpos).const_mul _
                  have hsl : Tendsto (fun T : ℝ => ∑ j, M.α i j * gridBeliefR M' y yh x ω (⌈T⌉₊ - 1) j) atTop
                      (𝓝 (∑ j, M.α i j * vF y yh x j)) :=
                    tendsto_finsetSum _ fun j _ => ((hgl j).comp hidx).const_mul _
                  have hlim := hθP.add hsl
                  rw [hvF y yh x i, if_neg hi]
                  refine hlim.congr' ?_
                  filter_upwards [eventually_gt_atTop 0] with T hT
                  simp only [beliefR, if_neg (show i ∉ M'.B from hi), if_neg (not_le.2 hT)]
                  rfl
                · intro k j hj
                  have h1 : gridBeliefR M' y yh x ω k j = truth y State.R := by
                    cases k <;> simp only [gridBeliefR, if_pos (show j ∈ M'.B from hj)]
                  rw [h1, gB y yh x k j hj, sub_self]
                · intro k j hj
                  have e2 : gridBeliefR M' y yh x ω (k+1) j = M.θ j * personalR M' yh x ω j ((k+1 : ℕ) : ℝ) +
                      ∑ l, M.α j l * gridBeliefR M' y yh x ω k l := by
                    simp only [gridBeliefR, if_neg (show j ∉ M'.B from hj)]
                    rfl
                  rw [e2, gS y yh x k j hj, mul_sub]
                  have hs : ∑ l, M.α j l * (gridBeliefR M' y yh x ω k l - gLim y yh x k l) =
                      ∑ l, M.α j l * gridBeliefR M' y yh x ω k l - ∑ l, M.α j l * gLim y yh x k l := by
                    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
                  rw [hs]; ring
              let ws : ℕ → Fin n → Fin n → ℝ := fun ℓ i j => ∑ v : Fin (ℓ + 1) → Fin n,
                if v 0 = i ∧ v (Fin.last ℓ) = j ∧ IsAvoidingWalk M.B M.α ℓ v then walkWeight M.α ℓ v else 0
              have W0 : ∀ i j, ws 0 i j = if i ∈ M.B then 0 else if i = j then 1 else 0 := by
                intro i j
                simp only [ws]
                rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
                have hu : ∀ (x : Fin n) (k : Fin 1), (Equiv.funUnique (Fin 1) (Fin n)).symm x k = x := fun x k => rfl
                simp only [IsAvoidingWalk, walkWeight, Finset.univ_eq_empty, Finset.prod_empty, hu, Fin.isValue,
                  IsEmpty.forall_iff, and_true]
                by_cases hi : i ∈ M.B
                · rw [if_pos hi]
                  exact Finset.sum_eq_zero fun x _ => if_neg fun h => h.2.2 0 (by rw [h.1]; exact hi)
                · rw [if_neg hi, Finset.sum_eq_single i]
                  · rcases eq_or_ne i j with rfl | hij <;> simp [*]
                  · intro b _ hb; exact if_neg fun h => hb h.1
                  · simp
              have hcons : ∀ ℓ (a : Fin n) (t : Fin (ℓ + 1) → Fin n),
                  IsAvoidingWalk M.B M.α (ℓ + 1) (Fin.cons a t) ↔
                    (a ∉ M.B ∧ 0 < M.α a (t 0)) ∧ IsAvoidingWalk M.B M.α ℓ t := by
                intro ℓ a t
                simp only [IsAvoidingWalk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
                  Fin.castSucc_zero, Fin.castSucc_succ]
                tauto
              have hwcons : ∀ ℓ (a : Fin n) (t : Fin (ℓ + 1) → Fin n),
                  walkWeight M.α (ℓ + 1) (Fin.cons a t) = M.α a (t 0) * walkWeight M.α ℓ t := by
                intro ℓ a t
                simp only [walkWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
                  Fin.castSucc_zero, Fin.castSucc_succ]
              have W1 : ∀ ℓ i j, ws (ℓ + 1) i j = if i ∈ M.B then 0 else ∑ k, M.α i k * ws ℓ k j := by
                intro ℓ i j
                simp only [ws]
                rw [← (Fin.consEquiv fun _ : Fin (ℓ + 2) => Fin n).sum_comp, Fintype.sum_prod_type]
                have hce : ∀ a t, (Fin.consEquiv fun _ : Fin (ℓ + 2) => Fin n) (a, t) = Fin.cons a t :=
                  fun a t => rfl
                simp only [hce, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, hcons, hwcons]
                by_cases hi : i ∈ M.B
                · rw [if_pos hi]
                  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun t _ => if_neg ?_
                  rintro ⟨rfl, -, ⟨h, -⟩, -⟩; exact h hi
                · rw [if_neg hi]
                  let F : (Fin (ℓ + 1) → Fin n) → ℝ := fun t =>
                    if t (Fin.last ℓ) = j ∧ IsAvoidingWalk M.B M.α ℓ t then M.α i (t 0) * walkWeight M.α ℓ t else 0
                  calc _ = ∑ a : Fin n, ∑ t : Fin (ℓ + 1) → Fin n, if a = i then F t else 0 := by
                        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
                        by_cases ha : a = i
                        · subst ha
                          simp only [F, if_true, hi, not_false_eq_true, true_and]
                          by_cases hc : t (Fin.last ℓ) = j ∧ IsAvoidingWalk M.B M.α ℓ t
                          · rw [if_pos hc]
                            rcases (hαnn a hi (t 0)).lt_or_eq with hp | hp
                            · rw [if_pos ⟨hc.1, hp, hc.2⟩]
                            · rw [if_neg (fun h => (h.2.1.ne hp)), ← hp, zero_mul]
                          · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2⟩)]
                        · rw [if_neg ha, if_neg (fun h => ha h.1)]
                    _ = ∑ t : Fin (ℓ + 1) → Fin n, F t := by
                        rw [Finset.sum_comm]; simp
                    _ = _ := by
                        simp only [Finset.mul_sum]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun t _ => ?_
                        simp only [F, mul_ite, mul_zero]
                        rw [Finset.sum_eq_single (t 0)]
                        · by_cases hc : t (Fin.last ℓ) = j ∧ IsAvoidingWalk M.B M.α ℓ t
                          · rw [if_pos hc, if_pos ⟨rfl, hc⟩]
                          · rw [if_neg hc, if_neg (fun h => hc h.2)]
                        · intro b _ hb; exact if_neg fun h => hb h.1.symm
                        · simp
              have wsnn : ∀ ℓ i j, 0 ≤ ws ℓ i j := by
                intro ℓ i j
                refine Finset.sum_nonneg fun v _ => ?_
                split_ifs with h
                · exact Finset.prod_nonneg fun k _ => (h.2.2.2 k).le
                · exact le_rfl
              have wsB : ∀ ℓ i j, j ∈ M.B → ws ℓ i j = 0 := by
                intro ℓ i j hj
                exact Finset.sum_eq_zero fun v _ => if_neg fun h => h.2.2.1 (Fin.last ℓ) (by rw [h.2.1]; exact hj)
              have AWS : ∀ i j, avoidingWalkSum M.B M.α i j = ∑' ℓ, ENNReal.ofReal (ws ℓ i j) := by
                intro i j
                unfold avoidingWalkSum
                congr 1
                funext ℓ
                rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg]
                · refine Finset.sum_congr rfl fun v _ => ?_
                  by_cases h : (v 0 = i ∧ v (Fin.last ℓ) = j ∧ IsAvoidingWalk M.B M.α ℓ v)
                  · rw [if_pos h, if_pos h]
                  · rw [if_neg h, if_neg h, ENNReal.ofReal_zero]
                · intro v _
                  split_ifs with h
                  · exact Finset.prod_nonneg fun k _ => (h.2.2.2 k).le
                  · exact le_rfl
              have CENT : ∀ x : Fin n → Bool, ∃ w : Fin n → ℝ, (∀ i ∈ M.B, w i = 0) ∧
                  (∀ i ∉ M.B, w i = M.θ i * boolVec x i + ∑ j, M.α i j * w j) ∧ (∀ i, D x i = w i) := by
                intro x
                let r : Fin n → ℝ := fun j => if j ∈ M.B then 0 else M.θ j * boolVec x j
                have hr0 : ∀ j, 0 ≤ r j := by
                  intro j
                  simp only [r]
                  split_ifs with hj
                  · exact le_rfl
                  · exact mul_nonneg (hθnn j hj) (by simp only [boolVec]; split_ifs <;> norm_num)
                obtain ⟨w, hw⟩ := FIX r
                have hwB : ∀ i ∈ M.B, w i = 0 := fun i hi => by rw [hw i, if_pos hi]; simp [r, hi]
                have hwS : ∀ i ∉ M.B, w i = M.θ i * boolVec x i + ∑ j, M.α i j * w j := fun i hi => by
                  rw [hw i, if_neg hi]; simp [r, hi]
                refine ⟨w, hwB, hwS, ?_⟩
                let G : ℕ → Fin n → ℝ := fun ℓ i => ∑ j, r j * ws ℓ i j
                have G0 : ∀ i, G 0 i = if i ∈ M.B then 0 else r i := by
                  intro i
                  simp only [G, W0]
                  split_ifs with hi
                  · simp
                  · simp
                have G1 : ∀ ℓ i, G (ℓ + 1) i = if i ∈ M.B then 0 else ∑ k, M.α i k * G ℓ k := by
                  intro ℓ i
                  simp only [G, W1]
                  split_ifs with hi
                  · simp
                  · simp only [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
                have Gnn : ∀ ℓ i, 0 ≤ G ℓ i := fun ℓ i =>
                  Finset.sum_nonneg fun j _ => mul_nonneg (hr0 j) (wsnn ℓ i j)
                have GB : ∀ ℓ, ∀ i ∈ M.B, G ℓ i = 0 := by
                  intro ℓ i hi
                  cases ℓ with
                  | zero => rw [G0, if_pos hi]
                  | succ ℓ => rw [G1, if_pos hi]
                let S : ℕ → Fin n → ℝ := fun N i => ∑ ℓ ∈ Finset.range N, G ℓ i
                have SC : ∀ i, Tendsto (fun N => S N i) atTop (𝓝 (w i)) := by
                  intro i
                  have h := CONTR (fun N j => S N j - w j) (fun _ _ => 0) ?_ ?_
                    (fun _ _ => tendsto_const_nhds) i
                  · have := h.add_const (w i)
                    simp only [sub_add_cancel, zero_add] at this
                    exact this
                  · intro N j hj
                    rw [hwB j hj, sub_zero]
                    exact Finset.sum_eq_zero fun ℓ _ => GB ℓ j hj
                  · intro N j hj
                    simp only [S]
                    rw [Finset.sum_range_succ', G0, if_neg hj, zero_add, hwS j hj]
                    simp only [G1, if_neg hj]
                    have hr : r j = M.θ j * boolVec x j := by simp [r, hj]
                    rw [Finset.sum_comm, hr]
                    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
                    ring
                have HS : ∀ i, HasSum (fun ℓ => G ℓ i) (w i) := fun i =>
                  (hasSum_iff_tendsto_nat_of_nonneg (fun ℓ => Gnn ℓ i) _).2 (SC i)
                intro i
                have hwnn : 0 ≤ w i := (HS i).nonneg fun ℓ => Gnn ℓ i
                show (centrality M.B M.θ M.α (boolVec x) i).toReal = w i
                have hc : centrality M.B M.θ M.α (boolVec x) i = ENNReal.ofReal (w i) := by
                  rw [← (HS i).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => Gnn ℓ i) (HS i).summable]
                  unfold centrality
                  simp only [AWS, ← ENNReal.tsum_mul_left]
                  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
                  congr 1
                  funext ℓ
                  simp only [G]
                  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hr0 j) (wsnn ℓ i j))]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hj : j ∈ M.B
                  · rw [wsB ℓ i j hj]; simp
                  · simp only [r, if_neg hj]
                    rw [ENNReal.ofReal_mul (mul_nonneg (hθnn j hj) (by simp only [boolVec]; split_ifs <;> norm_num))]
                rw [hc, ENNReal.toReal_ofReal hwnn]
              have LIM : ∀ y yh x i, vF y yh x i = L y yh x i := by
                intro y yh x
                obtain ⟨w, hwB, hwS, hDw⟩ := CENT x
                have hθu : ∀ j ∉ M.B, M.θ j * uLim y yh x j = M.θ j * truth (if x j then yh else y) State.R := by
                  intro j hj
                  by_cases hp : M.p j = 1 / 2
                  · have : M.θ j = 0 := le_antisymm (not_lt.1 fun h => by
                      have := (hθp j hj).1 h; rw [hp] at this; exact lt_irrefl _ this) (hθnn j hj)
                    rw [this, zero_mul, zero_mul]
                  · simp only [uLim, if_neg hp]
                have hLv : ∀ j, L y yh x j = if y = State.R then (if yh = State.R then 1 else 1 - w j)
                    else (if yh = State.R then w j else 0) := by
                  intro j; simp only [L, hDw]
                have hLB : ∀ j ∈ M.B, L y yh x j = truth y State.R := by
                  intro j hj
                  rw [hLv, hwB j hj]
                  cases y <;> cases yh <;> simp [truth]
                have hLS : ∀ j ∉ M.B, L y yh x j = M.θ j * uLim y yh x j + ∑ k, M.α j k * L y yh x k := by
                  intro j hj
                  rw [hθu j hj]
                  simp only [hLv]
                  have h1 := hsum1 j hj
                  have h2 := hwS j hj
                  cases y <;> cases yh <;> cases hx : x j <;>
                    simp [truth, boolVec, hx, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib] at h2 ⊢ <;> linarith
                intro i
                have h := CONTR (fun _ j => vF y yh x j - L y yh x j) (fun _ _ => 0) ?_ ?_
                  (fun _ _ => tendsto_const_nhds) i
                · exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h)
                · intro k j hj
                  rw [hvF y yh x j, if_pos hj, hLB j hj, sub_self]
                · intro k j hj
                  rw [hvF y yh x j, if_neg hj, hLS j hj, zero_add, add_sub_add_left_eq_sub,
                    ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun l _ => by ring
              intro y yh x i hi δ hδ
              have hae : ∀ᵐ ω ∂(sampleMeasure M' y),
                  Tendsto (fun T => beliefR M' y yh x ω T i) atTop (𝓝 (L y yh x i)) := by
                filter_upwards [AS y yh x] with ω hω
                rw [← LIM]
                refine DET y yh x ω (fun j hj hθj => ?_) i hi
                have hpj : M.p j ≠ 1 / 2 := ((hθp j hj).1 hθj).ne'
                simp only [uLim, if_neg hpj]
                exact hω j hj hθj
              have hmb : ∀ T, MeasurableSet {ω | δ ≤ |beliefR M' y yh x ω T i - L y yh x i|} := fun T =>
                measurableSet_le measurable_const ((MEAS y yh x T i).sub_const _).abs
              have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := sampleMeasure M' y) atTop
                MeasurableSet.empty hmb ?_
              · rw [measure_empty] at this
                have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
                exact h2
              filter_upwards [hae] with ω hω
              filter_upwards [(hω.sub_const (L y yh x i)).abs.eventually (gt_mem_nhds (by simpa using hδ))] with T hT
              simp only [Set.mem_empty_iff_false, iff_false, Set.mem_setOf_eq, not_le]
              simpa using hT
            have hthr0 : 0 < thr := by rw [hthr]; linarith
            have hthr1 : thr < 1 := by rw [hthr]; linarith
            have hD0 : ∀ i, D (fun _ => false) i = 0 := by
              intro i; simp [D, centrality, boolVec]
            have hDnn : ∀ x i, 0 ≤ D x i := fun x i => ENNReal.toReal_nonneg
            have hsep : ∀ y yh x i, L y yh x i ≠ thr := by
              intro y yh x i h
              cases y <;> cases yh <;> simp [L] at h
              · linarith
              · exact hcC (true, x, i) (by simp only [if_true]; rw [show (centrality M.B M.θ M.α (boolVec x) i).toReal = D x i from rfl, h, hthr]; ring)
              · exact hcC (false, x, i) (by simp only [Bool.false_eq_true, if_false]; rw [show (centrality M.B M.θ M.α (boolVec x) i).toReal = D x i from rfl]; rw [hthr] at h; linarith)
              · linarith
            let ind : State → State × (Fin n → Bool) → Fin n → ℝ := fun y a i =>
              if thr < L y a.1 a.2 i then 1 else 0
            let Lpay : State → State × (Fin n → Bool) → ℝ := fun y a =>
              (M.B.card : ℝ) * (if y = State.R then 1 else 0) +
                ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a i -
                e * ((Finset.univ.filter fun i => a.2 i = true).card : ℝ)
            let bad : State → State × (Fin n → Bool) → Fin n → ℝ → Set (Sample n) := fun y a i T =>
              {ω | |L y a.1 a.2 i - thr| ≤ |beliefR M' y a.1 a.2 ω T i - L y a.1 a.2 i|}
            have hbadm : ∀ y a i T, MeasurableSet (bad y a i T) := fun y a i T =>
              measurableSet_le measurable_const (((MEAS y a.1 a.2 T i).sub_const _).abs)
            have hgood : ∀ y a i T ω, ω ∉ bad y a i T →
                (thr < L y a.1 a.2 i → thr < beliefR M' y a.1 a.2 ω T i) ∧
                (L y a.1 a.2 i < thr → beliefR M' y a.1 a.2 ω T i < thr) := by
              intro y a i T ω hω
              simp only [bad, Set.mem_setOf_eq, not_le] at hω
              constructor
              · intro h
                have hx : |L y a.1 a.2 i - thr| = L y a.1 a.2 i - thr := abs_of_pos (by linarith)
                have := abs_lt.mp (hω.trans_eq hx); linarith
              · intro h
                have hx : |L y a.1 a.2 i - thr| = thr - L y a.1 a.2 i := by rw [abs_of_neg (by linarith)]; ring
                have := abs_lt.mp (hω.trans_eq hx); linarith
            have hBRval : ∀ σD, IsDeGrootBestResponse M' σD → ∀ i, i ∉ M.B → ∀ π,
                (thr < π → σD i π = 1) ∧ (π < thr → σD i π = 0) ∧ 0 ≤ σD i π ∧ σD i π ≤ 1 := by
              intro σD h i hi π
              obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h i hi π
              exact ⟨h2, h3, h0, h1⟩
            have hσmeas : ∀ σD, IsDeGrootBestResponse M' σD → ∀ i, i ∉ M.B → Measurable (σD i) := by
              intro σD h i hi
              have : σD i = fun π => if thr < π then 1 else if π < thr then 0 else σD i thr := by
                funext π
                rcases lt_trichotomy π thr with h' | h' | h'
                · rw [(hBRval σD h i hi π).2.1 h', if_neg (by linarith), if_pos h']
                · subst h'; simp
                · rw [(hBRval σD h i hi π).1 h', if_pos h']
              rw [this]
              exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
                (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
            have PAYi : ∀ σD, IsDeGrootBestResponse M' σD → ∀ y a i T, i ∉ M.B →
                |∫ ω, σD i (beliefR M' y a.1 a.2 ω T i) ∂(sampleMeasure M' y) - ind y a i| ≤
                  (sampleMeasure M' y).real (bad y a i T) := by
              intro σD hσ y a i T hi
              have hfm : Measurable (fun ω => σD i (beliefR M' y a.1 a.2 ω T i)) :=
                (hσmeas σD hσ i hi).comp (MEAS y a.1 a.2 T i)
              have hfi : Integrable (fun ω => σD i (beliefR M' y a.1 a.2 ω T i)) (sampleMeasure M' y) := by
                refine Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
                have := hBRval σD hσ i hi (beliefR M' y a.1 a.2 ω T i)
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.2.2.1, this.2.2.2]
              have hsub : ∫ ω, σD i (beliefR M' y a.1 a.2 ω T i) ∂(sampleMeasure M' y) - ind y a i =
                  ∫ ω, (σD i (beliefR M' y a.1 a.2 ω T i) - ind y a i) ∂(sampleMeasure M' y) := by
                rw [integral_sub hfi (integrable_const _)]; simp
              rw [hsub, ← integral_indicator_one (hbadm y a i T)]
              refine (abs_integral_le_integral_abs).trans (integral_mono (hfi.sub (integrable_const _)).abs
                ((integrable_const (1:ℝ)).indicator (hbadm y a i T)) fun ω => ?_)
              have hv := hBRval σD hσ i hi (beliefR M' y a.1 a.2 ω T i)
              by_cases hω : ω ∈ bad y a i T
              · rw [Set.indicator_of_mem hω]
                simp only [Pi.one_apply, ind]
                rw [abs_le]; split_ifs <;> constructor <;> linarith [hv.2.2.1, hv.2.2.2]
              · rw [Set.indicator_of_notMem hω]
                have hg := hgood y a i T ω hω
                simp only [ind]
                rcases lt_or_gt_of_ne (hsep y a.1 a.2 i) with h' | h'
                · rw [if_neg (by linarith), hv.2.1 (hg.2 h')]; simp
                · rw [if_pos h', hv.1 (hg.1 h')]; simp
            have PAY : ∀ y a, ∀ η > 0, ∀ᶠ T in Filter.atTop, ∀ σD, IsDeGrootBestResponse M' σD →
                |principalPayoff M' T σD y a.1 a.2 - Lpay y a| < η := by
              intro y a η hη
              have hT : Filter.Tendsto (fun T => ∑ i ∈ Finset.univ.filter (· ∉ M.B), (sampleMeasure M' y).real (bad y a i T))
                  Filter.atTop (nhds 0) := by
                rw [show (0:ℝ) = ∑ i ∈ Finset.univ.filter (· ∉ M.B), (0:ℝ) by simp]
                refine tendsto_finset_sum _ fun i hi => ?_
                have hi' : i ∉ M.B := (Finset.mem_filter.1 hi).2
                exact CONV y a.1 a.2 i hi' _ (abs_pos.2 (sub_ne_zero.2 (hsep y a.1 a.2 i)))
              filter_upwards [(tendsto_order.1 hT).2 η hη] with T hTη σD hσ
              have heq : principalPayoff M' T σD y a.1 a.2 - Lpay y a = ∑ i ∈ Finset.univ.filter (· ∉ M.B),
                  (∫ ω, σD i (beliefR M' y a.1 a.2 ω T i) ∂(sampleMeasure M' y) - ind y a i) := by
                simp only [principalPayoff, Lpay, Finset.sum_sub_distrib]
                rw [hM']; ring
              rw [heq]
              refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)) hTη
              exact PAYi σD hσ y a i T (Finset.mem_filter.1 hi).2
            have EV : ∀ᶠ T in Filter.atTop, ∀ σD, IsDeGrootBestResponse M' σD → ∀ y a a', Lpay y a < Lpay y a' →
                principalPayoff M' T σD y a.1 a.2 < principalPayoff M' T σD y a'.1 a'.2 := by
              have : ∀ t : State × (State × (Fin n → Bool)) × (State × (Fin n → Bool)), ∀ᶠ T in Filter.atTop,
                  ∀ σD, IsDeGrootBestResponse M' σD → Lpay t.1 t.2.1 < Lpay t.1 t.2.2 →
                  principalPayoff M' T σD t.1 t.2.1.1 t.2.1.2 < principalPayoff M' T σD t.1 t.2.2.1 t.2.2.2 := by
                intro t
                by_cases h : Lpay t.1 t.2.1 < Lpay t.1 t.2.2
                · have hη : 0 < (Lpay t.1 t.2.2 - Lpay t.1 t.2.1) / 2 := by linarith
                  filter_upwards [PAY t.1 t.2.1 _ hη, PAY t.1 t.2.2 _ hη] with T h1 h2 σD hσ _
                  have a1 := abs_lt.1 (h1 σD hσ)
                  have a2 := abs_lt.1 (h2 σD hσ)
                  linarith [a1.2, a2.1]
                · exact Filter.Eventually.of_forall fun _ _ _ h' => absurd h' h
              filter_upwards [Filter.eventually_all.2 this] with T hT σD hσ y a a' h
              exact hT (y, a, a') σD hσ h
            have hcLprod : ∀ r : Fin n → ℝ, countLaw r 0 = ∏ j, (1 - r j) := by
              intro r
              unfold countLaw
              rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
              · simp
              · intro A hA hne
                simp at hA
                exact absurd hA hne
              · intro h; simp at h
            have hmp0 : ∀ T σD y yh ω, manipProb M' T σD y yh (fun _ => false) ω = fun _ => 0 := by
              intro T σD y yh ω; funext i; unfold manipProb; split_ifs <;> simp
            have hPMF : ∀ p : PMF (State × (Fin n → Bool)), ∑ a, (p a).toReal = 1 := by
              intro p
              have hs := p.tsum_coe
              rw [tsum_fintype] at hs
              rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), hs]; simp
            have hrat : ∀ k m : ℕ, 0 < m → (k : ℝ) - e * m ≠ 0 := by
              intro k m hm h
              apply heQ ((k : ℚ) / m)
              have hm' : (m : ℝ) ≠ 0 := by positivity
              push_cast; field_simp; linarith
            have hcard1 : ∀ x : Fin n → Bool, x ≠ (fun _ => false) →
                0 < (Finset.univ.filter fun i => x i = true).card := by
              intro x hx
              obtain ⟨i, hi⟩ : ∃ i, x i = true := by
                by_contra h; push_neg at h; exact hx (funext fun i => by simpa using h i)
              exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
            have hind01 : ∀ y a i, 0 ≤ ind y a i ∧ ind y a i ≤ 1 := by
              intro y a i; simp only [ind]; split_ifs <;> norm_num
            have hsumnat : ∀ y a, ∃ k : ℕ, ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a i = k :=
              fun y a => ⟨_, by simp only [ind]; rw [Finset.sum_boole]⟩
            have hsumle : ∀ y a, ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a i ≤
                ((Finset.univ.filter (· ∉ M.B)).card : ℝ) := by
              intro y a
              calc _ ≤ ∑ i ∈ Finset.univ.filter (· ∉ M.B), (1:ℝ) := Finset.sum_le_sum fun i _ => (hind01 y a i).2
                _ = _ := by simp
            have hL0R : ∀ yh i, ind State.R (yh, fun _ => false) i = 1 := by
              intro yh i; cases yh <;> simp [ind, L, hD0, hthr1]
            have hL0S : ∀ yh i, ind State.S (yh, fun _ => false) i = 0 := by
              intro yh i; cases yh <;> simp [ind, L, hD0, not_lt.2 hthr0.le]
            have hLS : ∀ x i, ind State.S (State.S, x) i = 0 := by
              intro x i; simp [ind, L, not_lt.2 hthr0.le]
            have hAW0 : ∀ i j, j ∈ M.B → avoidingWalkSum M.B M.α i j = 0 := by
              intro i j hj
              unfold avoidingWalkSum
              refine ENNReal.tsum_eq_zero.2 fun ℓ => Finset.sum_eq_zero fun v hv => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact absurd (hv.2.1 ▸ hj) (hv.2.2.1 (Fin.last ℓ))
            have hDB : ∀ x i, D (fun j => x j && decide (j ∉ M.B)) i = D x i := by
              intro x i
              simp only [D, centrality]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j ∈ M.B
              · simp [hAW0 i j hj]
              · simp [boolVec, hj]
            have hLpayS : ∀ a, Lpay State.S a = ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind State.S a i -
                e * ((Finset.univ.filter fun i => a.2 i = true).card : ℝ) := by
              intro a; simp [Lpay]
            constructor
            · intro hImp
              by_contra hN
              have hobj0 : ipObjective M' (fun _ => false) (fun _ => false) = 0 := by simp [ipObjective]
              have hfeas0 : ipFeasible M' (fun _ => false) (fun _ => false) := by
                refine ⟨fun _ _ => rfl, fun i => ?_⟩
                change (if false then (1:ℝ) else 0) ≤ D (fun _ => false) i + (1 + c) / 2
                simp only [Bool.false_eq_true, if_false]; linarith [hDnn (fun _ => false) i]
              obtain ⟨g, hg, hlt⟩ : ∃ g : (Fin n → Bool) × (Fin n → Bool), ipFeasible M' g.1 g.2 ∧
                  ipObjective M' (fun _ => false) (fun _ => false) < ipObjective M' g.1 g.2 := by
                unfold ipArgmax at hN
                simp only [Set.mem_setOf_eq, not_and, not_forall, not_le] at hN
                obtain ⟨g, hg, hlt⟩ := hN hfeas0
                exact ⟨g, hg, hlt⟩
              rw [hobj0] at hlt
              have hpos : 0 < Lpay State.S (State.R, g.1) := by
                rw [hLpayS]
                have h1 : ipObjective M' g.1 g.2 ≤ ∑ i ∈ Finset.univ.filter (· ∉ M.B),
                    (ind State.S (State.R, g.1) i - e * (if g.1 i = true then 1 else 0)) := by
                  unfold ipObjective
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hi' : i ∉ M.B := (Finset.mem_filter.1 hi).2
                  have hh := hg.2 i
                  change (if g.2 i then (1:ℝ) else 0) ≤ D g.1 i + (1 + c) / 2 at hh
                  have hM'e : M'.ε = e := rfl
                  rw [hM'e]
                  have : (if g.2 i = true then (1:ℝ) else 0) ≤ ind State.S (State.R, g.1) i := by
                    by_cases hr : g.2 i = true
                    · rw [if_pos hr] at hh ⊢
                      have hs := hsep State.S State.R g.1 i
                      simp only [L, ind] at hs ⊢
                      simp only [reduceCtorEq, if_false, if_true] at hs ⊢
                      rw [if_pos (lt_of_le_of_ne (by rw [hthr]; linarith) (Ne.symm hs))]
                    · rw [if_neg hr]; exact (hind01 _ _ _).1
                  linarith
                have h2 : ∑ i ∈ Finset.univ.filter (· ∉ M.B), (if g.1 i = true then (1:ℝ) else 0) =
                    ((Finset.univ.filter fun i => g.1 i = true).card : ℝ) := by
                  rw [← Finset.sum_boole]
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                  have : i ∈ M.B := by simpa using hi
                  rw [hg.1 i this]; simp
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h2] at h1
                linarith
              obtain ⟨Tstar, hTs⟩ := hImp (M.q / 4) (by linarith [hq.1])
              have BADS : ∀ᶠ T in Filter.atTop, ∀ t : (State × (Fin n → Bool)) × Fin n, t.2 ∉ M.B →
                  (sampleMeasure M' State.S).real (bad State.S t.1 t.2 T) < 1 / 4 := by
                refine Filter.eventually_all.2 fun t => ?_
                by_cases ht : t.2 ∈ M.B
                · exact Filter.Eventually.of_forall fun _ h => absurd ht h
                · have := CONV State.S t.1.1 t.1.2 t.2 ht _ (abs_pos.2 (sub_ne_zero.2 (hsep State.S t.1.1 t.1.2 t.2)))
                  filter_upwards [(tendsto_order.1 this).2 (1/4) (by norm_num)] with T hT _
                  exact hT
              obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.1 (EV.and BADS)
              set T : ℝ := max Tstar T1 + 1 with hT
              have hTT1 : T1 ≤ T := by rw [hT]; linarith [le_max_right Tstar T1]
              have hTTs : Tstar < T := by rw [hT]; linarith [le_max_left Tstar T1]
              obtain ⟨hEV, hBADS⟩ := hT1 T hTT1
              let σD : DeGrootStrategy n := fun _ π => if thr ≤ π then 1 else 0
              have hσ01 : ∀ i π, σD i π = 0 ∨ σD i π = 1 := by
                intro i π; simp only [σD]; split_ifs <;> simp
              have hBR : IsDeGrootBestResponse M' σD := by
                intro i hi π
                refine ⟨⟨by simp only [σD]; split_ifs <;> norm_num, by simp only [σD]; split_ifs <;> norm_num⟩,
                  fun h => ?_, fun h => ?_⟩
                · have h' : thr < π := h
                  simp [σD, h'.le]
                · have h' : π < thr := h
                  simp [σD, h']
              have hmax : ∀ y, ∃ a : State × (Fin n → Bool), ∀ a' : State × (Fin n → Bool),
                  principalPayoff M' T σD y a'.1 a'.2 ≤ principalPayoff M' T σD y a.1 a.2 := by
                intro y
                obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
                  (fun a : State × (Fin n → Bool) => principalPayoff M' T σD y a.1 a.2) Finset.univ_nonempty
                exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩
              choose astar hastar using hmax
              let σP : PrincipalStrategy n := fun y => PMF.pure (astar y)
              have hEq : IsEquilibrium M' T σP σD := by
                refine ⟨hBR, fun y a ha a' => ?_⟩
                have : a = astar y := by
                  by_contra h; apply ha; simp [σP, PMF.pure_apply, h]
                subst this; exact hastar y a'
              have hImpT := hTs T hTTs σP σD hEq
              have hge : 0 < Lpay State.S (astar State.S) := by
                by_contra h
                push_neg at h
                have := hEV σD hBR State.S (astar State.S) (State.R, g.1) (by linarith)
                exact absurd (hastar State.S (State.R, g.1)) (not_le.2 this)
              have hR : (astar State.S).1 = State.R := by
                by_contra h
                have hS' : (astar State.S).1 = State.S := by
                  cases h' : (astar State.S).1
                  · rfl
                  · exact absurd h' h
                rw [hLpayS] at hge
                have h0 : ∀ i, ind State.S (astar State.S) i = 0 := by
                  intro i; simp only [ind, L, hS']; simp [not_lt.2 hthr0.le]
                simp only [h0, Finset.sum_const_zero] at hge
                have : (0:ℝ) ≤ ((Finset.univ.filter fun i => (astar State.S).2 i = true).card : ℝ) := Nat.cast_nonneg _
                have := mul_nonneg he.le this
                linarith
              obtain ⟨i, hiB, hiD⟩ : ∃ i, i ∉ M.B ∧ thr < D (astar State.S).2 i := by
                by_contra h
                push_neg at h
                rw [hLpayS] at hge
                have h0 : ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind State.S (astar State.S) i = 0 := by
                  refine Finset.sum_eq_zero fun j hj => ?_
                  have := h j (Finset.mem_filter.1 hj).2
                  simp only [ind, L, hR]; simp [not_lt.2 this]
                rw [h0] at hge
                have : (0:ℝ) ≤ ((Finset.univ.filter fun i => (astar State.S).2 i = true).card : ℝ) := Nat.cast_nonneg _
                have := mul_nonneg he.le this
                linarith
              have hmp01 : ∀ y yh x ω j, 0 ≤ manipProb M' T σD y yh x ω j ∧ manipProb M' T σD y yh x ω j ≤ 1 := by
                intro y yh x ω j
                unfold manipProb
                split_ifs
                · simp
                · rcases hσ01 j (beliefR M' y yh x ω T j) with h1 | h1 <;>
                    rcases hσ01 j (beliefR M' y yh (fun _ => false) ω T j) with h2 | h2 <;>
                    simp only [h1, h2] <;> norm_num
                · rcases hσ01 j (beliefR M' y yh x ω T j) with h1 | h1 <;>
                    rcases hσ01 j (beliefR M' y yh (fun _ => false) ω T j) with h2 | h2 <;>
                    simp only [h1, h2] <;> norm_num
              have hbad1 := hBADS ((astar State.S), i) hiB
              have hbad2 := hBADS ((State.R, fun _ => false), i) hiB
              simp only at hbad1 hbad2
              have hmpi : ∀ ω, ω ∉ bad State.S (astar State.S) i T ∪ bad State.S (State.R, fun _ => false) i T →
                  manipProb M' T σD State.S (astar State.S).1 (astar State.S).2 ω i = 1 := by
                intro ω hω
                rw [Set.mem_union, not_or] at hω
                have g1 := (hgood State.S (astar State.S) i T ω hω.1).1 (by simp only [L, hR]; simpa using hiD)
                have g2 := (hgood State.S (State.R, fun _ => false) i T ω hω.2).2
                  (by simp only [L]; simp [hD0, hthr0])
                unfold manipProb
                rw [if_neg hiB]
                simp only [hR] at g1 ⊢
                simp only [reduceCtorEq, if_false, σD]
                rw [if_pos g1.le, if_neg (not_le.2 g2)]; norm_num
              have hMLGS : manipLawGiven M' T σP σD State.S 0 ≤ 1 / 2 := by
                unfold manipLawGiven
                rw [Fintype.sum_eq_single (astar State.S) (fun a ha => by simp [σP, PMF.pure_apply, ha])]
                simp only [σP, PMF.pure_apply, if_true, ENNReal.toReal_one, one_mul]
                have hm := (hbadm State.S (astar State.S) i T).union (hbadm State.S (State.R, fun _ => false) i T)
                calc _ ≤ ∫ ω, (bad State.S (astar State.S) i T ∪ bad State.S (State.R, fun _ => false) i T).indicator 1 ω
                      ∂(sampleMeasure M' State.S) := by
                      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
                        ((integrable_const (1:ℝ)).indicator hm) (Filter.Eventually.of_forall fun ω => ?_)
                      · simp only [Pi.zero_apply]; rw [hcLprod]
                        exact Finset.prod_nonneg fun j _ => sub_nonneg.2 (hmp01 State.S (astar State.S).1 (astar State.S).2 ω j).2
                      · simp only; rw [hcLprod]
                        by_cases hω : ω ∈ bad State.S (astar State.S) i T ∪ bad State.S (State.R, fun _ => false) i T
                        · rw [Set.indicator_of_mem hω]
                          exact Finset.prod_le_one (fun j _ => sub_nonneg.2 (hmp01 State.S (astar State.S).1 (astar State.S).2 ω j).2)
                            (fun j _ => by linarith [(hmp01 State.S (astar State.S).1 (astar State.S).2 ω j).1])
                        · rw [Set.indicator_of_notMem hω, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hmpi ω hω]; ring)]
                  _ = (sampleMeasure M' State.S).real (bad State.S (astar State.S) i T ∪
                        bad State.S (State.R, fun _ => false) i T) := integral_indicator_one hm
                  _ ≤ (sampleMeasure M' State.S).real (bad State.S (astar State.S) i T) +
                      (sampleMeasure M' State.S).real (bad State.S (State.R, fun _ => false) i T) := measureReal_union_le _ _
                  _ ≤ 1 / 2 := by linarith
              have hMLGR : manipLawGiven M' T σP σD State.R 0 ≤ 1 := by
                unfold manipLawGiven
                rw [Fintype.sum_eq_single (astar State.R) (fun a ha => by simp [σP, PMF.pure_apply, ha])]
                simp only [σP, PMF.pure_apply, if_true, ENNReal.toReal_one, one_mul]
                calc _ ≤ ∫ ω, (1:ℝ) ∂(sampleMeasure M' State.R) := by
                      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
                        (integrable_const (1:ℝ)) (Filter.Eventually.of_forall fun ω => ?_)
                      · simp only [Pi.zero_apply]; rw [hcLprod]
                        exact Finset.prod_nonneg fun j _ => sub_nonneg.2 (hmp01 State.R (astar State.R).1 (astar State.R).2 ω j).2
                      · simp only; rw [hcLprod]
                        exact Finset.prod_le_one (fun j _ => sub_nonneg.2 (hmp01 State.R (astar State.R).1 (astar State.R).2 ω j).2)
                            (fun j _ => by linarith [(hmp01 State.R (astar State.R).1 (astar State.R).2 ω j).1])
                  _ = 1 := by simp
              have hML : manipLaw M' T σP σD 0 = M.q * manipLawGiven M' T σP σD State.S 0 +
                  (1 - M.q) * manipLawGiven M' T σP σD State.R 0 := by
                unfold manipLaw
                show ∑ y ∈ ({State.S, State.R} : Finset State), _ = _
                rw [Finset.sum_pair (by decide)]
                simp [priorOf, hM']
              rw [hML] at hImpT
              have h1 : M.q * manipLawGiven M' T σP σD State.S 0 ≤ M.q * (1/2) :=
                mul_le_mul_of_nonneg_left hMLGS hq.1.le
              have h2 : (1 - M.q) * manipLawGiven M' T σP σD State.R 0 ≤ (1 - M.q) * 1 :=
                mul_le_mul_of_nonneg_left hMLGR (by linarith [hq.2])
              linarith [hq.1]
            · intro hArg
              have hobj0 : ipObjective M' (fun _ => false) (fun _ => false) = 0 := by simp [ipObjective]
              have key : ∀ y a, a.2 ≠ (fun _ => false) → Lpay y a < Lpay y (a.1, fun _ => false) := by
                intro y a ha
                obtain ⟨yh, x⟩ := a
                have hc := hcard1 x ha
                have hc' : (1:ℝ) ≤ ((Finset.univ.filter fun i => x i = true).card : ℝ) := by exact_mod_cast hc
                cases y
                · rw [hLpayS, hLpayS]
                  simp only [hL0S, Finset.sum_const_zero]
                  cases yh
                  · simp only [hLS, Finset.sum_const_zero]
                    simp; nlinarith
                  · let γ : Fin n → Bool := fun i => x i && decide (i ∉ M.B)
                    let r : Fin n → Bool := fun i => decide (i ∉ M.B ∧ thr < D x i)
                    have feas : ipFeasible M' γ r := by
                      refine ⟨fun i hi => by simp [γ, show i ∈ M.B from hi], fun i => ?_⟩
                      change (if r i then (1:ℝ) else 0) ≤ D γ i + (1 + c) / 2
                      rw [hDB]
                      by_cases hr : r i
                      · rw [if_pos hr]
                        have : thr < D x i := (decide_eq_true_iff.1 hr).2
                        rw [hthr] at this; linarith
                      · rw [if_neg hr]; linarith [hDnn x i]
                    have hle := hArg.2 (γ, r) feas
                    rw [hobj0] at hle
                    have hobj : ipObjective M' γ r = ∑ i ∈ Finset.univ.filter (· ∉ M.B),
                        (ind State.S (State.R, x) i - e * (if x i = true then 1 else 0)) := by
                      unfold ipObjective
                      refine Finset.sum_congr rfl fun i hi => ?_
                      have hi' : i ∉ M.B := (Finset.mem_filter.1 hi).2
                      simp [γ, r, ind, L, hi', hM']
                    rw [hobj, Finset.sum_sub_distrib, ← Finset.mul_sum] at hle
                    have hsub : ∑ i ∈ Finset.univ.filter (· ∉ M.B), (if x i = true then (1:ℝ) else 0) ≤
                        ((Finset.univ.filter fun i => x i = true).card : ℝ) := by
                      rw [← Finset.sum_boole]
                      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                        (fun _ _ _ => by split_ifs <;> norm_num)
                    obtain ⟨k, hk⟩ := hsumnat State.S (State.R, x)
                    have hne := hrat k _ hc
                    rw [hk] at hle ⊢
                    have : (k:ℝ) - e * ((Finset.univ.filter fun i => x i = true).card : ℝ) ≤ 0 := by nlinarith
                    simp
                    exact lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))
                · simp only [Lpay, hL0R, Finset.sum_const, mul_one, if_true]
                  have := hsumle State.R (yh, x)
                  simp only at this ⊢
                  simp; nlinarith
              intro κ hκ
              obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 EV
              refine ⟨T0, fun T hT σP σD hEq => ?_⟩
              have hsupp : ∀ y a, σP y a ≠ 0 → a.2 = fun _ => false := by
                intro y a ha; by_contra h
                have := hT0 T hT.le σD hEq.1 y a (a.1, fun _ => false) (key y a h)
                exact absurd (hEq.2 y a ha (a.1, fun _ => false)) (not_le.2 this)
              have hMLG : ∀ y, manipLawGiven M' T σP σD y 0 = 1 := by
                intro y; unfold manipLawGiven
                rw [← hPMF (σP y)]
                refine Finset.sum_congr rfl fun a _ => ?_
                by_cases ha : σP y a = 0
                · simp [ha]
                · have h2 := hsupp y a ha
                  obtain ⟨yh, x⟩ := a
                  simp only at h2; subst h2
                  simp only [hmp0, hcLprod]
                  simp
              unfold manipLaw; simp only [hMLG, mul_one]
              show 1 - κ ≤ ∑ y ∈ ({State.S, State.R} : Finset State), priorOf M'.q y
              rw [Finset.sum_pair (by decide)]
              simp [priorOf]
              linarith
        · classical
          intro M
          have hB : ∀ i : Fin 2, i ∉ M.B ↔ i = 1 := by
            intro i; fin_cases i <;> simp [M]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · refine ⟨fun i => by norm_num [M], fun i _ => by norm_num [M], fun i _ j => ?_, fun i hi => ?_⟩
            · simp only [M, Matrix.of_apply]; split_ifs <;> norm_num
            · rw [(hB i).1 hi]; simp [M]; norm_num
          · simp [Model.GameDomain, M]; norm_num
          · refine ⟨fun i => by norm_num [M], fun i hi j => ?_, fun i j hij => Relation.TransGen.single hij,
              fun i _ => by norm_num [M], ⟨0, by norm_num [M]⟩⟩
            rw [(hB i).1 hi]; fin_cases j <;> simp [M]
          · -- Impervious
            have hBUS : ∀ a c : ℕ, 0 < BUS (3/4) (1/2) a c ∧ BUS (3/4) (1/2) a c < 1 := by
              intro a c
              unfold BUS
              have h1 : (0:ℝ) < (3/4) ^ a * (1 - 3/4) ^ c * (1/2) := by positivity
              have h2 : (0:ℝ) < (3/4) ^ c * (1 - 3/4) ^ a * (1 - 1/2) := by
                have : (0:ℝ) < 1 - 1/2 := by norm_num
                have : (0:ℝ) < 1 - 3/4 := by norm_num
                positivity
              exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
            intro κ hκ
            refine ⟨0, fun T hT σP σD hEq => ?_⟩
            have hBR := hEq.1
            have hgrid0 : ∀ y yhat x ω k, gridBeliefR M y yhat x ω k 0 = truth y State.R := by
              intro y yhat x ω k
              cases k <;> simp [gridBeliefR, M]
            have hact : ∀ y yhat x ω, σD 1 (beliefR M y yhat x ω T 1) =
                if y = State.R then 1 else 0 := by
              intro y yhat x ω
              have hbel : beliefR M y yhat x ω T 1 =
                  1/2 * personalR M yhat x ω 1 T + 1/2 * truth y State.R := by
                have hT' : ¬ T ≤ 0 := not_le.2 hT
                simp only [beliefR, hT', if_false]
                rw [if_neg (by simp [M])]
                rw [Fin.sum_univ_two, hgrid0]
                simp [M]
              have hp : 0 < personalR M yhat x ω 1 T ∧ personalR M yhat x ω 1 T < 1 := by
                unfold personalR
                have := hBUS (countAt M yhat x ω 1 T State.S) (countAt M yhat x ω 1 T State.R)
                simp only [M] at this ⊢
                constructor <;> linarith [this.1, this.2]
              have h1 : (1:Fin 2) ∉ M.B := (hB 1).2 rfl
              have hb : M.b = 0 := rfl
              cases y with
              | S =>
                simp only [truth] at hbel
                rw [(hBR 1 h1 _).2.2 (by rw [hbel, hb]; simp; linarith [hp.2])]
                simp
              | R =>
                simp only [truth] at hbel
                rw [(hBR 1 h1 _).2.1 (by rw [hbel, hb]; simp; linarith [hp.1])]
                simp
            have hman : ∀ y yhat x ω, manipProb M T σD y yhat x ω = fun _ => 0 := by
              intro y yhat x ω
              funext i
              unfold manipProb
              by_cases hi : i ∈ M.B
              · simp [hi]
              · have := (hB i).1 hi
                subst this
                simp only [hi, if_false, hact]
                split_ifs <;> simp
            have hcl : countLaw (n := 2) (fun _ => 0) 0 = 1 := by
              unfold countLaw
              rw [Finset.sum_eq_single (∅ : Finset (Fin 2))]
              · simp
              · intro A hA hne
                simp at hA
                exact absurd hA hne
              · intro h; simp at h
            have hgiven : ∀ y, manipLawGiven M T σP σD y 0 = 1 := by
              intro y
              unfold manipLawGiven
              simp only [hman, hcl, integral_const, smul_eq_mul, mul_one]
              simp only [probReal_univ, mul_one]
              rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ _)]
              have hs := (σP y).tsum_coe
              rw [tsum_fintype] at hs
              rw [hs]
              simp
            unfold manipLaw
            simp only [hgiven, mul_one]
            show 1 - κ ≤ ∑ y ∈ ({State.S, State.R} : Finset State), priorOf M.q y
            rw [Finset.sum_pair (by decide)]
            simp [priorOf]
            linarith
          · intro h
            have hw : avoidingWalkSum M.B M.α 1 1 = 1 := by
              unfold avoidingWalkSum
              rw [tsum_eq_single 0]
              · rw [Finset.sum_eq_single (fun _ => 1)]
                · simp [walkWeight]
                · intro v hv hne
                  exfalso; apply hne
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                  funext k
                  have hk : k = 0 := Fin.ext (by have := k.2; simp)
                  rw [hk]; exact hv.1
                · intro hn; exfalso; apply hn
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun _ => by simp [M], fun k => k.elim0⟩
              · intro ℓ hℓ
                apply Finset.sum_eq_zero
                intro v hv
                exfalso
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                obtain ⟨h0, -, hB', hpos⟩ := hv
                have hl : 0 < ℓ := Nat.pos_of_ne_zero hℓ
                have h1 := hpos ⟨0, hl⟩
                have h2 := hB' (Fin.succ ⟨0, hl⟩)
                have hc : (Fin.castSucc (⟨0, hl⟩ : Fin ℓ)) = 0 := rfl
                rw [hc, h0] at h1
                have hv1 : v (Fin.succ ⟨0, hl⟩) = 1 := (hB _).1 h2
                rw [hv1] at h1
                simp [M] at h1
            have hD : centrality M.B M.θ M.α (boolVec ![false, true]) 1 = ENNReal.ofReal (1/2) := by
              unfold centrality
              rw [Fin.sum_univ_two, hw]
              simp [boolVec, M]
            have hfeas : ipFeasible M ![false, true] ![false, true] := by
              refine ⟨fun i hi => ?_, fun i => ?_⟩
              · have : i = 0 := by simpa [M] using hi
                subst this; rfl
              · fin_cases i
                · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Bool.false_eq_true, if_false]
                  have := ENNReal.toReal_nonneg (a := centrality M.B M.θ M.α (boolVec ![false, true]) 0)
                  have hb : M.b = 0 := rfl
                  rw [hb]; linarith
                · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, if_true]
                  rw [hD]
                  have hb : M.b = 0 := rfl
                  rw [hb, ENNReal.toReal_ofReal (by norm_num)]; norm_num
            have := h.2 (![false, true], ![false, true]) hfeas
            have hfil : Finset.univ.filter (· ∉ M.B) = ({1} : Finset (Fin 2)) := by
              ext i; simp [hB i]
            simp only [ipObjective, hfil, Finset.sum_singleton] at this
            norm_num [M] at this
