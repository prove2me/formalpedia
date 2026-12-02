-- Prove2me | solution 1 for GMCPBandit.Regret.regret_round_expectation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:04:00.580499+00:00
-- url     : https://prove2.me/submissions/86ec1740-d208-48e5-9e46-13cd932dcca2

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_16.hex_c1.Thm_GMCPBandit_Regret_measurable_armHistory
import Theorems.hex_ff.hex_83.Thm_GMCPBandit_Regret_regret_round_majorant
import Theorems.hex_15.hex_5b.Thm_GMCPBandit_Regret_indep_lintegral_le

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma rn_indep_rearrange {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) (h1 : IndepFun A (fun ω => (B ω, C ω)) P) (h2 : IndepFun B C P) :
    IndepFun (fun ω => (A ω, C ω)) B P := by
  have hAC : IndepFun A C P := h1.comp measurable_id measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hC).aemeasurable hB.aemeasurable]
  have m1 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable
    (hB.prodMk hC).aemeasurable).mp h1
  have m2 := (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable).mp h2
  have m3 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hC.aemeasurable).mp hAC
  rw [m3]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  set e : α × β × γ → (α × γ) × β := fun p => ((p.1, p.2.2), p.2.1) with he
  have hem : Measurable e :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  have hW : MeasurableSet (e ⁻¹' (s ×ˢ t)) := hem (hs.prod ht)
  have hABC : Measurable (fun ω => (A ω, (B ω, C ω))) := hA.prodMk (hB.prodMk hC)
  rw [Measure.map_apply ((hA.prodMk hC).prodMk hB) (hs.prod ht)]
  have : (fun ω => ((A ω, C ω), B ω)) ⁻¹' (s ×ˢ t) =
      (fun ω => (A ω, (B ω, C ω))) ⁻¹' (e ⁻¹' (s ×ˢ t)) := by ext ω; simp [he]
  rw [this, ← Measure.map_apply hABC hW, m1, m2, Measure.prod_apply hW]
  have hslice : ∀ a, Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)) = t ×ˢ (Prod.mk a ⁻¹' s) := by
    intro a; ext ⟨b, c⟩; simp [he, and_comm]
  simp_rw [hslice, Measure.prod_prod]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs, mul_comm]

/-- one time's primitives -/
abbrev RnZ (d K : ℕ) := (Fin d → ℝ) × (Fin K → ℝ) × ℝ × Fin K

/-- the past before `t` (times `1 ≤ s < t`), default elsewhere -/
private noncomputable def rnPast {Ω : Type*} {d K : ℕ} [NeZero K] (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    ℕ → RnZ d K :=
  fun s => if 1 ≤ s ∧ s < t then (X s ω, R s ω, V s ω, A s ω) else (0, 0, 0, 0)

/-- the history at time `t`: the past and the current coins -/
private noncomputable def rnHist {Ω : Type*} {d K : ℕ} [NeZero K] (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    (ℕ → RnZ d K) × ℝ × Fin K :=
  (rnPast X R V A t ω, V t ω, A t ω)

private lemma rn_measurable_past {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hX : ∀ t, 1 ≤ t → Measurable (X t)) (hR : ∀ t, 1 ≤ t → Measurable (R t))
    (hV : ∀ t, 1 ≤ t → Measurable (V t)) (hA : ∀ t, 1 ≤ t → Measurable (A t)) (t : ℕ) :
    Measurable (rnPast X R V A t) := by
  refine measurable_pi_lambda _ fun s => ?_
  unfold rnPast
  by_cases hs : 1 ≤ s ∧ s < t
  · simp only [hs, and_self, if_true]
    exact (hX s hs.1).prodMk ((hR s hs.1).prodMk ((hV s hs.1).prodMk (hA s hs.1)))
  · simp only [hs, if_false]
    exact measurable_const

private lemma rn_indep_hist {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (β : Fin K → Fin d → ℝ) (Rmax : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A) (t : ℕ) (ht : 1 ≤ t) :
    IndepFun (rnHist X R V A t) (fun ω => (X t ω, R t ω)) P := by
  classical
  have hXm := hprim.measurable_X
  have hRm := hprim.measurable_R
  have hVm := hprim.coins.measurable_V
  have hAm := hprim.coins.measurable_A
  set Z : ℕ → Ω → RnZ d K := fun i ω => (X (i + 1) ω, R (i + 1) ω, V (i + 1) ω, A (i + 1) ω)
    with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    (hXm _ (by omega)).prodMk ((hRm _ (by omega)).prodMk ((hVm _ (by omega)).prodMk
      (hAm _ (by omega))))
  have hdis : Disjoint (Finset.range (t - 1)) {t - 1} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
  have hind := hprim.iIndep_time.indepFun_finset (Finset.range (t - 1)) {t - 1} hdis hZm
  -- the past as a function of the times in `range (t - 1)`
  set Φ : (Finset.range (t - 1) → RnZ d K) → ℕ → RnZ d K := fun f s =>
    if h : 1 ≤ s ∧ s < t then f ⟨s - 1, Finset.mem_range.mpr (by omega)⟩ else (0, 0, 0, 0)
    with hΦ
  have hΦm : Measurable Φ := by
    refine measurable_pi_lambda _ fun s => ?_
    by_cases h : 1 ≤ s ∧ s < t
    · simp only [hΦ, h, and_self, dif_pos]
      exact measurable_pi_apply _
    · simp only [hΦ, h, dif_neg, not_false_eq_true]
      exact measurable_const
  set Ψ : (({t - 1} : Finset ℕ) → RnZ d K) → ((Fin d → ℝ) × (Fin K → ℝ)) × (ℝ × Fin K) :=
    fun f => (((f ⟨t - 1, Finset.mem_singleton_self _⟩).1,
      (f ⟨t - 1, Finset.mem_singleton_self _⟩).2.1),
      ((f ⟨t - 1, Finset.mem_singleton_self _⟩).2.2.1,
      (f ⟨t - 1, Finset.mem_singleton_self _⟩).2.2.2))
    with hΨ
  have hΨm : Measurable Ψ := by
    have h0 : Measurable (fun f : ({t - 1} : Finset ℕ) → RnZ d K =>
        f ⟨t - 1, Finset.mem_singleton_self _⟩) := measurable_pi_apply _
    exact (h0.fst.prodMk h0.snd.fst).prodMk (h0.snd.snd.fst.prodMk h0.snd.snd.snd)
  have h1 := hind.comp hΦm hΨm
  have hpast : (Φ ∘ fun ω (i : Finset.range (t - 1)) => Z i ω) = rnPast X R V A t := by
    funext ω s
    simp only [Function.comp_apply, hΦ, rnPast, hZ]
    by_cases h : 1 ≤ s ∧ s < t
    · rw [dif_pos h, if_pos h]
      simp only [Nat.sub_add_cancel h.1]
    · rw [dif_neg h, if_neg h]
  have hcur : (Ψ ∘ fun ω (i : ({t - 1} : Finset ℕ)) => Z i ω) =
      fun ω => ((X t ω, R t ω), (V t ω, A t ω)) := by
    funext ω
    simp only [Function.comp_apply, hΨ, hZ, Nat.sub_add_cancel ht]
  rw [hpast, hcur] at h1
  have h2 := rn_indep_rearrange (rn_measurable_past X R V A hXm hRm hVm hAm t)
    ((hXm t ht).prodMk (hRm t ht)) ((hVm t ht).prodMk (hAm t ht)) h1 (hprim.indep_XR_VA t ht)
  exact h2


private lemma rn_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

private lemma rn_measurable_meanFn {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ}
    (hglm : IsGLMFamily ν g Rmax) : Measurable (meanFn ν g) := by
  have := rn_sfinite hglm
  have hm : Measurable (Function.uncurry fun (η r : ℝ) => r * g r η) :=
    measurable_snd.mul (hglm.measurable_g.comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

/-- piecewise definition over countably many measurable cases -/
private lemma rn_cases {α ι γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [Countable ι]
    (c : α → ι) (hc : ∀ i, MeasurableSet {a | c a = i}) (G : ι → α → γ)
    (hG : ∀ i, Measurable (G i)) : Measurable (fun a => G (c a) a) := by
  intro B hB
  have : (fun a => G (c a) a) ⁻¹' B = ⋃ i, {a | c a = i} ∩ G i ⁻¹' B := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨c a, rfl, h⟩
    · rintro ⟨i, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun i => (hc i).inter (hG i hB)

private lemma rn_filter_eq {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] (F : Finset ι)
    (P : α → ι → Prop) [∀ a, DecidablePred (P a)] (hP : ∀ s, MeasurableSet {a | P a s})
    (S : Finset ι) : MeasurableSet {a | F.filter (P a) = S} := by
  have : {a | F.filter (P a) = S} = {a | ∀ s ∈ F, (P a s ↔ s ∈ S)} ∩ {_a | S ⊆ F} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun s hs => ?_, ?_⟩
      · rw [← h, Finset.mem_filter]; exact ⟨fun hp => ⟨hs, hp⟩, fun hp => hp.2⟩
      · rw [← h]; exact Finset.filter_subset _ _
    · rintro ⟨h1, h2⟩
      ext s
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hs, hp⟩; exact (h1 s hs).mp hp
      · intro hs; exact ⟨h2 hs, (h1 s (h2 hs)).mpr hs⟩
  rw [this]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  have : {a | ∀ s ∈ F, (P a s ↔ s ∈ S)} = ⋂ s ∈ F, {a | P a s ↔ s ∈ S} := by
    ext a; simp
  rw [this]
  refine Finset.measurableSet_biInter F fun s _ => ?_
  by_cases hs : s ∈ S
  · simpa [hs] using hP s
  · have : {a | P a s ↔ s ∈ S} = {a | P a s}ᶜ := by ext a; simp [hs]
    rw [this]; exact (hP s).compl

private lemma rn_twoStepEst {d : ℕ} (sel : WLSelector d) (hsel : ∀ n : ℕ,
    Measurable (fun p : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) => sel n p.1 p.2))
    (lam a : ℝ) (n : ℕ) : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => twoStepEst sel lam a n D) := by
  classical
  have h1 : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => sel n D (fun _ => lam)) :=
    (hsel n).comp (measurable_id.prodMk measurable_const)
  have hw : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => fun j : Fin d =>
      if sel n D (fun _ => lam) j ≠ 0 then mcpDeriv lam a |sel n D (fun _ => lam) j| else lam) := by
    refine measurable_pi_lambda _ fun j => ?_
    have hj : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => sel n D (fun _ => lam) j) :=
      (measurable_pi_apply j).comp h1
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_singleton (0 : ℝ)).compl.preimage hj
    · unfold mcpDeriv
      exact measurable_const.max (measurable_const.sub (hj.abs.div_const _))
  unfold twoStepEst
  exact (hsel n).comp (measurable_id.prodMk hw)

private lemma rn_estOn {d : ℕ} (sel : WLSelector d) (hsel : ∀ n : ℕ,
    Measurable (fun p : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) => sel n p.1 p.2))
    (lam a : ℝ) (S : Finset ℕ) :
    Measurable (fun p : (ℕ → Fin d → ℝ) × (ℕ → ℝ) => estOn sel lam a S p.1 p.2) := by
  unfold estOn
  split_ifs with hS
  · exact measurable_const
  · refine (rn_twoStepEst sel hsel lam a S.card).comp ?_
    refine measurable_pi_lambda _ fun i => ?_
    exact ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)

private lemma rn_dot {α : Type*} [MeasurableSpace α] {d : ℕ} {f g : α → Fin d → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun a => f a ⬝ᵥ g a) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).mul
    ((measurable_pi_apply i).comp hg)


private lemma rn_estOn_congr {d : ℕ} (sel : WLSelector d) (lam a : ℝ) (S : Finset ℕ)
    (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (h : ∀ s ∈ S, x s = x' s ∧ y s = y' s) :
    estOn sel lam a S x y = estOn sel lam a S x' y' := by
  unfold estOn
  split_ifs with hS
  · rfl
  · have : (fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i))) =
        (fun i => (x' (S.orderEmbOfFin rfl i), y' (S.orderEmbOfFin rfl i))) := by
      funext i
      have hm := S.orderEmbOfFin_mem rfl i
      rw [(h _ hm).1, (h _ hm).2]
    rw [this]

private lemma ba_measurable_betaRandom {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (P : Measure Ω) (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A) (sel : WLSelector d)
    (hsel : ∀ n : ℕ, Measurable (fun p : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) => sel n p.1 p.2))
    (t0 lam10 a : ℝ) (j : Fin K) (t : ℕ) :
    Measurable (fun ω => betaRandom sel t0 lam10 a X R V A j t ω) := by
  classical
  set Φ : (ℕ → RnZ d K) × ℝ × Fin K → (Fin d → ℝ) := fun q =>
    estOn sel (lam1 lam10 d t) a (randomSet t0 (fun s => (q.1 s).2.2.1) (fun s => (q.1 s).2.2.2) j t)
      (fun s => (q.1 s).1) (fun s => (q.1 s).2.1 j) with hΦ
  have hqs : ∀ s, Measurable (fun q : (ℕ → RnZ d K) × ℝ × Fin K => q.1 s) := fun s =>
    (measurable_pi_apply s).comp measurable_fst
  have hΦm : Measurable Φ := by
    have hR : ∀ S, MeasurableSet {q : (ℕ → RnZ d K) × ℝ × Fin K |
        randomSet t0 (fun s => (q.1 s).2.2.1) (fun s => (q.1 s).2.2.2) j t = S} := by
      intro S
      unfold randomSet
      refine rn_filter_eq _ (fun (q : (ℕ → RnZ d K) × ℝ × Fin K) s =>
        explore t0 (fun s => (q.1 s).2.2.1) s ∧ (q.1 s).2.2.2 = j) (fun s => ?_) S
      unfold explore
      exact (measurableSet_le (hqs s).snd.snd.fst measurable_const).inter
        ((hqs s).snd.snd.snd (measurableSet_singleton j))
    have hxy : Measurable (fun q : (ℕ → RnZ d K) × ℝ × Fin K =>
        ((fun s => (q.1 s).1), (fun s => (q.1 s).2.1 j))) :=
      (measurable_pi_lambda _ fun s => (hqs s).fst).prodMk
        (measurable_pi_lambda _ fun s => (measurable_pi_apply j).comp (hqs s).snd.fst)
    exact rn_cases (fun q : (ℕ → RnZ d K) × ℝ × Fin K =>
        randomSet t0 (fun s => (q.1 s).2.2.1) (fun s => (q.1 s).2.2.2) j t) hR
      (fun S q => estOn sel (lam1 lam10 d t) a S (fun s => (q.1 s).1) (fun s => (q.1 s).2.1 j))
      (fun S => (rn_estOn sel hsel _ _ S).comp hxy)
  have hHΦ : (fun ω => betaRandom sel t0 lam10 a X R V A j t ω) = Φ ∘ rnHist X R V A (t + 1) := by
    funext ω
    have hp : ∀ s, 1 ≤ s → s ≤ t →
        (rnHist X R V A (t + 1) ω).1 s = (X s ω, R s ω, V s ω, A s ω) := by
      intro s h1 h2
      have h3 : 1 ≤ s ∧ s < t + 1 := ⟨h1, by omega⟩
      simp [rnHist, rnPast, h3]
    have hRS : randomSet t0 (fun s => ((rnHist X R V A (t + 1) ω).1 s).2.2.1)
        (fun s => ((rnHist X R V A (t + 1) ω).1 s).2.2.2) j t =
        randomSet t0 (fun s => V s ω) (fun s => A s ω) j t := by
      unfold randomSet explore
      refine Finset.filter_congr fun s hs => ?_
      have := Finset.mem_Icc.mp hs
      simp only [hp s this.1 this.2]
    simp only [hΦ, Function.comp, betaRandom]
    rw [hRS]
    refine rn_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have hs' : s ∈ Finset.Icc 1 t := by
      unfold randomSet at hs; exact (Finset.mem_filter.mp hs).1
    have := Finset.mem_Icc.mp hs'
    rw [hp s this.1 this.2]
    exact ⟨rfl, rfl⟩
  rw [hHΦ]
  exact hΦm.comp ((rn_measurable_past X R V A hprim.measurable_X hprim.measurable_R
    hprim.coins.measurable_V hprim.coins.measurable_A (t + 1)).prodMk
    ((hprim.coins.measurable_V (t + 1) (by omega)).prodMk
      (hprim.coins.measurable_A (t + 1) (by omega))))

private lemma ms_randomSet_congr1 {K : ℕ} (t0 : ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → v s = v' s ∧ u s = u' s) :
    randomSet t0 v u k t = randomSet t0 v' u' k t := by
  classical
  unfold randomSet explore
  refine Finset.filter_congr fun s hs => ?_
  have := h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  rw [this.1, this.2]

private lemma ms_wholeSet_congr1 {K : ℕ} (p p' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → p s = p' s) : wholeSet p k t = wholeSet p' k t := by
  classical
  unfold wholeSet
  refine Finset.filter_congr fun s hs => ?_
  rw [h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2]

private lemma ms_estOn_congr {d : ℕ} (sel : WLSelector d) (lam a : ℝ) (S : Finset ℕ)
    (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (h : ∀ s ∈ S, x s = x' s ∧ y s = y' s) :
    estOn sel lam a S x y = estOn sel lam a S x' y' := by
  unfold estOn
  split_ifs with hS
  · rfl
  · have : (fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i))) =
        (fun i => (x' (S.orderEmbOfFin rfl i), y' (S.orderEmbOfFin rfl i))) := by
      funext i
      have hm := S.orderEmbOfFin_mem rfl i
      rw [(h _ hm).1, (h _ hm).2]
    rw [this]

private lemma ms_mem_randomSet {K : ℕ} (t0 : ℝ) (v : ℕ → ℝ) (u : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ randomSet t0 v u k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold randomSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma ms_mem_wholeSet {K : ℕ} (p : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ wholeSet p k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold wholeSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma ms_banditStep_congr1 {d K : ℕ} (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (t : ℕ) (ht : 1 ≤ t) (x x' : ℕ → Fin d → ℝ)
    (y y' : ℕ → ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (p p' : ℕ → Fin K)
    (hx : ∀ s, 1 ≤ s → s ≤ t → x s = x' s) (hy : ∀ s, 1 ≤ s → s + 1 ≤ t → y s = y' s)
    (hv : ∀ s, 1 ≤ s → s ≤ t → v s = v' s) (hu : ∀ s, 1 ≤ s → s ≤ t → u s = u' s)
    (hp : ∀ s, 1 ≤ s → s + 1 ≤ t → p s = p' s) :
    banditStep ν g sel tb θ t x y v u p = banditStep ν g sel tb θ t x' y' v' u' p' := by
  have hR : ∀ k, randomSet θ.t0 v u k (t - 1) = randomSet θ.t0 v' u' k (t - 1) := fun k =>
    ms_randomSet_congr1 _ _ _ _ _ k _ (fun s h1 hs => ⟨hv s h1 (by omega), hu s h1 (by omega)⟩)
  have hW : ∀ k, wholeSet p k (t - 1) = wholeSet p' k (t - 1) := fun k =>
    ms_wholeSet_congr1 _ _ k _ (fun s h1 hs => hp s h1 (by omega))
  have hβr : ∀ k, estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v u k (t - 1)) x y =
      estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v' u' k (t - 1)) x' y' := by
    intro k
    rw [hR k]
    refine ms_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := ms_mem_randomSet _ _ _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  have hβw : ∀ k, estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p k (t - 1)) x y =
      estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p' k (t - 1)) x' y' := by
    intro k
    rw [hW k]
    refine ms_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := ms_mem_wholeSet _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  unfold banditStep explore
  simp only [hβr, hβw, hv t ht le_rfl, hu t ht le_rfl, hx t ht le_rfl]

private lemma ms_arm_causal1 {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (x x' : ℕ → Fin d → ℝ) (r r' : ℕ → Fin K → ℝ)
    (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (t : ℕ)
    (hx : ∀ s, 1 ≤ s → s ≤ t → x s = x' s) (hr : ∀ s, 1 ≤ s → s + 1 ≤ t → r s = r' s)
    (hv : ∀ s, 1 ≤ s → s ≤ t → v s = v' s) (hu : ∀ s, 1 ≤ s → s ≤ t → u s = u' s) :
    armHistory ν g sel tb θ x r v u t = armHistory ν g sel tb θ x' r' v' u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s h1 hs => hx s h1 (by omega)) (fun s h1 hs => hr s h1 (by omega))
      (fun s h1 hs => hv s h1 (by omega)) (fun s h1 hs => hu s h1 (by omega))
    rw [armHistory.eq_2, armHistory.eq_2, ih']
    congr 1
    refine ms_banditStep_congr1 ν g sel tb θ (t + 1) (by omega) x x' _ _ v v' u u' _ _ hx ?_ hv hu
      (fun _ _ _ => rfl)
    intro s h1 hs
    rw [hr s h1 hs]


private lemma ms_arm_eq {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (s : ℕ) :
    arm ν g sel tb θ X R V A ω s =
      armHistory ν g sel tb θ (fun n => if 1 ≤ n then X n ω else 0)
        (fun n => if 1 ≤ n then R n ω else 0) (fun n => if 1 ≤ n then V n ω else 0)
        (fun n => if 1 ≤ n then A n ω else 0) s s := by
  unfold arm
  refine congrFun (ms_arm_causal1 ν g sel tb θ _ _ _ _ _ _ _ _ s ?_ ?_ ?_ ?_) s <;>
  · intro n h1 _; simp [h1]

private lemma ms_measurable_arm {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (P : Measure Ω) (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax b : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (s : ℕ) :
    Measurable (fun ω => arm ν g sel tb θ X R V A ω s) := by
  simp_rw [ms_arm_eq]
  have hq : Measurable (fun ω : Ω => ((fun n => if 1 ≤ n then X n ω else 0),
      (fun n => if 1 ≤ n then R n ω else 0), (fun n => if 1 ≤ n then V n ω else 0),
      (fun n => if 1 ≤ n then A n ω else 0))) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)) <;>
    · refine measurable_pi_lambda _ fun n => ?_
      by_cases hn : 1 ≤ n
      · simp only [hn, if_true]
        first
        | exact hprim.measurable_X n hn
        | exact hprim.measurable_R n hn
        | exact hprim.coins.measurable_V n hn
        | exact hprim.coins.measurable_A n hn
      · simp only [hn, if_false]; exact measurable_const
  exact (measurable_pi_apply s).comp
    ((measurable_armHistory ν g Rmax b hglm sel hsel tb htb θ s).comp hq)

private lemma re_measurable_betaWhole_hist {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (k : Fin K) (t : ℕ) :
    ∃ Ψ : (ℕ → RnZ d K) × ℝ × Fin K → (Fin d → ℝ), Measurable Ψ ∧
      ∀ (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
        (ω : Ω), betaWhole ν g sel tb θ X R V A k t ω = Ψ (rnHist X R V A (t + 1) ω) := by
  classical
  let seq : (ℕ → RnZ d K) × ℝ × Fin K →
      (ℕ → Fin d → ℝ) × (ℕ → Fin K → ℝ) × (ℕ → ℝ) × (ℕ → Fin K) := fun q =>
    ((fun s => (q.1 s).1), (fun s => (q.1 s).2.1), (fun s => (q.1 s).2.2.1),
      (fun s => (q.1 s).2.2.2))
  have hqs : ∀ s, Measurable (fun q : (ℕ → RnZ d K) × ℝ × Fin K => q.1 s) := fun s =>
    (measurable_pi_apply s).comp measurable_fst
  have hseq : Measurable seq :=
    (measurable_pi_lambda _ fun s => (hqs s).fst).prodMk
      ((measurable_pi_lambda _ fun s => (hqs s).snd.fst).prodMk
        ((measurable_pi_lambda _ fun s => (hqs s).snd.snd.fst).prodMk
          (measurable_pi_lambda _ fun s => (hqs s).snd.snd.snd)))
  let pa : (ℕ → RnZ d K) × ℝ × Fin K → ℕ → Fin K := fun q s =>
    armHistory ν g sel tb θ (seq q).1 (seq q).2.1 (seq q).2.2.1 (seq q).2.2.2 s s
  have hpa : ∀ s, Measurable (fun q => pa q s) := fun s =>
    (measurable_pi_apply s).comp
      ((measurable_armHistory ν g Rmax b hglm sel hsel tb htb θ s).comp hseq)
  have hxy : Measurable (fun q : (ℕ → RnZ d K) × ℝ × Fin K =>
      ((fun s => (q.1 s).1), (fun s => (q.1 s).2.1 k))) :=
    (measurable_pi_lambda _ fun s => (hqs s).fst).prodMk
      (measurable_pi_lambda _ fun s => (measurable_pi_apply k).comp (hqs s).snd.fst)
  refine ⟨fun q => estOn sel (lam2 θ.lam20 d t) θ.a (wholeSet (pa q) k t)
      (fun s => (q.1 s).1) (fun s => (q.1 s).2.1 k), ?_, ?_⟩
  · have hW : ∀ S, MeasurableSet {q : (ℕ → RnZ d K) × ℝ × Fin K | wholeSet (pa q) k t = S} := by
      intro S
      unfold wholeSet
      exact rn_filter_eq _ (fun q s => pa q s = k) (fun s => hpa s (measurableSet_singleton k)) S
    exact rn_cases (fun q => wholeSet (pa q) k t) hW
      (fun S q => estOn sel (lam2 θ.lam20 d t) θ.a S (fun s => (q.1 s).1) (fun s => (q.1 s).2.1 k))
      (fun S => (rn_estOn sel hsel.2 _ _ S).comp hxy)
  · intro X R V A ω
    have hp : ∀ s, 1 ≤ s → s ≤ t →
        (rnHist X R V A (t + 1) ω).1 s = (X s ω, R s ω, V s ω, A s ω) := by
      intro s h1 h2
      have h3 : 1 ≤ s ∧ s < t + 1 := ⟨h1, by omega⟩
      simp [rnHist, rnPast, h3]
    have harm : ∀ s, 1 ≤ s → s ≤ t →
        arm ν g sel tb θ X R V A ω s = pa (rnHist X R V A (t + 1) ω) s := by
      intro s h1 h2
      unfold arm
      refine congrFun (ms_arm_causal1 ν g sel tb θ _ _ _ _ _ _ _ _ s ?_ ?_ ?_ ?_) s <;>
      · intro i hi1 hi2
        simp only [seq, hp i hi1 (by omega)]
    have hW : wholeSet (arm ν g sel tb θ X R V A ω) k t =
        wholeSet (pa (rnHist X R V A (t + 1) ω)) k t :=
      ms_wholeSet_congr1 _ _ k t harm
    unfold betaWhole
    rw [hW]
    refine rn_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := ms_mem_wholeSet _ k t s hs
    rw [hp s h1.1 h1.2]
    exact ⟨rfl, rfl⟩

private lemma re_l1_measurable {α : Type*} [MeasurableSpace α] {d : ℕ} (Ψ : α → Fin d → ℝ)
    (hΨ : Measurable Ψ) (v : Fin d → ℝ) : Measurable (fun a => l1 (Ψ a - v)) := by
  unfold l1
  exact Finset.measurable_sum _ fun j _ =>
    (((measurable_pi_apply j).comp hΨ).sub measurable_const).abs

open Classical in
/-- the margin term of a pair, integrated with the covariate independent of the estimates -/
private lemma re_pair_bound {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {d K : ℕ} [NeZero K]
    (P : Measure Ω) [IsProbabilityMeasure P] (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX]
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax C L : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hA2 : A2 PX ν g β Rmax C) (hL : 0 ≤ L)
    (H : Ω → α) (Xv : Ω → Fin d → ℝ) (hH : Measurable H) (hX : Measurable Xv)
    (hind : IndepFun H Xv P) (hlaw : P.map Xv = PX)
    (Ψi Ψj : α → Fin d → ℝ) (hΨi : Measurable Ψi) (hΨj : Measurable Ψj) (i j : Fin K) :
    ∫⁻ ω, ENNReal.ofReal ((meanFn ν g (Xv ω ⬝ᵥ β i) - meanFn ν g (Xv ω ⬝ᵥ β j)) *
      (if 0 < meanFn ν g (Xv ω ⬝ᵥ β i) - meanFn ν g (Xv ω ⬝ᵥ β j) ∧
        meanFn ν g (Xv ω ⬝ᵥ β i) - meanFn ν g (Xv ω ⬝ᵥ β j) ≤
          L * l1 (Ψi (H ω) - β i) + L * l1 (Ψj (H ω) - β j) then 1 else 0)) ∂P ≤
      ENNReal.ofReal (2 * C * Rmax * L ^ 2) *
        (∫⁻ ω, ENNReal.ofReal (l1 (Ψi (H ω) - β i) ^ 2) ∂P +
          ∫⁻ ω, ENNReal.ofReal (l1 (Ψj (H ω) - β j) ^ 2) ∂P) := by
  have hC : 0 < C := hA2.1
  have hR : 0 < Rmax := hglm.Rmax_pos
  have hμ := rn_measurable_meanFn hglm
  set Δ : (Fin d → ℝ) → ℝ := fun x => meanFn ν g (x ⬝ᵥ β i) - meanFn ν g (x ⬝ᵥ β j) with hΔ
  have hΔm : Measurable Δ :=
    (hμ.comp (continuous_id.dotProduct continuous_const).measurable).sub
      (hμ.comp (continuous_id.dotProduct continuous_const).measurable)
  set γ : α → ℝ := fun a => L * l1 (Ψi a - β i) + L * l1 (Ψj a - β j) with hγ
  have hγm : Measurable γ :=
    (measurable_const.mul (re_l1_measurable Ψi hΨi _)).add
      (measurable_const.mul (re_l1_measurable Ψj hΨj _))
  have hγ0 : ∀ a, 0 ≤ γ a := fun a => by
    have h1 : 0 ≤ l1 (Ψi a - β i) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ l1 (Ψj a - β j) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [hγ]; positivity
  set F : α → (Fin d → ℝ) → ENNReal := fun a x =>
    ENNReal.ofReal (Δ x * (if 0 < Δ x ∧ Δ x ≤ γ a then 1 else 0)) with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp ((hΔm.comp measurable_snd).mul ?_)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const (hΔm.comp measurable_snd)).inter
      (measurableSet_le (hΔm.comp measurable_snd) (hγm.comp measurable_fst))
  set B : α → ENNReal := fun a => ENNReal.ofReal (C * Rmax * γ a ^ 2) with hB
  have hBm : Measurable B := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (hγm.pow_const 2))
  have hFB : ∀ a, ∫⁻ x, F a x ∂(P.map Xv) ≤ B a := by
    intro a
    rw [hlaw]
    by_cases hij : i = j
    · have : ∀ x, F a x = 0 := by
        intro x; simp [hF, hΔ, hij]
      simp [this]
    rcases (hγ0 a).lt_or_eq with hpos | hzero
    · set S := {x | 0 < |Δ x| ∧ |Δ x| ≤ γ a} with hS
      have hSm : MeasurableSet S :=
        (measurableSet_lt measurable_const hΔm.abs).inter (measurableSet_le hΔm.abs measurable_const)
      have hpt : ∀ x, F a x ≤ S.indicator (fun _ => ENNReal.ofReal (γ a)) x := by
        intro x
        simp only [hF]
        split_ifs with hc
        · have hxS : x ∈ S := ⟨by rw [abs_of_pos hc.1]; exact hc.1,
            by rw [abs_of_pos hc.1]; exact hc.2⟩
          rw [Set.indicator_of_mem hxS, mul_one]
          exact ENNReal.ofReal_le_ofReal hc.2
        · simp
      calc ∫⁻ x, F a x ∂PX ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal (γ a)) x ∂PX :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (γ a) * PX S := lintegral_indicator_const hSm _
        _ ≤ ENNReal.ofReal (γ a) * ENNReal.ofReal (C * Rmax * γ a) := by
            gcongr; exact hA2.2 i j hij (γ a) hpos
        _ = B a := by
            rw [hB, ← ENNReal.ofReal_mul (hγ0 a)]; congr 1; ring
    · have : ∀ x, F a x = 0 := by
        intro x; simp only [hF]
        split_ifs with hc
        · exfalso; rw [← hzero] at hc; linarith [hc.1, hc.2]
        · simp
      simp [this]
  have hmain := indep_lintegral_le P H Xv hH hX hind F hFm B hBm hFB
  refine le_trans (le_of_eq ?_) (hmain.trans ?_)
  · rfl
  have hEi := (re_l1_measurable Ψi hΨi (β i)).comp hH
  have hEj := (re_l1_measurable Ψj hΨj (β j)).comp hH
  calc ∫⁻ ω, B (H ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (2 * C * Rmax * L ^ 2) *
        (ENNReal.ofReal (l1 (Ψi (H ω) - β i) ^ 2) + ENNReal.ofReal (l1 (Ψj (H ω) - β j) ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        simp only [hB, hγ]
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (L * l1 (Ψi (H ω) - β i) + L * l1 (Ψj (H ω) - β j)) ^ 2 ≤
            2 * L ^ 2 * (l1 (Ψi (H ω) - β i) ^ 2 + l1 (Ψj (H ω) - β j) ^ 2) := by
          nlinarith [sq_nonneg (l1 (Ψi (H ω) - β i) - l1 (Ψj (H ω) - β j)), sq_nonneg L]
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ C * Rmax)
        nlinarith
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_add_left (ENNReal.measurable_ofReal.comp (hEi.pow_const 2)) _

end GMCPBandit.Regret

open GMCPBandit.Regret

open Classical in
theorem solution {d K : ℕ} [NeZero K] (hK : 2 ≤ K) (𝒳 : Set (Fin d → ℝ))
    (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b h pstar σ σ2 σ3 C : ℝ) (Ko Ks : Finset (Fin K))
    (hglm : IsGLMFamily ν g Rmax) (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA2 : A2 PX ν g β Rmax C)
    (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (hθh : θ.h = h) (ha : 0 < θ.a)
    (t : ℕ) (hlam : 0 ≤ lam2 θ.lam20 d t) (M : ℝ) (hM : 0 ≤ M)
    (hE : ∀ i ∈ Ko, ∫⁻ ω, ENNReal.ofReal (l1 (betaWhole ν g sel tb θ X R V A i t ω - β i) ^ 2) ∂P ≤
      ENNReal.ofReal M) :
    ∫ ω, ((⨆ k, meanFn ν g (X (t + 1) ω ⬝ᵥ β k)) -
        meanFn ν g (X (t + 1) ω ⬝ᵥ β (arm ν g sel tb θ X R V A ω (t + 1)))) ∂P ≤
      2 * Rmax * P.real {ω | explore θ.t0 (fun s => V s ω) (t + 1)} +
      2 * Rmax * P.real {ω | ∃ j : Fin K, h / 4 <
          |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) -
            meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} +
      (K : ℝ) ^ 2 * (4 * C * Rmax *
        (Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax) ^ 2 * M) := by
  have hR : 0 < Rmax := hglm.Rmax_pos
  have hC : 0 < C := hA2.1
  have hμ := rn_measurable_meanFn hglm
  have hX1 : Measurable (X (t + 1)) := hprim.measurable_X (t + 1) (by omega)
  set L := Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax with hL
  have hL0 : 0 ≤ L := by
    have : 0 < max σ σ2 := lt_of_lt_of_le hA5.1 (le_max_left _ _)
    have := hA1.1
    positivity
  -- the estimates as functions of the history
  have hΨ := fun i : Fin K => re_measurable_betaWhole_hist (Ω := Ω) ν g Rmax b hglm sel hsel tb htb θ i t
  choose Ψ hΨm hΨeq using hΨ
  set H := rnHist X R V A (t + 1) with hH
  have hHm : Measurable H := (rn_measurable_past X R V A hprim.measurable_X hprim.measurable_R
    hprim.coins.measurable_V hprim.coins.measurable_A (t + 1)).prodMk
    ((hprim.coins.measurable_V (t + 1) (by omega)).prodMk
      (hprim.coins.measurable_A (t + 1) (by omega)))
  have hind : IndepFun H (X (t + 1)) P :=
    (rn_indep_hist P 𝒳 PX ν g β Rmax X R V A hprim (t + 1) (by omega)).comp measurable_id
      measurable_fst
  -- the regret integrand
  set f : Ω → ℝ := fun ω => (⨆ k, meanFn ν g (X (t + 1) ω ⬝ᵥ β k)) -
    meanFn ν g (X (t + 1) ω ⬝ᵥ β (arm ν g sel tb θ X R V A ω (t + 1))) with hf
  have hdot : ∀ k, Measurable (fun ω => meanFn ν g (X (t + 1) ω ⬝ᵥ β k)) := fun k =>
    hμ.comp ((continuous_id.dotProduct continuous_const).measurable.comp hX1)
  have hfm : Measurable f := by
    refine (Measurable.iSup fun k => hdot k).sub ?_
    exact rn_cases (fun ω => arm ν g sel tb θ X R V A ω (t + 1))
      (fun k => ms_measurable_arm P 𝒳 PX ν g β Rmax b hglm X R V A hprim sel hsel tb htb θ (t + 1)
        (measurableSet_singleton k)) (fun k ω => meanFn ν g (X (t + 1) ω ⬝ᵥ β k)) hdot
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => sub_nonneg.mpr
    (le_ciSup (f := fun k => meanFn ν g (X (t + 1) ω ⬝ᵥ β k)) (Set.finite_range _).bddAbove
      (arm ν g sel tb θ X R V A ω (t + 1)))
  -- the three events
  set E := {ω | explore θ.t0 (fun s => V s ω) (t + 1)} with hEdef
  have hEm : MeasurableSet E := by
    show MeasurableSet {ω | V (t + 1) ω ≤ min 1 (θ.t0 / ((t + 1 : ℕ) : ℝ))}
    exact measurableSet_le (hprim.coins.measurable_V (t + 1) (by omega)) measurable_const
  set Ac := {ω | ∃ j : Fin K, h / 4 <
      |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) -
        meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} with hAcdef
  have hAcm : MeasurableSet Ac := by
    rw [hAcdef, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ?_
    exact ((hμ.comp (rn_dot hX1 (ba_measurable_betaRandom P 𝒳 PX ν g β Rmax X R V A hprim sel
      hsel.2 _ _ _ j t))).sub (hdot j)).abs
  set pair : Fin K → Fin K → Ω → ℝ := fun i j ω =>
    (meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j)) *
      (if 0 < meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j) ∧
        meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j) ≤
          L * l1 (Ψ i (H ω) - β i) + L * l1 (Ψ j (H ω) - β j) then 1 else 0) with hpair
  have hpair0 : ∀ i j ω, 0 ≤ pair i j ω := by
    intro i j ω; simp only [hpair]; split_ifs with hc
    · rw [mul_one]; exact hc.1.le
    · rw [mul_zero]
  have hpairm : ∀ i j, Measurable (pair i j) := by
    intro i j
    refine ((hdot i).sub (hdot j)).mul (Measurable.ite ?_ measurable_const measurable_const)
    exact (measurableSet_lt measurable_const ((hdot i).sub (hdot j))).inter
      (measurableSet_le ((hdot i).sub (hdot j))
        ((measurable_const.mul ((re_l1_measurable _ (hΨm i) _).comp hHm)).add
          (measurable_const.mul ((re_l1_measurable _ (hΨm j) _).comp hHm))))
  -- pointwise majorant
  have hmaj : ∀ ω, f ω ≤ 2 * Rmax * E.indicator 1 ω + 2 * Rmax * Ac.indicator 1 ω +
      ∑ i ∈ Ko, ∑ j ∈ Ko, pair i j ω := by
    intro ω
    have h := regret_round_majorant hK 𝒳 PX ν g β xmax s Rmax βmin b h pstar σ σ2 σ3 Ko Ks hglm hA1
      hA3 hA5 sel hsel tb htb θ hθh ha X R V A ω (fun s hs => hprim.mem_domain s hs ω)
      (fun s hs => hprim.reward_bounded s hs ω) t hlam
    have hβw : ∀ i, betaWhole ν g sel tb θ X R V A i t ω = Ψ i (H ω) := fun i => hΨeq i X R V A ω
    simp only [hβw] at h
    convert h using 3
    · simp only [Set.indicator_apply, hEdef, Set.mem_ofPred_eq, Pi.one_apply]
    · simp only [Set.indicator_apply, hAcdef, Set.mem_ofPred_eq, Pi.one_apply]
  -- integrate
  have hint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal (2 * Rmax * P.real E +
      2 * Rmax * P.real Ac + (K : ℝ) ^ 2 * (4 * C * Rmax * L ^ 2 * M)) := by
    have hpt : ∀ ω, ENNReal.ofReal (f ω) ≤ E.indicator (fun _ => ENNReal.ofReal (2 * Rmax)) ω +
        Ac.indicator (fun _ => ENNReal.ofReal (2 * Rmax)) ω +
        ∑ i ∈ Ko, ∑ j ∈ Ko, ENNReal.ofReal (pair i j ω) := by
      intro ω
      refine (ENNReal.ofReal_le_ofReal (hmaj ω)).trans ?_
      refine (ENNReal.ofReal_add_le).trans (add_le_add ((ENNReal.ofReal_add_le).trans
        (add_le_add ?_ ?_)) ?_)
      · by_cases hω : ω ∈ E <;> simp [hω]
      · by_cases hω : ω ∈ Ac <;> simp [hω]
      · rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hpair0 i j ω)]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hpair0 i j ω)]
    have hpb : ∀ i ∈ Ko, ∀ j ∈ Ko, ∫⁻ ω, ENNReal.ofReal (pair i j ω) ∂P ≤
        ENNReal.ofReal (4 * C * Rmax * L ^ 2 * M) := by
      intro i hi j hj
      have h1 := re_pair_bound P PX ν g β Rmax C L hglm hA2 hL0 H (X (t + 1)) hHm hX1 hind
        (hprim.law_X (t + 1) (by omega)) (Ψ i) (Ψ j) (hΨm i) (hΨm j) i j
      refine h1.trans ?_
      have hi' := hE i hi
      have hj' := hE j hj
      have hβw : ∀ i ω, betaWhole ν g sel tb θ X R V A i t ω = Ψ i (H ω) :=
        fun i ω => hΨeq i X R V A ω
      simp only [hβw] at hi' hj'
      calc ENNReal.ofReal (2 * C * Rmax * L ^ 2) *
            (∫⁻ ω, ENNReal.ofReal (l1 (Ψ i (H ω) - β i) ^ 2) ∂P +
              ∫⁻ ω, ENNReal.ofReal (l1 (Ψ j (H ω) - β j) ^ 2) ∂P)
          ≤ ENNReal.ofReal (2 * C * Rmax * L ^ 2) * (ENNReal.ofReal M + ENNReal.ofReal M) := by
            gcongr
        _ = ENNReal.ofReal (4 * C * Rmax * L ^ 2 * M) := by
            rw [← ENNReal.ofReal_add hM hM, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hKo : ((Ko.card : ℝ)) ≤ K := by
      have := Finset.card_le_univ Ko
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂P
        ≤ ∫⁻ ω, (E.indicator (fun _ => ENNReal.ofReal (2 * Rmax)) ω +
          Ac.indicator (fun _ => ENNReal.ofReal (2 * Rmax)) ω +
          ∑ i ∈ Ko, ∑ j ∈ Ko, ENNReal.ofReal (pair i j ω)) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (2 * Rmax) * P E + ENNReal.ofReal (2 * Rmax) * P Ac +
          ∑ i ∈ Ko, ∑ j ∈ Ko, ∫⁻ ω, ENNReal.ofReal (pair i j ω) ∂P := by
          have hm2 : Measurable (fun ω => E.indicator (fun _ => ENNReal.ofReal (2 * Rmax)) ω +
              Ac.indicator (fun _ => ENNReal.ofReal (2 * Rmax)) ω) :=
            (measurable_const.indicator hEm).add (measurable_const.indicator hAcm)
          rw [lintegral_add_left hm2,
            lintegral_add_left (measurable_const.indicator hEm),
            lintegral_indicator_const hEm, lintegral_indicator_const hAcm,
            lintegral_finsetSum (f := fun i ω => ∑ j ∈ Ko, ENNReal.ofReal (pair i j ω)) Ko
              (fun i _ => Finset.measurable_sum _ fun j _ =>
              ENNReal.measurable_ofReal.comp (hpairm i j))]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          exact lintegral_finsetSum (f := fun j ω => ENNReal.ofReal (pair i j ω)) Ko
            (fun j _ => ENNReal.measurable_ofReal.comp (hpairm i j))
      _ ≤ ENNReal.ofReal (2 * Rmax) * ENNReal.ofReal (P.real E) +
          ENNReal.ofReal (2 * Rmax) * ENNReal.ofReal (P.real Ac) +
          ∑ _i ∈ Ko, ∑ _j ∈ Ko, ENNReal.ofReal (4 * C * Rmax * L ^ 2 * M) := by
          rw [ofReal_measureReal, ofReal_measureReal]
          gcongr with i hi j hj
          exact hpb i hi j hj
      _ = ENNReal.ofReal (2 * Rmax * P.real E + 2 * Rmax * P.real Ac +
          (Ko.card : ℝ) ^ 2 * (4 * C * Rmax * L ^ 2 * M)) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (Ko.card : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hKo 2
          have h4 : 0 ≤ 4 * C * Rmax * L ^ 2 * M := by positivity
          nlinarith
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
    hfm.aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hint).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal (by positivity)]

