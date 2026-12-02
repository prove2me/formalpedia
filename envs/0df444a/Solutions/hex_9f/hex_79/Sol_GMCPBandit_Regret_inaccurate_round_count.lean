-- Prove2me | solution 1 for GMCPBandit.Regret.inaccurate_round_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:26:24.071221+00:00
-- url     : https://prove2.me/submissions/61e961f3-66eb-4147-896d-0383f035dde6

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_14.hex_e2.Thm_GMCPBandit_Regret_random_accuracy_next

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

private lemma ba_inv_sq_sum (t : ℕ) : ∑ s ∈ Finset.Icc 1 t, (1 / ((s : ℝ) ^ 2)) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (t + 1)
  have he : Finset.Icc 1 t = Finset.Ioo 0 (t + 1) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [he]
  simpa [one_div] using h


end GMCPBandit.Regret

open GMCPBandit.Regret

universe u

open Classical in
theorem solution {d K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (hPX : PX 𝒳ᶜ = 0)
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax b Rmax σ : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hxmax : 0 ≤ xmax) (hb : 0 < b)
    (h𝒳 : ∀ x ∈ 𝒳, ∀ j, |x j| ≤ xmax) (hβ : ∀ k, l1 (β k) ≤ b)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C0min C5max : ℝ, 0 < C5max ∧ ∀ C0 : ℝ, max 20 C0min ≤ C0 →
    ∀ C5 : ℝ, 0 < C5 → C5 ≤ C5max →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel → ∀ a : ℝ, 0 < a →
    ∀ t : ℕ, ∀ c : ℝ, 0 < c →
      P.real {ω | c ≤ (((Finset.Icc 1 t).filter (fun s => ∃ j : Fin K,
        δ < |meanFn ν g (X s ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j (s - 1) ω) -
          meanFn ν g (X s ω ⬝ᵥ β j)|)).card : ℝ)} ≤
        (Real.exp 2 * (2 * C0 * K) ^ 2 + 4 * K) / c := by
  obtain ⟨C0min, C5max, hC5max, hmain⟩ := random_accuracy_next.{u} hK 𝒳 PX hPX ν g β xmax b
    Rmax σ hglm hxmax hb h𝒳 hβ hF δ hδ
  refine ⟨C0min, C5max, hC5max, ?_⟩
  intro C0 hC0 C5 hC5 hC5le Ω _ P _ X R V A hprim sel hsel a ha t c hc
  have hC0pos : 0 < C0 := by have := (le_max_left _ _).trans hC0; linarith
  have hK0 : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  have ht0 : 0 < 2 * C0 * (K : ℝ) := by positivity
  have hmf := rn_measurable_meanFn hglm
  set E : ℕ → Set Ω := fun s => {ω | ∃ j : Fin K,
      δ < |meanFn ν g (X s ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j (s - 1) ω) -
        meanFn ν g (X s ω ⬝ᵥ β j)|} with hE
  have hEm : ∀ s ∈ Finset.Icc 1 t, MeasurableSet (E s) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have : E s = ⋃ j : Fin K, {ω |
        δ < |meanFn ν g (X s ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j (s - 1) ω) -
          meanFn ν g (X s ω ⬝ᵥ β j)|} := by ext ω; simp [hE]
    rw [this]
    refine MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ?_
    exact ((hmf.comp (rn_dot (hprim.measurable_X s hs1)
      (ba_measurable_betaRandom P 𝒳 PX ν g β Rmax X R V A hprim sel hsel.2 _ _ _ j _))).sub
      (hmf.comp (rn_dot (hprim.measurable_X s hs1) measurable_const))).abs
  -- the count as a sum of indicators
  set f : Ω → ℝ := fun ω => ∑ s ∈ Finset.Icc 1 t, (E s).indicator (fun _ => (1 : ℝ)) ω with hf
  have hcount : ∀ ω, (((Finset.Icc 1 t).filter (fun s => ∃ j : Fin K,
      δ < |meanFn ν g (X s ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j (s - 1) ω) -
        meanFn ν g (X s ω ⬝ᵥ β j)|)).card : ℝ) = f ω := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : ω ∈ E s
    · rw [Set.indicator_of_mem h]
      have h' : ∃ j : Fin K, δ < |meanFn ν g (X s ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j
          (s - 1) ω) - meanFn ν g (X s ω ⬝ᵥ β j)| := h
      simp [h']
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ ∃ j : Fin K, δ < |meanFn ν g (X s ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j
          (s - 1) ω) - meanFn ν g (X s ω ⬝ᵥ β j)| := h
      simp [h']
  have hfint : Integrable f P := by
    refine integrable_finset_sum _ fun s hs => ?_
    exact (integrable_const (1 : ℝ)).indicator (hEm s hs)
  have hf0 : 0 ≤ᵐ[P] f := Filter.Eventually.of_forall fun ω =>
    Finset.sum_nonneg fun s _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmark := mul_meas_ge_le_integral_of_nonneg hf0 hfint c
  have hint : ∫ ω, f ω ∂P = ∑ s ∈ Finset.Icc 1 t, P.real (E s) := by
    rw [integral_finset_sum _ fun s hs => (integrable_const (1 : ℝ)).indicator (hEm s hs)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [integral_indicator_const _ (hEm s hs), smul_eq_mul, mul_one]
  -- per-round bound
  set L := Real.exp 2 * (2 * C0 * K) ^ 2 with hL
  have hper : ∀ s ∈ Finset.Icc 1 t, P.real (E s) ≤
      (if L ≤ (s : ℝ) then 2 * K * (1 / ((s : ℝ) ^ 2)) else 1) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    split_ifs with hLs
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hlog : 2 * (1 + Real.log (2 * C0 * K)) ≤ Real.log ((s' : ℝ) + 1) := by
        have hpos : 0 < L := by positivity
        have h1 : Real.log L ≤ Real.log ((s' : ℝ) + 1) := by
          refine Real.log_le_log hpos ?_
          have := hLs; push_cast at this; linarith
        have h2 : Real.log L = 2 * (1 + Real.log (2 * C0 * K)) := by
          rw [hL, Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
          push_cast; ring
        linarith
      have := hmain C0 hC0 C5 hC5 hC5le Ω P X R V A hprim sel hsel a ha s' hlog
      have e : (((s' + 1 : ℕ) : ℝ)) = (s' : ℝ) + 1 := by push_cast; ring
      rw [e]
      calc P.real (E (s' + 1)) ≤ 2 * K / ((s' : ℝ) + 1) ^ 2 := by
            simpa [hE] using this
        _ = 2 * K * (1 / ((s' : ℝ) + 1) ^ 2) := by ring
    · exact measureReal_le_one
  have hsum : ∑ s ∈ Finset.Icc 1 t, P.real (E s) ≤ L + 4 * K := by
    refine (Finset.sum_le_sum hper).trans ?_
    have hsplit : ∀ s ∈ Finset.Icc 1 t,
        (if L ≤ (s : ℝ) then 2 * K * (1 / ((s : ℝ) ^ 2)) else 1) ≤
          2 * K * (1 / ((s : ℝ) ^ 2)) + (if (s : ℝ) < L then 1 else 0) := by
      intro s hs
      have hnn : 0 ≤ 2 * K * (1 / ((s : ℝ) ^ 2)) := by positivity
      split_ifs with h1 h2 h2 <;> first | linarith | (exfalso; linarith)
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := ba_inv_sq_sum t
    have h2 : ∑ s ∈ Finset.Icc 1 t, (if (s : ℝ) < L then (1 : ℝ) else 0) ≤ L := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (Finset.Icc 1 t).filter (fun s : ℕ => (s : ℝ) < L) ⊆ (Finset.Icc 1 ⌊L⌋₊ : Finset ℕ) := by
        intro s hs
        rw [Finset.mem_filter] at hs
        rw [Finset.mem_Icc]
        exact ⟨(Finset.mem_Icc.mp hs.1).1, Nat.le_floor hs.2.le⟩
      have := Finset.card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
      calc (((Finset.Icc 1 t).filter (fun s : ℕ => (s : ℝ) < L)).card : ℝ) ≤ (⌊L⌋₊ : ℝ) := by
            exact_mod_cast this
        _ ≤ L := Nat.floor_le (by positivity)
    nlinarith
  have hfinal : c * P.real {ω | c ≤ f ω} ≤ L + 4 * K := by
    rw [hint] at hmark; linarith
  have hset : {ω | c ≤ (((Finset.Icc 1 t).filter (fun s => ∃ j : Fin K,
      δ < |meanFn ν g (X s ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j (s - 1) ω) -
        meanFn ν g (X s ω ⬝ᵥ β j)|)).card : ℝ)} = {ω | c ≤ f ω} := by
    ext ω; simp only [Set.mem_setOf_eq, hcount ω]
  rw [hset, le_div_iff₀ hc]
  linarith

