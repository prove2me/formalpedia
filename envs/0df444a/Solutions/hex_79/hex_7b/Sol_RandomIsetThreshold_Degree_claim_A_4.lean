-- Prove2me | solution 1 for RandomIsetThreshold.Degree.claim_A_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:28:12.339787+00:00
-- url     : https://prove2.me/submissions/82591a68-d17b-4dc7-8e16-a091cf3c2e04

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L43
noncomputable section
open Classical
variable {n r : ℕ}
def bw (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
def piw (p : ℝ) (g : Cube n r) : ℝ := ∏ e, bw p (g e)
def kt (p t : ℝ) (a b : Bool) : ℝ := (1 - t) * (if a = b then 1 else 0) + t * bw p b
def Kt (p t : ℝ) (g g' : Cube n r) : ℝ := ∏ e, kt p t (g e) (g' e)
lemma bw_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bw p b := by
  cases b <;> simp [bw] <;> linarith
lemma kt_nonneg {p t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a b : Bool) :
    0 ≤ kt p t a b := by
  unfold kt
  have := bw_nonneg h0 h1 b
  have : (0:ℝ) ≤ (if a = b then 1 else 0) := by split_ifs <;> norm_num
  have : 0 ≤ 1 - t := by linarith
  positivity
lemma piw_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : Cube n r) : 0 ≤ piw p g :=
  Finset.prod_nonneg fun e _ => bw_nonneg h0 h1 _
lemma Kt_nonneg {p t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (g g' : Cube n r) :
    0 ≤ Kt p t g g' :=
  Finset.prod_nonneg fun e _ => kt_nonneg h0 h1 t0 t1 _ _
lemma kt_rev (p t : ℝ) (a b : Bool) : bw p a * kt p t a b = bw p b * kt p t b a := by
  cases a <;> cases b <;> simp [bw, kt] <;> ring
lemma kt_sum (p t : ℝ) (a : Bool) : ∑ b, kt p t a b = 1 := by
  cases a <;> simp [kt, bw] <;> ring
lemma bw_sum (p : ℝ) : ∑ b, bw p b = 1 := by
  simp [bw]
lemma kt_comp (p s : ℝ) (a c : Bool) :
    ∑ b, kt p s a b * kt p s b c = kt p (1 - (1 - s) ^ 2) a c := by
  cases a <;> cases c <;> simp [kt, bw] <;> ring
lemma Kt_rev (p t : ℝ) (g g' : Cube n r) :
    piw p g * Kt p t g g' = piw p g' * Kt p t g' g := by
  unfold piw Kt
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => kt_rev p t _ _
lemma Kt_rowsum (p t : ℝ) (g : Cube n r) : ∑ g', Kt p t g g' = 1 := by
  unfold Kt
  rw [← Fintype.prod_sum (fun e b => kt p t (g e) b)]
  exact Finset.prod_eq_one fun e _ => kt_sum p t _
lemma piw_sum (p : ℝ) : ∑ g : Cube n r, piw p g = 1 := by
  unfold piw
  rw [← Fintype.prod_sum (fun _ b => bw p b)]
  exact Finset.prod_eq_one fun _ _ => bw_sum p
lemma Kt_comp (p s : ℝ) (x y : Cube n r) :
    ∑ h, Kt p s x h * Kt p s h y = Kt p (1 - (1 - s) ^ 2) x y := by
  unfold Kt
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e b => kt p s (x e) b * kt p s b (y e))]
  exact Finset.prod_congr rfl fun e _ => kt_comp p s _ _
lemma piw_Kt (p t : ℝ) (x : Cube n r) : ∑ h, piw p h * Kt p t h x = piw p x := by
  simp_rw [Kt_rev p t _ x, ← Finset.mul_sum, Kt_rowsum, mul_one]
def fe (p t : ℝ) (c c' : Bool) (a b : Bool) : ℝ :=
  bw p a * bw t b * (if (if b then a else c) = c' then 1 else 0)
lemma fe_sum (p t : ℝ) (c c' : Bool) : ∑ a, ∑ b, fe p t c c' a b = kt p t c c' := by
  cases c <;> cases c' <;> simp [fe, kt, bw] <;> ring
lemma sum_resample (p t : ℝ) (g g' : Cube n r) :
    ∑ h : Cube n r, ∑ m : Cube n r, piw p h * piw t m * (if resample g h m = g' then 1 else 0)
      = Kt p t g g' := by
  have key : ∀ h m : Cube n r, piw p h * piw t m * (if resample g h m = g' then (1:ℝ) else 0)
      = ∏ e, fe p t (g e) (g' e) (h e) (m e) := by
    intro h m
    unfold fe piw
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_boole]
    congr 1
    have hiff : (resample g h m = g') ↔
        ∀ e ∈ (Finset.univ : Finset (Edge n r)), (if m e then h e else g e) = g' e := by
      simp [funext_iff, resample]
    by_cases H : resample g h m = g'
    · rw [if_pos H, if_pos (hiff.1 H)]
    · rw [if_neg H, if_neg (fun h' => H (hiff.2 h'))]
  simp_rw [key]
  calc ∑ h : Cube n r, ∑ m : Cube n r, ∏ e, fe p t (g e) (g' e) (h e) (m e)
      = ∑ h : Cube n r, ∏ e, ∑ b, fe p t (g e) (g' e) (h e) b := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Fintype.prod_sum (fun e b => fe p t (g e) (g' e) (h e) b)]
    _ = ∏ e, ∑ a, ∑ b, fe p t (g e) (g' e) a b := by
        rw [Fintype.prod_sum (fun e a => ∑ b, fe p t (g e) (g' e) a b)]
    _ = Kt p t g g' := Finset.prod_congr rfl fun e _ => fe_sum p t _ _
lemma bern_real_singleton (p : unitInterval) (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {b} = bw p b := by
  cases b <;> simp [bw]
lemma graphLaw_real_singleton (p : unitInterval) (g : Cube n r) :
    (graphLaw n r p).real {g} = piw (p : ℝ) g := by
  unfold graphLaw piw
  rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← measureReal_def, bern_real_singleton]
end
end L43
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L43
noncomputable section
open Classical
variable {n r : ℕ}
lemma measurable_resample3 :
    Measurable (fun x : Cube n r × Cube n r × Cube n r => resample x.1 x.2.1 x.2.2) :=
  measurable_of_countable _
lemma measurable_pathGraph : ∀ i : ℕ, Measurable (fun z : PathSample n r => pathGraph z i)
  | 0 => (measurable_pi_apply 0).comp measurable_fst
  | i + 1 => by
    have h := measurable_pathGraph i
    exact measurable_resample3.comp (h.prodMk (((measurable_pi_apply (i+1)).comp
      measurable_fst).prodMk ((measurable_pi_apply (i+1)).comp measurable_snd)))
def Det {β : Type*} (N : ℕ) (F : PathSample n r → β) : Prop :=
  ∀ z z' : PathSample n r, (∀ j ≤ N, z.1 j = z'.1 j ∧ z.2 j = z'.2 j) → F z = F z'
lemma det_pathGraph : ∀ (i N : ℕ), i ≤ N → Det (n := n) (r := r) N (fun z => pathGraph z i)
  | 0, N, _ => fun z z' h => (h 0 (Nat.zero_le _)).1
  | i+1, N, hi => fun z z' h => by
      show resample (pathGraph z i) (z.1 (i+1)) (z.2 (i+1)) =
        resample (pathGraph z' i) (z'.1 (i+1)) (z'.2 (i+1))
      have e := det_pathGraph i N (by omega) z z' h
      simp only at e
      rw [e, (h (i+1) hi).1, (h (i+1) hi).2]
lemma cyl (p τ : unitInterval) (N : ℕ) (c1 c2 : ℕ → Cube n r) :
    (pathLaw n r p τ).real {z | ∀ j < N, z.1 j = c1 j ∧ z.2 j = c2 j} =
      (∏ j ∈ Finset.range N, piw (p:ℝ) (c1 j)) * ∏ j ∈ Finset.range N, piw (τ:ℝ) (c2 j) := by
  have hset : {z : PathSample n r | ∀ j < N, z.1 j = c1 j ∧ z.2 j = c2 j} =
      (((Finset.range N : Finset ℕ) : Set ℕ).pi (fun j => ({c1 j} : Set (Cube n r)))) ×ˢ
      (((Finset.range N : Finset ℕ) : Set ℕ).pi (fun j => ({c2 j} : Set (Cube n r)))) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
    · rintro ⟨h1, h2⟩ j hj; exact ⟨h1 j hj, h2 j hj⟩
  rw [hset, measureReal_def, pathLaw, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _),
    Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _), ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.toReal_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun j _ => ?_ <;>
    rw [← measureReal_def, graphLaw_real_singleton]
lemma law0 (p τ : unitInterval) (x : Cube n r) :
    (pathLaw n r p τ).real {z | pathGraph z 0 = x} = piw (p:ℝ) x := by
  have hset : {z : PathSample n r | pathGraph z 0 = x} =
      ((({0} : Finset ℕ) : Set ℕ).pi (fun _ => ({x} : Set (Cube n r)))) ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Finset.coe_singleton,
      Set.mem_singleton_iff, Set.mem_univ, and_true, forall_eq]
    rfl
  rw [hset, measureReal_def, pathLaw, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _), measure_univ, mul_one,
    Finset.prod_singleton, ← measureReal_def, graphLaw_real_singleton]
lemma integral_fin {α : Type*} [MeasurableSpace α] {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure α) [IsProbabilityMeasure ν] (W : α → Y)
    (hW : Measurable W) (Θ : Y → ℝ) :
    ∫ z, Θ (W z) ∂ν = ∑ y, ν.real {z | W z = y} * Θ y := by
  haveI := Measure.isProbabilityMeasure_map (μ := ν) hW.aemeasurable
  rw [← integral_map hW.aemeasurable (measurable_of_countable Θ).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_measureReal_apply hW (measurableSet_singleton y), smul_eq_mul]
  rfl
def UU (N : ℕ) (z : PathSample n r) : Fin (N+1) → Cube n r × Cube n r := fun j => (z.1 j, z.2 j)
def VV (N : ℕ) (z : PathSample n r) : Cube n r × Cube n r := (z.1 (N+1), z.2 (N+1))
lemma measurable_UU (N : ℕ) : Measurable (UU (n := n) (r := r) N) :=
  measurable_pi_lambda _ fun j => ((measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd)
lemma measurable_VV (N : ℕ) : Measurable (VV (n := n) (r := r) N) :=
  ((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)
def cc (N : ℕ) (u : Fin (N+1) → Cube n r × Cube n r) (v : Cube n r × Cube n r) :
    ℕ → Cube n r × Cube n r := fun j => if h : j < N+1 then u ⟨j, h⟩ else v
lemma setU (N : ℕ) (u : Fin (N+1) → Cube n r × Cube n r) (v : Cube n r × Cube n r) :
    {z : PathSample n r | UU N z = u} =
      {z | ∀ j < N+1, z.1 j = (cc N u v j).1 ∧ z.2 j = (cc N u v j).2} := by
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro rfl j hj
    simp [cc, hj, UU]
  · intro h
    funext ⟨j, hj⟩
    have := h j hj
    simp only [cc, hj, dif_pos] at this
    exact Prod.ext this.1 this.2
lemma setUV (N : ℕ) (u : Fin (N+1) → Cube n r × Cube n r) (v : Cube n r × Cube n r) :
    {z : PathSample n r | UU N z = u ∧ VV N z = v} =
      {z | ∀ j < N+2, z.1 j = (cc N u v j).1 ∧ z.2 j = (cc N u v j).2} := by
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨rfl, rfl⟩ j hj
    by_cases h : j < N+1
    · simp [cc, h, UU]
    · have : j = N+1 := by omega
      subst this
      simp [cc, VV]
  · intro h
    refine ⟨?_, ?_⟩
    · funext ⟨j, hj⟩
      have := h j (by omega)
      simp only [cc, hj, dif_pos] at this
      exact Prod.ext this.1 this.2
    · have := h (N+1) (by omega)
      simp only [cc, lt_irrefl, dif_neg, not_false_eq_true] at this
      exact Prod.ext this.1 this.2
lemma joint (p τ : unitInterval) (N : ℕ) (u : Fin (N+1) → Cube n r × Cube n r)
    (v : Cube n r × Cube n r) :
    (pathLaw n r p τ).real {z | UU N z = u ∧ VV N z = v} =
      (pathLaw n r p τ).real {z | UU N z = u} * (piw (p:ℝ) v.1 * piw (τ:ℝ) v.2) := by
  rw [setUV, setU N u v, cyl p τ (N+2) (fun j => (cc N u v j).1) (fun j => (cc N u v j).2),
    cyl p τ (N+1) (fun j => (cc N u v j).1) (fun j => (cc N u v j).2),
    Finset.prod_range_succ, Finset.prod_range_succ (fun j => piw (τ:ℝ) (cc N u v j).2)]
  have : cc N u v (N+1) = v := by simp [cc]
  rw [this]
  ring
lemma sum_kernel (p τ : ℝ) (g : Cube n r) (φ : Cube n r → ℝ) :
    ∑ v : Cube n r × Cube n r, piw p v.1 * piw τ v.2 * φ (resample g v.1 v.2) =
      ∑ y, Kt p τ g y * φ y := by
  simp_rw [← sum_resample, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (resample g h m)]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
    simp
  · intro h'; exact absurd (Finset.mem_univ _) h'
theorem markov_step (p τ : unitInterval) (N : ℕ) (Ξ : PathSample n r → Cube n r → ℝ)
    (hΞ : ∀ y, Det N (fun z => Ξ z y)) :
    ∫ z, Ξ z (pathGraph z (N+1)) ∂(pathLaw n r p τ) =
      ∫ z, ∑ y, Kt p τ (pathGraph z N) y * Ξ z y ∂(pathLaw n r p τ) := by
  let zOf : (Fin (N+1) → Cube n r × Cube n r) → PathSample n r :=
    fun u => (fun j => (cc N u (u 0) j).1, fun j => (cc N u (u 0) j).2)
  have hz : ∀ z : PathSample n r, ∀ j ≤ N,
      z.1 j = (zOf (UU N z)).1 j ∧ z.2 j = (zOf (UU N z)).2 j := by
    intro z j hj
    simp [zOf, cc, UU, show j < N+1 by omega]
  let Θ : (Fin (N+1) → Cube n r × Cube n r) × (Cube n r × Cube n r) → ℝ :=
    fun q => Ξ (zOf q.1) (resample (pathGraph (zOf q.1) N) q.2.1 q.2.2)
  have h1 : ∀ z, Ξ z (pathGraph z (N+1)) = Θ (UU N z, VV N z) := by
    intro z
    have e1 := hΞ (resample (pathGraph z N) (z.1 (N+1)) (z.2 (N+1))) z (zOf (UU N z)) (hz z)
    have e2 := det_pathGraph N N le_rfl z (zOf (UU N z)) (hz z)
    simp only at e1 e2
    show Ξ z (resample (pathGraph z N) (z.1 (N+1)) (z.2 (N+1))) = _
    rw [e1, e2]
    rfl
  let Θ' : (Fin (N+1) → Cube n r × Cube n r) → ℝ :=
    fun u => ∑ y, Kt p τ (pathGraph (zOf u) N) y * Ξ (zOf u) y
  have h2 : ∀ z, ∑ y, Kt p τ (pathGraph z N) y * Ξ z y = Θ' (UU N z) := by
    intro z
    have e2 := det_pathGraph N N le_rfl z (zOf (UU N z)) (hz z)
    simp only at e2
    simp only [Θ']
    rw [e2]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e3 := hΞ y z (zOf (UU N z)) (hz z)
    simp only at e3
    rw [e3]
  have hW : Measurable (fun z : PathSample n r => (UU N z, VV N z)) :=
    (measurable_UU N).prodMk (measurable_VV N)
  rw [show (fun z => Ξ z (pathGraph z (N+1))) = fun z => Θ (UU N z, VV N z) from funext h1,
    show (fun z => ∑ y, Kt p τ (pathGraph z N) y * Ξ z y) = fun z => Θ' (UU N z) from funext h2,
    integral_fin _ _ hW, integral_fin _ _ (measurable_UU N), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hset : ∀ v, {z : PathSample n r | (UU N z, VV N z) = (u, v)} =
      {z | UU N z = u ∧ VV N z = v} := by
    intro v; ext z; simp [Prod.ext_iff]
  simp_rw [hset, joint]
  simp only [Θ, Θ']
  rw [← sum_kernel]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
end
end L43
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
universe u_claim_A_4
namespace RandomIsetThreshold.Degree
namespace L43
noncomputable section
open Classical
variable {n r : ℕ}
lemma real_eq_int (ν : Measure (PathSample n r)) (S : Set (PathSample n r)) (hS : MeasurableSet S)
    [DecidablePred (· ∈ S)] :
    ν.real S = ∫ z, (if z ∈ S then (1:ℝ) else 0) ∂ν := by
  rw [← integral_indicator_one hS]
  congr 1
  funext z
  by_cases h : z ∈ S <;> simp [h]
lemma ms_path (M : ℕ) (y : ℕ → Cube n r) :
    MeasurableSet {z : PathSample n r | ∀ i ≤ M, pathGraph z i = y i} := by
  have : {z : PathSample n r | ∀ i ≤ M, pathGraph z i = y i} =
      ⋂ i, ⋂ (_ : i ≤ M), (fun z => pathGraph z i) ⁻¹' {y i} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_pathGraph i (measurableSet_singleton _)
theorem path_prob (p τ : unitInterval) (y : ℕ → Cube n r) : ∀ M : ℕ,
    (pathLaw n r p τ).real {z : PathSample n r | ∀ i ≤ M, pathGraph z i = y i} =
      piw (p:ℝ) (y 0) * ∏ i ∈ Finset.range M, Kt p τ (y i) (y (i+1))
  | 0 => by
    have : {z : PathSample n r | ∀ i ≤ 0, pathGraph z i = y i} = {z | pathGraph z 0 = y 0} := by
      ext z
      simp only [Set.mem_setOf_eq, Nat.le_zero, forall_eq]
    rw [this, law0]
    simp
  | M+1 => by
    set Φ : PathSample n r → Prop := fun z => ∀ i ≤ M, pathGraph z i = y i
    have h1 : (pathLaw n r p τ).real {z : PathSample n r | ∀ i ≤ M+1, pathGraph z i = y i} =
        ∫ z, (fun z y' => (if Φ z then (1:ℝ) else 0) * (if y' = y (M+1) then 1 else 0)) z
          (pathGraph z (M+1)) ∂(pathLaw n r p τ) := by
      rw [real_eq_int _ _ (ms_path (M+1) y)]
      congr 1
      funext z
      simp only [Set.mem_setOf_eq, Φ]
      by_cases ha : ∀ i ≤ M, pathGraph z i = y i <;>
        by_cases hb : pathGraph z (M+1) = y (M+1)
      · rw [if_pos (fun i hi => by
          rcases Nat.lt_or_ge i (M+1) with h | h
          · exact ha i (by omega)
          · obtain rfl : i = M+1 := by omega
            exact hb), if_pos ha, if_pos hb]; norm_num
      · rw [if_neg (fun h => hb (h (M+1) le_rfl)), if_neg hb]; norm_num
      · rw [if_neg (fun h => ha (fun i hi => h i (by omega))), if_neg ha]; norm_num
      · rw [if_neg (fun h => ha (fun i hi => h i (by omega))), if_neg ha]; norm_num
    rw [h1]
    have hm := markov_step p τ M
      (fun z y' => (if Φ z then (1:ℝ) else 0) * (if y' = y (M+1) then 1 else 0)) (by
        intro y' z z' h
        have e : Φ z ↔ Φ z' := by
          simp only [Φ]
          constructor
          · intro hz i hi
            have := det_pathGraph i M hi z z' h
            simp only at this
            rw [← this]; exact hz i hi
          · intro hz i hi
            have := det_pathGraph i M hi z z' h
            simp only at this
            rw [this]; exact hz i hi
        simp only
        by_cases hz : Φ z
        · rw [if_pos hz, if_pos (e.1 hz)]
        · rw [if_neg hz, if_neg (fun h' => hz (e.2 h'))])
    rw [hm]
    have h2 : (fun z => ∑ y', Kt p τ (pathGraph z M) y' *
        ((if Φ z then (1:ℝ) else 0) * (if y' = y (M+1) then 1 else 0))) =
        fun z => Kt p τ (y M) (y (M+1)) * (if z ∈ {z | Φ z} then (1:ℝ) else 0) := by
      funext z
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Set.mem_setOf_eq]
      by_cases hz : Φ z
      · rw [if_pos hz, if_pos hz, hz M le_rfl]
      · rw [if_neg hz, if_neg hz]
    have h3 : ∫ a, (if a ∈ {z | Φ z} then (1:ℝ) else 0) ∂(pathLaw n r p τ) =
        piw (p:ℝ) (y 0) * ∏ i ∈ Finset.range M, Kt p τ (y i) (y (i+1)) := by
      rw [← path_prob p τ y M]
      exact (real_eq_int (pathLaw n r p τ) {z | Φ z} (ms_path M y)).symm
    rw [h2, integral_const_mul]
    calc Kt (↑p) (↑τ) (y M) (y (M + 1)) *
          ∫ a, (if a ∈ {z | Φ z} then (1:ℝ) else 0) ∂(pathLaw n r p τ)
        = Kt (↑p) (↑τ) (y M) (y (M + 1)) *
            (piw (p:ℝ) (y 0) * ∏ i ∈ Finset.range M, Kt p τ (y i) (y (i+1))) := by
          congr 1
      _ = _ := by rw [Finset.prod_range_succ]; ring
lemma rev_prod (p τ : ℝ) (y : ℕ → Cube n r) : ∀ m : ℕ,
    piw p (y 0) * ∏ i ∈ Finset.range m, Kt p τ (y i) (y (i+1)) =
      piw p (y m) * ∏ i ∈ Finset.range m, Kt p τ (y (i+1)) (y i)
  | 0 => by simp
  | m+1 => by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, rev_prod p τ y m]
    have := Kt_rev p τ (y m) (y (m+1))
    calc piw p (y m) * (∏ i ∈ Finset.range m, Kt p τ (y (i + 1)) (y i)) *
          Kt p τ (y m) (y (m + 1))
        = (piw p (y m) * Kt p τ (y m) (y (m + 1))) *
            ∏ i ∈ Finset.range m, Kt p τ (y (i + 1)) (y i) := by ring
      _ = _ := by rw [this]; ring
variable (ℓ : ℕ)
def ext (u : Fin (ℓ+1) → Cube n r) (k : ℕ) : Cube n r := u ⟨min k ℓ, by omega⟩
def Q (p τ : ℝ) (u : Fin (ℓ+1) → Cube n r) : ℝ :=
  ∏ k ∈ Finset.range ℓ, Kt p τ (ext ℓ u k) (ext ℓ u (k+1))
def glue (w u : Fin (ℓ+1) → Cube n r) (i : ℕ) : Cube n r :=
  if i ≤ ℓ then ext ℓ u (ℓ - i) else ext ℓ w (i - ℓ)
def fwd (z : PathSample n r) : Fin (ℓ+1) → Cube n r := fun i => pathGraph z (ℓ + i.val)
def bwd (z : PathSample n r) : Fin (ℓ+1) → Cube n r := fun i => pathGraph z (ℓ - i.val)
lemma ext_eq (u : Fin (ℓ+1) → Cube n r) (k : ℕ) (hk : k ≤ ℓ) :
    ext ℓ u k = u ⟨k, by omega⟩ := by
  unfold ext
  exact congrArg u (Fin.ext (min_eq_left hk))
lemma glue_left (w u : Fin (ℓ+1) → Cube n r) (i : ℕ) (hi : i ≤ ℓ) :
    glue ℓ w u i = ext ℓ u (ℓ - i) := by
  unfold glue; rw [if_pos hi]
lemma glue_right (w u : Fin (ℓ+1) → Cube n r) (h : w 0 = u 0) (k : ℕ) :
    glue ℓ w u (ℓ + k) = ext ℓ w k := by
  unfold glue
  by_cases hk : ℓ + k ≤ ℓ
  · rw [if_pos hk]
    obtain rfl : k = 0 := by omega
    have hz : (⟨0, by omega⟩ : Fin (ℓ+1)) = 0 := Fin.ext (by simp)
    rw [Nat.add_zero, Nat.sub_self, ext_eq ℓ u 0 (Nat.zero_le _), ext_eq ℓ w 0 (Nat.zero_le _),
      hz, h]
  · rw [if_neg hk, Nat.add_sub_cancel_left]
lemma event_pair (w u : Fin (ℓ+1) → Cube n r) (h : w 0 = u 0) :
    {z : PathSample n r | (fwd ℓ z, bwd ℓ z) = (w, u)} =
      {z | ∀ i ≤ ℓ + ℓ, pathGraph z i = glue ℓ w u i} := by
  ext z
  simp only [Set.mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hw, hu⟩ i hi
    by_cases hil : i ≤ ℓ
    · rw [glue_left ℓ w u i hil, ext_eq ℓ u (ℓ - i) (by omega), ← hu]
      show pathGraph z i = pathGraph z (ℓ - (ℓ - i))
      congr 1
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = ℓ + k := ⟨i - ℓ, by omega⟩
      rw [glue_right ℓ w u h k, ext_eq ℓ w k (by omega), ← hw]
      rfl
  · intro hp
    constructor
    · funext k
      show pathGraph z (ℓ + k.val) = w k
      rw [hp (ℓ + k.val) (by omega), glue_right ℓ w u h, ext_eq ℓ w k.val (by omega)]
    · funext k
      show pathGraph z (ℓ - k.val) = u k
      rw [hp (ℓ - k.val) (by omega), glue_left ℓ w u _ (by omega),
        ext_eq ℓ u _ (by omega)]
      congr 1
      ext
      simp only
      omega
lemma event_pair_ne (w u : Fin (ℓ+1) → Cube n r) (h : w 0 ≠ u 0) :
    {z : PathSample n r | (fwd ℓ z, bwd ℓ z) = (w, u)} = ∅ := by
  ext z
  simp only [Set.mem_setOf_eq, Prod.mk.injEq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hw, hu⟩
  apply h
  rw [← hw, ← hu]
  simp [fwd, bwd]
lemma pair_prob (p τ : unitInterval) (w u : Fin (ℓ+1) → Cube n r) :
    (pathLaw n r p τ).real {z : PathSample n r | (fwd ℓ z, bwd ℓ z) = (w, u)} =
      if w 0 = u 0 then piw (p:ℝ) (w 0) * Q ℓ p τ w * Q ℓ p τ u else 0 := by
  by_cases h : w 0 = u 0
  · rw [if_pos h, event_pair ℓ w u h, path_prob, Finset.prod_range_add, ← mul_assoc,
      rev_prod]
    have e1 : glue ℓ w u ℓ = w 0 := by
      have := glue_right ℓ w u h 0
      rw [Nat.add_zero] at this
      rw [this, ext_eq ℓ w 0 (Nat.zero_le _)]
      rfl
    have e2 : ∏ x ∈ Finset.range ℓ, Kt p τ (glue ℓ w u (x + 1)) (glue ℓ w u x) = Q ℓ p τ u := by
      unfold Q
      rw [← Finset.prod_range_reflect (fun x => Kt p τ (glue ℓ w u (x + 1)) (glue ℓ w u x)) ℓ]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [glue_left ℓ w u _ (by omega), glue_left ℓ w u _ (by omega)]
      congr 2 <;> omega
    have e3 : ∏ x ∈ Finset.range ℓ, Kt p τ (glue ℓ w u (ℓ + x)) (glue ℓ w u (ℓ + x + 1)) =
        Q ℓ p τ w := by
      unfold Q
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [show ℓ + k + 1 = ℓ + (k + 1) by ring, glue_right ℓ w u h, glue_right ℓ w u h]
    rw [e1, e2, e3]
    ring
  · rw [if_neg h, event_pair_ne ℓ w u h]
    simp
lemma measurable_fb : Measurable fun z : PathSample n r => (fwd ℓ z, bwd ℓ z) :=
  (measurable_pi_lambda _ fun i => measurable_pathGraph _).prodMk
    (measurable_pi_lambda _ fun i => measurable_pathGraph _)
theorem main_formula (p τ : unitInterval) (g : Cube n r) (A B : Set (Fin (ℓ+1) → Cube n r)) :
    (pathLaw n r p τ).real {z | pathGraph z ℓ = g ∧ fwd ℓ z ∈ A ∧ bwd ℓ z ∈ B} =
      piw (p:ℝ) g * (∑ w, (if w 0 = g ∧ w ∈ A then Q ℓ p τ w else 0)) *
        (∑ u, (if u 0 = g ∧ u ∈ B then Q ℓ p τ u else 0)) := by
  set E : Set ((Fin (ℓ+1) → Cube n r) × (Fin (ℓ+1) → Cube n r)) :=
    {v | v.1 0 = g ∧ v.1 ∈ A ∧ v.2 ∈ B}
  have hset : {z | pathGraph z ℓ = g ∧ fwd ℓ z ∈ A ∧ bwd ℓ z ∈ B} =
      (fun z : PathSample n r => (fwd ℓ z, bwd ℓ z)) ⁻¹' E := by
    ext z
    simp only [E, Set.mem_setOf_eq, Set.mem_preimage, fwd, Fin.val_zero, Nat.add_zero]
  have hE : MeasurableSet ((fun z : PathSample n r => (fwd ℓ z, bwd ℓ z)) ⁻¹' E) :=
    measurable_fb ℓ (Set.toFinite E).measurableSet
  rw [hset, ← integral_indicator_one hE]
  have h1 : (fun z => ((fun z : PathSample n r => (fwd ℓ z, bwd ℓ z)) ⁻¹' E).indicator
      (1 : PathSample n r → ℝ) z) =
      fun z => (fun v => if v ∈ E then (1:ℝ) else 0) ((fun z => (fwd ℓ z, bwd ℓ z)) z) := by
    funext z
    rw [Set.indicator_apply]
    simp only [Set.mem_preimage, Pi.one_apply]
  rw [h1]
  refine (integral_fin (pathLaw n r p τ) (fun z => (fwd ℓ z, bwd ℓ z)) (measurable_fb ℓ)
    (fun v => if v ∈ E then (1:ℝ) else 0)).trans ?_
  rw [Fintype.sum_prod_type, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pair_prob]
  simp only [E, Set.mem_setOf_eq]
  by_cases hw : w 0 = g <;> by_cases hu : u 0 = g <;> by_cases ha : w ∈ A <;>
    by_cases hb : u ∈ B <;> simp [hw, hu, ha, hb] <;>
    first
    | (intro h; exact absurd h.symm hu)
    | (intro h; exact absurd (h.trans hu) hw)
    | ring1
end
end L43
end RandomIsetThreshold.Degree
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.L43 in
theorem solution
(n r : ℕ) (p τ : unitInterval) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let μ := pathLaw n r p τ
    let forward := fun z : PathSample n r => fun i : Fin (ℓ + 1) => pathGraph z (ℓ + i.val)
    let backward := fun z : PathSample n r => fun i : Fin (ℓ + 1) => pathGraph z (ℓ - i.val)
    ∀ g : Cube n r,
      (∀ A B : Set (Fin (ℓ + 1) → Cube n r),
        μ.real {z | pathGraph z ℓ = g ∧ forward z ∈ A ∧ backward z ∈ B} *
          μ.real {z | pathGraph z ℓ = g} =
        μ.real {z | pathGraph z ℓ = g ∧ forward z ∈ A} *
          μ.real {z | pathGraph z ℓ = g ∧ backward z ∈ B}) ∧
      (∀ A : Set (Fin (ℓ + 1) → Cube n r),
        μ.real {z | pathGraph z ℓ = g ∧ forward z ∈ A} =
          μ.real {z | pathGraph z ℓ = g ∧ backward z ∈ A}) := by
  intro μ forward backward g
  have F := main_formula (n := n) (r := r) ℓ p τ g
  have e0 : {z | pathGraph z ℓ = g} =
      {z : PathSample n r | pathGraph z ℓ = g ∧ fwd ℓ z ∈ Set.univ ∧ bwd ℓ z ∈ Set.univ} := by
    ext z; simp
  have eA : ∀ A : Set (Fin (ℓ + 1) → Cube n r), {z | pathGraph z ℓ = g ∧ forward z ∈ A} =
      {z : PathSample n r | pathGraph z ℓ = g ∧ fwd ℓ z ∈ A ∧ bwd ℓ z ∈ Set.univ} := by
    intro A; ext z; simp only [Set.mem_setOf_eq, Set.mem_univ, and_true]; rfl
  have eB : ∀ B : Set (Fin (ℓ + 1) → Cube n r), {z | pathGraph z ℓ = g ∧ backward z ∈ B} =
      {z : PathSample n r | pathGraph z ℓ = g ∧ fwd ℓ z ∈ Set.univ ∧ bwd ℓ z ∈ B} := by
    intro B; ext z; simp only [Set.mem_setOf_eq, Set.mem_univ, true_and]; rfl
  have eAB : ∀ A B : Set (Fin (ℓ + 1) → Cube n r),
      {z | pathGraph z ℓ = g ∧ forward z ∈ A ∧ backward z ∈ B} =
      {z : PathSample n r | pathGraph z ℓ = g ∧ fwd ℓ z ∈ A ∧ bwd ℓ z ∈ B} := by
    intro A B; rfl
  refine ⟨fun A B => ?_, fun A => ?_⟩
  · show (pathLaw n r p τ).real _ * (pathLaw n r p τ).real _ =
      (pathLaw n r p τ).real _ * (pathLaw n r p τ).real _
    rw [eAB, e0, eA, eB, F, F, F, F]
    ring
  · show (pathLaw n r p τ).real _ = (pathLaw n r p τ).real _
    rw [eA, eB, F, F]
    ring
