-- Prove2me | solution 1 for MultiSpinCounting.Positive.soundness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:41.57513+00:00
-- url     : https://prove2.me/submissions/5839347a-ef3d-4245-8798-a313cdee07ca

import Mathlib
import Definitions.hex_d6.hex_f1.Def_MultiSpinCounting_Positive_Polytopes
import Theorems.hex_e7.hex_c8.Thm_MultiSpinCounting_Positive_lemma_3_2

namespace SND
open MultiSpinCounting.Positive

theorem roundStep_pos (P : ℕ) (x : ℝ) : (0:ℝ) < (roundStep P x : ℝ) := by
  unfold roundStep; push_cast; positivity

theorem roundStep_le (P : ℕ) (hP : 1 ≤ P) {x : ℝ} (hx : 0 < x) : (roundStep P x : ℝ) ≤ x := by
  unfold roundStep roundExponent
  push_cast
  set e : ℤ := ⌊Real.log x / Real.log 2⌋
  have he : (e:ℝ) ≤ Real.logb 2 x := Int.floor_le _
  have h2 : (2:ℝ)^(e:ℝ) ≤ x := (Real.le_logb_iff_rpow_le (by norm_num) hx).1 he
  calc (2:ℝ)^(e - (P:ℤ) + 1) ≤ (2:ℝ)^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = (2:ℝ)^(e:ℝ) := (Real.rpow_intCast 2 e).symm
    _ ≤ x := h2

theorem roundDown_cast (P : ℕ) (x : ℝ) :
    (roundDown P x : ℝ) = (roundStep P x : ℝ) * (⌊x / (roundStep P x : ℝ)⌋ : ℝ) := by
  unfold roundDown; push_cast; ring

theorem roundUp_cast (P : ℕ) (x : ℝ) :
    (roundUp P x : ℝ) = (roundStep P x : ℝ) * (⌈x / (roundStep P x : ℝ)⌉ : ℝ) := by
  unfold roundUp; push_cast; ring

theorem roundDown_le (P : ℕ) (x : ℝ) : (roundDown P x : ℝ) ≤ x := by
  rw [roundDown_cast]
  have hs := roundStep_pos P x
  calc (roundStep P x : ℝ) * (⌊x / (roundStep P x : ℝ)⌋ : ℝ)
      ≤ (roundStep P x : ℝ) * (x / (roundStep P x : ℝ)) :=
        mul_le_mul_of_nonneg_left (Int.floor_le _) hs.le
    _ = x := by field_simp

theorem le_roundUp (P : ℕ) (x : ℝ) : x ≤ (roundUp P x : ℝ) := by
  rw [roundUp_cast]
  have hs := roundStep_pos P x
  calc x = (roundStep P x : ℝ) * (x / (roundStep P x : ℝ)) := by field_simp
    _ ≤ (roundStep P x : ℝ) * (⌈x / (roundStep P x : ℝ)⌉ : ℝ) :=
        mul_le_mul_of_nonneg_left (Int.le_ceil _) hs.le

theorem roundDown_pos (P : ℕ) (hP : 1 ≤ P) {x : ℝ} (hx : 0 < x) : (0:ℝ) < (roundDown P x : ℝ) := by
  rw [roundDown_cast]
  have hs := roundStep_pos P x
  have h1 : (1:ℝ) ≤ x / (roundStep P x : ℝ) := by
    rw [le_div_iff₀ hs]; simpa using roundStep_le P hP hx
  have h2 : (1:ℤ) ≤ ⌊x / (roundStep P x : ℝ)⌋ := Int.le_floor.2 (by simpa using h1)
  have h3 : (1:ℝ) ≤ (⌊x / (roundStep P x : ℝ)⌋ : ℝ) := by exact_mod_cast h2
  positivity

theorem roundUp_pos (P : ℕ) {x : ℝ} (hx : 0 < x) : (0:ℝ) < (roundUp P x : ℝ) :=
  lt_of_lt_of_le hx (le_roundUp P x)

/-! finiteMin / finiteMax -/

theorem finiteMin_le {q : ℕ} (f : Fin q → ℚ) (c : Fin q) : finiteMin f ≤ f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty := ⟨f c, Finset.mem_image_of_mem f (Finset.mem_univ c)⟩
  unfold finiteMin
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ c))

theorem le_finiteMax {q : ℕ} (f : Fin q → ℚ) (c : Fin q) : f c ≤ finiteMax f := by
  classical
  have hne : (Finset.univ.image f).Nonempty := ⟨f c, Finset.mem_image_of_mem f (Finset.mem_univ c)⟩
  unfold finiteMax
  rw [dif_pos hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ c))

theorem exists_finiteMin {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) : ∃ c, finiteMin f = f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty :=
    ⟨f ⟨0, hq⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  unfold finiteMin
  rw [dif_pos hne]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
  exact ⟨c, hc.symm⟩

theorem exists_finiteMax {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) : ∃ c, finiteMax f = f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty :=
    ⟨f ⟨0, hq⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  unfold finiteMax
  rw [dif_pos hne]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
  exact ⟨c, hc.symm⟩

/-! The shape of the polytope rows -/

@[simp] theorem cast_ite' (p : Prop) [Decidable p] (x y : ℚ) :
    (((if p then x else y : ℚ)) : ℝ) = if p then (x : ℝ) else (y : ℝ) := by
  split_ifs <;> rfl

/-- The ratio polytope `{z ≥ 0, ∑ z = 1, L_ab z_b ≤ z_a ≤ U_ab z_b (a ≠ b)}`. -/
def rset {q : ℕ} (L U : Fin q → Fin q → ℚ) : Set (Fin q → ℝ) :=
  {z | (∀ a, 0 ≤ z a) ∧ ∑ a, z a = 1 ∧
    ∀ a b, b ≠ a → (L a b : ℝ) * z b ≤ z a ∧ z a ≤ (U a b : ℝ) * z b}

theorem row_neg {q : ℕ} (a : Fin q) (z : Fin q → ℝ) :
    ∑ c, (((if c = a then -1 else 0 : ℚ)) : ℝ) * z c = - z a := by
  simp [ite_mul]

theorem row_L {q : ℕ} (a b : Fin q) (l : ℚ) (z : Fin q → ℝ) :
    ∑ c, ((((if c = b then l else 0) - (if c = a then 1 else 0) : ℚ)) : ℝ) * z c
      = (l : ℝ) * z b - z a := by
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem row_U {q : ℕ} (a b : Fin q) (u : ℚ) (z : Fin q → ℝ) :
    ∑ c, ((((if c = a then 1 else 0) - (if c = b then u else 0) : ℚ)) : ℝ) * z c
      = z a - (u : ℝ) * z b := by
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem polySet_makePoly_nbr {n q : ℕ} (Φ : Instance n q ℚ) (v : Fin n)
    (L U : Fin q → Fin q → ℚ) (h : (neighbors Φ v).Nonempty) :
    polySet (makePoly Φ v L U) = rset L U := by
  ext z
  simp only [polySet, makePoly, if_pos h, Set.mem_setOf_eq, rset]
  constructor
  · intro H
    refine ⟨fun a => ?_, ?_, fun a b hba => ⟨?_, ?_⟩⟩
    · have := H _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩)))
      rw [row_neg] at this; push_cast at this; linarith
    · have h1 := H (fun _ => 1, 1) (List.mem_append_left _ (List.mem_append_right _ (by simp)))
      have h2 := H (fun _ => -1, -1) (List.mem_append_left _ (List.mem_append_right _ (by simp)))
      simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at h1 h2
      linarith
    · have := H _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a,
        List.mem_flatMap.2 ⟨b, List.mem_filter.2 ⟨List.mem_finRange b, by simpa using hba⟩,
          List.mem_cons_self⟩⟩))
      rw [row_L] at this; push_cast at this; linarith
    · have := H _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a,
        List.mem_flatMap.2 ⟨b, List.mem_filter.2 ⟨List.mem_finRange b, by simpa using hba⟩,
          List.mem_cons_of_mem _ List.mem_cons_self⟩⟩))
      rw [row_U] at this; push_cast at this; linarith
  · rintro ⟨h0, h1, h2⟩ r hr
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (⟨a, rfl⟩ | rfl | rfl) | ⟨a, b, hba, rfl | rfl⟩
    · rw [row_neg]; push_cast; linarith [h0 a]
    · simp [h1]
    · simp [h1]
    · rw [row_L]; push_cast; linarith [(h2 a b (by simpa using hba)).1]
    · rw [row_U]; push_cast; linarith [(h2 a b (by simpa using hba)).2]

theorem polySet_makePoly_iso {n q : ℕ} (Φ : Instance n q ℚ) (v : Fin n)
    (L U : Fin q → Fin q → ℚ) (h : ¬ (neighbors Φ v).Nonempty) :
    polySet (makePoly Φ v L U) =
      {fun a => ((Φ.field v a / ∑ c, Φ.field v c : ℚ) : ℝ)} := by
  ext z
  simp only [polySet, makePoly, if_neg h, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro H
    funext a
    have h1 := H _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a, List.mem_cons_self⟩)
    have h2 := H _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
    simp only [cast_ite', Rat.cast_one, Rat.cast_zero, Rat.cast_neg, ite_mul, one_mul, zero_mul,
      neg_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1 h2
    linarith
  · rintro rfl r hr
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    obtain ⟨a, rfl | rfl⟩ := hr
    · simp [ite_mul]
    · simp [ite_mul]

end SND


namespace SND
open MultiSpinCounting.Positive

theorem isClosed_polySet {q : ℕ} (B : PolyData q) : IsClosed (polySet B) := by
  have : polySet B = ⋂ r ∈ B.rows, {z : Fin q → ℝ | ∑ a, (r.1 a : ℝ) * z a ≤ (r.2 : ℝ)} := by
    ext z; simp [polySet]
  rw [this]
  refine isClosed_biInter fun r _ => isClosed_le ?_ continuous_const
  exact continuous_finset_sum _ fun a _ => continuous_const.mul (continuous_apply a)

/-- A closed subset of the unit cube is compact. -/
theorem isCompact_of_cube {q : ℕ} {T : Set (Fin q → ℝ)} (hT : IsClosed T)
    (hsub : ∀ z ∈ T, ∀ a, 0 ≤ z a ∧ z a ≤ 1) : IsCompact T := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin q => Set.Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hK.of_isClosed_subset hT fun z hz => by
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]; exact hsub z hz

theorem simplex_le_one {q : ℕ} {z : Fin q → ℝ} (h0 : ∀ a, 0 ≤ z a) (h1 : ∑ a, z a = 1)
    (a : Fin q) : z a ≤ 1 := by
  rw [← h1]; exact Finset.single_le_sum (fun b _ => h0 b) (Finset.mem_univ a)

theorem simplex_pos {q : ℕ} {z : Fin q → ℝ} (h0 : ∀ a, 0 ≤ z a) (h1 : ∑ a, z a = 1)
    (hL : ∀ a c, c ≠ a → ∃ l : ℝ, 0 < l ∧ l * z c ≤ z a) (a : Fin q) : 0 < z a := by
  obtain ⟨c, hc⟩ : ∃ c, 0 < z c := by
    by_contra H; push Not at H
    have : ∑ a, z a ≤ 0 := Finset.sum_nonpos fun b _ => H b
    linarith
  by_cases hca : c = a
  · exact hca ▸ hc
  · obtain ⟨l, hl, hle⟩ := hL a c hca
    exact lt_of_lt_of_le (mul_pos hl hc) hle

/-- Hilbert-diameter attainment on a nonempty compact set of positive vectors. -/
theorem hilbert_attained {q : ℕ} (hq : 0 < q) {T : Set (Fin q → ℝ)} (hc : IsCompact T)
    (hne : T.Nonempty) (hp : ∀ z ∈ T, ∀ a, 0 < z a) :
    BddAbove (hilbertValues T) ∧
      ∃ x ∈ T, ∃ y ∈ T, CompOT.Sinkhorn.hilbertMetric x y = hilbertDiameter T := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  set g : (Fin q → ℝ) × (Fin q → ℝ) → ℝ := fun p =>
    Finset.univ.sup' Finset.univ_nonempty fun i =>
      Finset.univ.sup' Finset.univ_nonempty fun j => p.1 i * p.2 j / (p.1 j * p.2 i) with hg
  have hgeq : ∀ p : (Fin q → ℝ) × (Fin q → ℝ),
      CompOT.Sinkhorn.hilbertMetric p.1 p.2 = Real.log (g p) := by
    intro p
    simp only [CompOT.Sinkhorn.hilbertMetric, hg, Finset.sup'_univ_eq_ciSup]
  have himg : hilbertValues T =
      (fun p : (Fin q → ℝ) × (Fin q → ℝ) => Real.log (g p)) '' (T ×ˢ T) := by
    ext r
    simp only [hilbertValues, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, (hgeq (x, y)).symm⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, (hgeq (x, y)).symm⟩
  have hgpos : ∀ p ∈ T ×ˢ T, 0 < g p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have i0 : Fin q := ⟨0, hq⟩
    refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ i0))
    refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ i0))
    have := hp x hx i0; have := hp y hy i0
    positivity
  have hcont : ContinuousOn (fun p : (Fin q → ℝ) × (Fin q → ℝ) => Real.log (g p)) (T ×ˢ T) := by
    refine ContinuousOn.log ?_ fun p hp' => (hgpos p hp').ne'
    refine ContinuousOn.finset_sup'_apply _ fun i _ => ?_
    refine ContinuousOn.finset_sup'_apply _ fun j _ => ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have := hp x hx j; have := hp y hy i
    positivity
  have hK : IsCompact (hilbertValues T) := himg ▸ (hc.prod hc).image_of_continuousOn hcont
  have hne' : (hilbertValues T).Nonempty := by
    obtain ⟨x, hx⟩ := hne; exact ⟨_, x, hx, x, hx, rfl⟩
  refine ⟨hK.bddAbove, ?_⟩
  obtain ⟨x, hx, y, hy, h⟩ := hK.sSup_mem hne'
  exact ⟨x, hx, y, hy, h.symm⟩

/-! Positivity facts for real instances -/

theorem weight_pos {n q : ℕ} (Ψ : Instance n q ℝ) (hΨ : IsPositive Ψ)
    (σ : {u // u ∈ Ψ.active} → Fin q) : 0 < weight Ψ σ := by
  classical
  unfold weight
  refine mul_pos (Finset.prod_pos fun u _ => hΨ.1 u.val u.2 _) ?_
  refine Finset.prod_pos fun u _ => Finset.prod_pos fun w _ => ?_
  split_ifs with h
  · exact (hΨ.2 u.val u.2 w.val w.2 h.2).1 _ _
  · exact one_pos

theorem partition_pos {n q : ℕ} (hq : 0 < q) (Ψ : Instance n q ℝ) (hΨ : IsPositive Ψ) :
    0 < partition Ψ := by
  classical
  unfold partition
  exact Finset.sum_pos (fun σ _ => weight_pos Ψ hΨ σ) ⟨fun _ => ⟨0, hq⟩, Finset.mem_univ _⟩

theorem marginal_eq {n q : ℕ} (Ψ : Instance n q ℝ) (v : Fin n) (hv : v ∈ Ψ.active) (a : Fin q) :
    marginal Ψ v a = (∑ σ : ({u // u ∈ Ψ.active} → Fin q),
      if σ ⟨v, hv⟩ = a then weight Ψ σ else 0) / partition Ψ := by
  classical
  unfold marginal
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [dif_pos hv]

theorem marginal_pos {n q : ℕ} (hq : 0 < q) (Ψ : Instance n q ℝ) (hΨ : IsPositive Ψ)
    (v : Fin n) (hv : v ∈ Ψ.active) (a : Fin q) : 0 < marginal Ψ v a := by
  classical
  rw [marginal_eq Ψ v hv a]
  refine div_pos ?_ (partition_pos hq Ψ hΨ)
  have h1 : (if (fun _ => a : {u // u ∈ Ψ.active} → Fin q) ⟨v, hv⟩ = a
      then weight Ψ (fun _ => a) else 0) = weight Ψ (fun _ => a) := if_pos rfl
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun σ : ({u // u ∈ Ψ.active} → Fin q) =>
    if σ ⟨v, hv⟩ = a then weight Ψ σ else 0) (fun σ _ => ?_) (Finset.mem_univ (fun _ => a)))
  · rw [h1]; exact weight_pos Ψ hΨ _
  · split_ifs
    · exact (weight_pos Ψ hΨ σ).le
    · exact le_rfl

theorem marginal_sum {n q : ℕ} (hq : 0 < q) (Ψ : Instance n q ℝ) (hΨ : IsPositive Ψ)
    (v : Fin n) (hv : v ∈ Ψ.active) : ∑ a, marginal Ψ v a = 1 := by
  classical
  simp only [marginal_eq Ψ v hv]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact div_self (partition_pos hq Ψ hΨ).ne'

/-! Casting and positivity of derived instances -/

theorem isPositive_real {n q : ℕ} (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) :
    IsPositive (realInstance Φ) := by
  refine ⟨fun u hu a => ?_, fun u hu w hw h => ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩⟩
  · exact Rat.cast_pos.2 (hΦ.1 u hu a)
  · exact Rat.cast_pos.2 ((hΦ.2 u hu w hw h).1 a b)
  · show ((Φ.interaction u w a b : ℚ) : ℝ) = ((Φ.interaction w u a b : ℚ) : ℝ)
    rw [(hΦ.2 u hu w hw h).2.1 a b]
  · show ((Φ.interaction u w a b : ℚ) : ℝ) = ((Φ.interaction u w b a : ℚ) : ℝ)
    rw [(hΦ.2 u hu w hw h).2.2 a b]

theorem neighbors_real {n q : ℕ} (Φ : Instance n q ℚ) (v : Fin n) :
    neighbors (realInstance Φ) v = neighbors Φ v := rfl

theorem child_real {n q : ℕ} (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q) :
    child (realInstance Φ) v i a b = realInstance (child Φ v i a b) := by
  have hn : neighbors (realInstance Φ) v = neighbors Φ v := rfl
  unfold child
  simp only [hn]
  unfold realInstance
  congr 1
  funext u c
  by_cases h1 : u ∈ neighbors Φ v <;> by_cases h2 : u < i <;> by_cases h3 : i < u <;>
    simp [h1, h2, h3]

theorem mem_neighbors {n q : ℕ} {R : Type} (Φ : Instance n q R) (v u : Fin n) :
    u ∈ neighbors Φ v ↔ u ∈ Φ.active ∧ Φ.graph.Adj v u := by
  classical
  unfold neighbors
  simp [Finset.mem_filter]

theorem child_active {n q : ℕ} {R : Type} [Mul R] (Φ : Instance n q R) (v i : Fin n)
    (a b : Fin q) : (child Φ v i a b).active = Φ.active.erase v := rfl

theorem child_interaction {n q : ℕ} {R : Type} [Mul R] (Φ : Instance n q R) (v i : Fin n)
    (a b : Fin q) : (child Φ v i a b).interaction = Φ.interaction := rfl

theorem child_graph {n q : ℕ} {R : Type} [Mul R] (Φ : Instance n q R) (v i : Fin n)
    (a b : Fin q) : (child Φ v i a b).graph = Φ.graph := rfl

theorem isPositive_child {n q : ℕ} (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v i : Fin n)
    (hv : v ∈ Φ.active) (a b : Fin q) : IsPositive (child Φ v i a b) := by
  classical
  refine ⟨fun u hu c => ?_, fun u hu w hw h => ?_⟩
  · rw [child_active, Finset.mem_erase] at hu
    have hu' := hu.2
    show 0 < (if u ∈ neighbors Φ v then
      if u < i then Φ.interaction v u a c * Φ.field u c
      else if i < u then Φ.interaction v u b c * Φ.field u c
      else Φ.field u c else Φ.field u c)
    split_ifs with h1 h2 h3
    · exact mul_pos (((hΦ.2 v hv u hu' ((mem_neighbors Φ v u).1 h1).2)).1 _ _) (hΦ.1 u hu' c)
    · exact mul_pos (((hΦ.2 v hv u hu' ((mem_neighbors Φ v u).1 h1).2)).1 _ _) (hΦ.1 u hu' c)
    · exact hΦ.1 u hu' c
    · exact hΦ.1 u hu' c
  · rw [child_active, Finset.mem_erase] at hu hw
    exact hΦ.2 u hu.2 w hw.2 h

theorem mem_child_active {n q : ℕ} (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q)
    (hi : i ∈ neighbors Φ v) : i ∈ (child Φ v i a b).active := by
  rw [child_active, Finset.mem_erase]
  obtain ⟨h1, h2⟩ := (mem_neighbors Φ v i).1 hi
  exact ⟨fun h => (h ▸ h2 : Φ.graph.Adj v v).ne rfl, h1⟩

end SND


namespace SND
open MultiSpinCounting.Positive

theorem mediant_lower {q : ℕ} (α β p : Fin q → ℝ) (m : ℝ) (hp : ∀ c, 0 ≤ p c)
    (hβ : 0 < ∑ c, β c * p c) (hm : ∀ c, m * β c ≤ α c) :
    m ≤ (∑ c, α c * p c) / ∑ c, β c * p c := by
  rw [le_div_iff₀ hβ, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => by
    have := mul_le_mul_of_nonneg_right (hm c) (hp c); linarith

theorem mediant_upper {q : ℕ} (α β p : Fin q → ℝ) (M : ℝ) (hp : ∀ c, 0 ≤ p c)
    (hβ : 0 < ∑ c, β c * p c) (hM : ∀ c, α c ≤ M * β c) :
    (∑ c, α c * p c) / ∑ c, β c * p c ≤ M := by
  rw [div_le_iff₀ hβ, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => by
    have := mul_le_mul_of_nonneg_right (hM c) (hp c); linarith

theorem rr_facts {n q : ℕ} (hq : 0 < q) (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q)
    (hA : ∀ a c, 0 < Φ.interaction v i a c) (T : Set (Fin q → ℝ)) (hc : IsCompact T)
    (hne : T.Nonempty) (hp : ∀ z ∈ T, ∀ c, 0 < z c) :
    (∀ z ∈ T, 0 < ∑ c, (Φ.interaction v i b c : ℝ) * z c) ∧
    (∃ z ∈ T, IsLeast (rowRatio Φ v i a b '' T) (rowRatio Φ v i a b z) ∧
      0 < rowRatio Φ v i a b z) ∧
    (∃ z ∈ T, IsGreatest (rowRatio Φ v i a b '' T) (rowRatio Φ v i a b z)) := by
  have hne' : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hden : ∀ (d : Fin q), ∀ z ∈ T, 0 < ∑ c, (Φ.interaction v i d c : ℝ) * z c :=
    fun d z hz => Finset.sum_pos (fun c _ => mul_pos (Rat.cast_pos.2 (hA d c)) (hp z hz c)) hne'
  have hcont : ContinuousOn (rowRatio Φ v i a b) T := by
    unfold rowRatio
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (hden b z hz).ne'
  refine ⟨hden b, ?_, ?_⟩
  · obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hne hcont
    refine ⟨z, hz, ⟨Set.mem_image_of_mem _ hz, ?_⟩, div_pos (hden a z hz) (hden b z hz)⟩
    rintro _ ⟨w, hw, rfl⟩; exact hmin hw
  · obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn hne hcont
    refine ⟨z, hz, ⟨Set.mem_image_of_mem _ hz, ?_⟩⟩
    rintro _ ⟨w, hw, rfl⟩; exact hmax hw

theorem ratio_formula {n q : ℕ} (hq : 0 < q) (Φ : Instance n q ℚ) (hΦ : IsPositive Φ)
    (v : Fin n) (hv : v ∈ Φ.active) (a b : Fin q) :
    marginal (realInstance Φ) v a / marginal (realInstance Φ) v b =
      (Φ.field v a : ℝ) / (Φ.field v b : ℝ) * ∏ i ∈ neighbors Φ v,
        rowRatio Φ v i a b (fun k => marginal (realInstance (child Φ v i a b)) i k) := by
  have h := lemma_3_2 hq (realInstance Φ) (isPositive_real Φ hΦ) v hv a b
  simp only [child_real] at h
  rw [h]; rfl

theorem marginal_iso {n q : ℕ} (hq : 0 < q) (Φ : Instance n q ℚ) (hΦ : IsPositive Φ)
    (v : Fin n) (hv : v ∈ Φ.active) (hnb : ¬ (neighbors Φ v).Nonempty) :
    (fun a => marginal (realInstance Φ) v a) =
      fun a => ((Φ.field v a / ∑ c, Φ.field v c : ℚ) : ℝ) := by
  have hemp : neighbors Φ v = ∅ := Finset.not_nonempty_iff_eq_empty.1 hnb
  have hmpos : ∀ a, 0 < marginal (realInstance Φ) v a :=
    fun a => marginal_pos hq _ (isPositive_real Φ hΦ) v hv a
  have hlam : ∀ a, (0:ℝ) < (Φ.field v a : ℝ) := fun a => Rat.cast_pos.2 (hΦ.1 v hv a)
  have hrel : ∀ a b, marginal (realInstance Φ) v a * (Φ.field v b : ℝ) =
      marginal (realInstance Φ) v b * (Φ.field v a : ℝ) := by
    intro a b
    have h := ratio_formula hq Φ hΦ v hv a b
    rw [hemp, Finset.prod_empty, mul_one, div_eq_div_iff (hmpos b).ne' (hlam b).ne'] at h
    linarith
  have hsum : ∑ a, marginal (realInstance Φ) v a = 1 :=
    marginal_sum hq _ (isPositive_real Φ hΦ) v hv
  funext a
  have hS : (0:ℝ) < ∑ c, (Φ.field v c : ℝ) :=
    Finset.sum_pos (fun c _ => hlam c) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  push_cast
  rw [eq_div_iff hS.ne', Finset.mul_sum]
  calc ∑ i, marginal (realInstance Φ) v a * (Φ.field v i : ℝ)
        = ∑ i, marginal (realInstance Φ) v i * (Φ.field v a : ℝ) :=
        Finset.sum_congr rfl fun i _ => hrel a i
    _ = (Φ.field v a : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The good properties of a polytope proved by the induction. -/
def Good {q : ℕ} (T : Set (Fin q → ℝ)) (m : Fin q → ℝ) : Prop :=
  IsCompact T ∧ (∀ z ∈ T, ∀ a, 0 < z a) ∧ m ∈ T

theorem good_nbr {n q : ℕ} (hq : 0 < q) (Φ : Instance n q ℚ) (hΦ : IsPositive Φ)
    (v : Fin n) (hv : v ∈ Φ.active) (hnb : (neighbors Φ v).Nonempty) (L U : Fin q → Fin q → ℚ)
    (hL : ∀ a b, b ≠ a → (0:ℝ) < (L a b : ℝ))
    (hb : ∀ a b, b ≠ a →
      (L a b : ℝ) ≤ marginal (realInstance Φ) v a / marginal (realInstance Φ) v b ∧
      marginal (realInstance Φ) v a / marginal (realInstance Φ) v b ≤ (U a b : ℝ)) :
    Good (polySet (makePoly Φ v L U)) (fun a => marginal (realInstance Φ) v a) := by
  have hE := polySet_makePoly_nbr Φ v L U hnb
  refine ⟨isCompact_of_cube (isClosed_polySet _) fun z hz a => ?_, fun z hz a => ?_, ?_⟩
  · rw [hE] at hz; exact ⟨hz.1 a, simplex_le_one hz.1 hz.2.1 a⟩
  · rw [hE] at hz
    exact simplex_pos hz.1 hz.2.1 (fun a c hca => ⟨_, hL a c hca, (hz.2.2 a c hca).1⟩) a
  · rw [hE]
    have hmpos : ∀ a, 0 < marginal (realInstance Φ) v a :=
      fun a => marginal_pos hq _ (isPositive_real Φ hΦ) v hv a
    refine ⟨fun a => (hmpos a).le, marginal_sum hq _ (isPositive_real Φ hΦ) v hv,
      fun a b hba => ⟨?_, ?_⟩⟩
    · exact (le_div_iff₀ (hmpos b)).1 (hb a b hba).1
    · exact (div_le_iff₀ (hmpos b)).1 (hb a b hba).2

theorem good_iso {n q : ℕ} (hq : 0 < q) (Φ : Instance n q ℚ) (hΦ : IsPositive Φ)
    (v : Fin n) (hv : v ∈ Φ.active) (hnb : ¬ (neighbors Φ v).Nonempty)
    (L U : Fin q → Fin q → ℚ) :
    Good (polySet (makePoly Φ v L U)) (fun a => marginal (realInstance Φ) v a) := by
  rw [polySet_makePoly_iso Φ v L U hnb, marginal_iso hq Φ hΦ v hv hnb]
  refine ⟨isCompact_singleton, fun z hz a => ?_, rfl⟩
  rw [Set.mem_singleton_iff] at hz
  subst hz
  have hlam : ∀ a, 0 < Φ.field v a := fun a => hΦ.1 v hv a
  have hS : 0 < ∑ c, Φ.field v c := Finset.sum_pos (fun c _ => hlam c) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  exact Rat.cast_pos.2 (div_pos (hlam a) hS)

theorem adj_pos {n q : ℕ} (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v i : Fin n)
    (hv : v ∈ Φ.active) (hi : i ∈ neighbors Φ v) : ∀ a c, 0 < Φ.interaction v i a c := by
  obtain ⟨h1, h2⟩ := (mem_neighbors Φ v i).1 hi
  exact (hΦ.2 v hv i h1 h2).1

theorem good_all {n q : ℕ} (hq : 0 < q) (P : ℕ) (hP : 1 ≤ P) :
    ∀ (t : ℕ) (Φ : Instance n q ℚ), IsPositive Φ → ∀ v ∈ Φ.active,
      Good (polytope P t Φ v) (fun a => marginal (realInstance Φ) v a) := by
  intro t
  induction t with
  | zero =>
    intro Φ hΦ v hv
    show Good (polySet (makePoly Φ v _ _)) _
    by_cases hnb : (neighbors Φ v).Nonempty
    swap
    · exact good_iso hq Φ hΦ v hv hnb _ _
    refine good_nbr hq Φ hΦ v hv hnb _ _ (fun a b _ => ?_) (fun a b _ => ?_)
    · have hlam : ∀ a, 0 < Φ.field v a := fun a => hΦ.1 v hv a
      refine Rat.cast_pos.2 (mul_pos (div_pos (hlam a) (hlam b)) (Finset.prod_pos fun i hi => ?_))
      obtain ⟨c, hc⟩ := exists_finiteMin hq
        (fun c => Φ.interaction v i a c / Φ.interaction v i b c)
      rw [hc]; exact div_pos (adj_pos Φ hΦ v i hv hi a c) (adj_pos Φ hΦ v i hv hi b c)
    · rw [ratio_formula hq Φ hΦ v hv a b]
      have hlam : ∀ a, (0:ℝ) < (Φ.field v a : ℝ) := fun a => Rat.cast_pos.2 (hΦ.1 v hv a)
      push_cast
      have hfac : ∀ i ∈ neighbors Φ v,
          ((finiteMin (fun c => Φ.interaction v i a c / Φ.interaction v i b c) : ℚ) : ℝ) ≤
            rowRatio Φ v i a b (fun k => marginal (realInstance (child Φ v i a b)) i k) ∧
          rowRatio Φ v i a b (fun k => marginal (realInstance (child Φ v i a b)) i k) ≤
            ((finiteMax (fun c => Φ.interaction v i a c / Φ.interaction v i b c) : ℚ) : ℝ) ∧
          0 ≤ ((finiteMin (fun c => Φ.interaction v i a c / Φ.interaction v i b c) : ℚ) : ℝ) := by
        intro i hi
        have hA := adj_pos Φ hΦ v i hv hi
        have hpp : ∀ k, 0 ≤ marginal (realInstance (child Φ v i a b)) i k := fun k =>
          (marginal_pos hq _ (isPositive_real _ (isPositive_child Φ hΦ v i hv a b)) i
            (mem_child_active Φ v i a b hi) k).le
        have hden : 0 < ∑ c, (Φ.interaction v i b c : ℝ) *
            marginal (realInstance (child Φ v i a b)) i c := by
          refine Finset.sum_pos (fun c _ => mul_pos (Rat.cast_pos.2 (hA b c)) ?_)
            ⟨⟨0, hq⟩, Finset.mem_univ _⟩
          exact marginal_pos hq _ (isPositive_real _ (isPositive_child Φ hΦ v i hv a b)) i
            (mem_child_active Φ v i a b hi) c
        refine ⟨mediant_lower _ _ _ _ hpp hden fun c => ?_,
          mediant_upper _ _ _ _ hpp hden fun c => ?_, ?_⟩
        · have h1 := finiteMin_le (fun c => Φ.interaction v i a c / Φ.interaction v i b c) c
          have h2 : ((finiteMin (fun c => Φ.interaction v i a c / Φ.interaction v i b c) : ℚ) : ℝ)
              ≤ (Φ.interaction v i a c : ℝ) / (Φ.interaction v i b c : ℝ) := by
            exact_mod_cast h1
          exact (le_div_iff₀ (Rat.cast_pos.2 (hA b c))).1 h2
        · have h1 := le_finiteMax (fun c => Φ.interaction v i a c / Φ.interaction v i b c) c
          have h2 : (Φ.interaction v i a c : ℝ) / (Φ.interaction v i b c : ℝ) ≤
              ((finiteMax (fun c => Φ.interaction v i a c / Φ.interaction v i b c) : ℚ) : ℝ) := by
            exact_mod_cast h1
          exact (div_le_iff₀ (Rat.cast_pos.2 (hA b c))).1 h2
        · obtain ⟨c, hc⟩ := exists_finiteMin hq
            (fun c => Φ.interaction v i a c / Φ.interaction v i b c)
          rw [hc]; exact_mod_cast (div_pos (hA a c) (hA b c)).le
      have hdiv : (0:ℝ) ≤ (Φ.field v a : ℝ) / (Φ.field v b : ℝ) := (div_pos (hlam a) (hlam b)).le
      constructor
      · exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i hi => (hfac i hi).2.2)
          (fun i hi => (hfac i hi).1)) hdiv
      · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i hi => ?_)
          (fun i hi => (hfac i hi).2.1)) hdiv
        exact le_trans (hfac i hi).2.2 (hfac i hi).1
  | succ s ih =>
    intro Φ hΦ v hv
    show Good (polySet (makePoly Φ v _ _)) _
    by_cases hnb : (neighbors Φ v).Nonempty
    swap
    · exact good_iso hq Φ hΦ v hv hnb _ _
    -- facts about each child
    have hch : ∀ a b, ∀ i ∈ neighbors Φ v,
        let T := polytope P s (child Φ v i a b) i
        let f := rowRatio Φ v i a b
        let p := fun k => marginal (realInstance (child Φ v i a b)) i k
        (0:ℝ) < sInf (f '' T) ∧ sInf (f '' T) ≤ f p ∧ f p ≤ sSup (f '' T) := by
      intro a b i hi
      have hA := adj_pos Φ hΦ v i hv hi
      obtain ⟨hc, hpos, hpm⟩ := ih (child Φ v i a b) (isPositive_child Φ hΦ v i hv a b) i
        (mem_child_active Φ v i a b hi)
      obtain ⟨-, ⟨z1, hz1, hl, hl0⟩, ⟨z2, hz2, hg⟩⟩ :=
        rr_facts hq Φ v i a b hA _ hc ⟨_, hpm⟩ hpos
      refine ⟨?_, ?_, ?_⟩
      · rw [hl.csInf_eq]; exact hl0
      · rw [hl.csInf_eq]; exact hl.2 (Set.mem_image_of_mem _ hpm)
      · rw [hg.csSup_eq]; exact hg.2 (Set.mem_image_of_mem _ hpm)
    have hlam : ∀ a, (0:ℝ) < (Φ.field v a : ℝ) := fun a => Rat.cast_pos.2 (hΦ.1 v hv a)
    refine good_nbr hq Φ hΦ v hv hnb _ _ (fun a b _ => ?_) (fun a b _ => ?_)
    · push_cast
      refine mul_pos (div_pos (hlam a) (hlam b)) (Finset.prod_pos fun i hi => ?_)
      exact roundDown_pos P hP (hch a b i hi).1
    · rw [ratio_formula hq Φ hΦ v hv a b]
      push_cast
      have hdiv : (0:ℝ) ≤ (Φ.field v a : ℝ) / (Φ.field v b : ℝ) := (div_pos (hlam a) (hlam b)).le
      constructor
      · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i hi => ?_)
          (fun i hi => ?_)) hdiv
        · exact (roundDown_pos P hP (hch a b i hi).1).le
        · exact le_trans (roundDown_le P _) (hch a b i hi).2.1
      · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i hi => ?_)
          (fun i hi => ?_)) hdiv
        · exact le_trans (hch a b i hi).1.le (hch a b i hi).2.1
        · exact le_trans (hch a b i hi).2.2 (le_roundUp P _)

end SND

open MultiSpinCounting.Positive in
theorem solution {n q : ℕ} (hq : 3 ≤ q) (Φ : Instance n q ℚ) (hΦ : IsPositive Φ)
    (P t : ℕ) (hP : 3 ≤ P) (v : Fin n) (hv : v ∈ Φ.active) :
    PolyWellDefined (polytope P t Φ v) ∧
    (match t with | 0 => True | s+1 => ExtremaWellDefined P s Φ v) ∧
    (fun a => marginal (realInstance Φ) v a) ∈ polytope P t Φ v := by
  have hq0 : 0 < q := by omega
  have hP1 : 1 ≤ P := by omega
  obtain ⟨hc, hpos, hm⟩ := SND.good_all hq0 P hP1 t Φ hΦ v hv
  refine ⟨⟨⟨_, hm⟩, hc, hpos, SND.hilbert_attained hq0 hc ⟨_, hm⟩ hpos⟩, ?_, hm⟩
  cases t with
  | zero => trivial
  | succ s =>
    intro a b _ i hi
    obtain ⟨hc', hpos', hpm'⟩ := SND.good_all hq0 P hP1 s (child Φ v i a b)
      (SND.isPositive_child Φ hΦ v i hv a b) i (SND.mem_child_active Φ v i a b hi)
    obtain ⟨h1, h2, h3⟩ := SND.rr_facts hq0 Φ v i a b (SND.adj_pos Φ hΦ v i hv hi) _ hc'
      ⟨_, hpm'⟩ hpos'
    exact ⟨⟨_, hpm'⟩, hc', h1, h2, h3⟩
