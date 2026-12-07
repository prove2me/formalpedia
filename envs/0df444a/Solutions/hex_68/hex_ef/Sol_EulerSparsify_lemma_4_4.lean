-- Prove2me | solution 1 for EulerSparsify.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:14:51.811003+00:00
-- url     : https://prove2.me/submissions/5593345b-5492-4349-bc0a-8f4079f0f723

import Mathlib
import Definitions.hex_28.hex_f8.Def_EulerSparsify_IsNestedER

set_option autoImplicit false

namespace EulerSparsify

theorem es44_geo (J : Finset ℤ) : ∀ a : ℤ, (∀ j ∈ J, j ≤ a) →
    ∑ j ∈ J, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ a ∧
      ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 ≤ 4 / 3 * ((2 : ℝ) ^ a) ^ 2 := by
  induction J using Finset.induction_on_max with
  | empty =>
    intro a _
    simp only [Finset.sum_empty]
    constructor <;> positivity
  | insert m s hlt ih =>
    intro a ha
    have hm : m ∉ s := fun h => lt_irrefl m (hlt m h)
    have hma : m ≤ a := ha m (Finset.mem_insert_self _ _)
    obtain ⟨ih1, ih2⟩ := ih (m - 1) (fun x hx => by have := hlt x hx; omega)
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    have h2 : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ a := zpow_le_zpow_right₀ (by norm_num) hma
    have hpos : 0 ≤ (2 : ℝ) ^ (m - 1) := by positivity
    have hle2 : ((2 : ℝ) ^ m) ^ 2 ≤ ((2 : ℝ) ^ a) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    constructor
    · rw [h2] at hle ⊢; nlinarith
    · rw [h2] at hle2 ⊢; nlinarith

end EulerSparsify

open EulerSparsify in
/-- Lemma 4.4 (Peng–Sachdeva–Zhang–Zhao). -/
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DiGraph V E) (hw : ∀ e, 0 < G.w e) (ρ : ℝ) (P : NestedFamily V E)
    (hP : IsNestedER G ρ P) (e : E) :
    ∑ i ∈ Finset.univ.filter (fun i => e ∈ P.Ed i), P.b G i ≤ 2 * G.w e ∧
      ∑ i ∈ Finset.univ.filter (fun i => e ∈ P.Ed i), P.b G i ^ 2 ≤ 4 / 3 * G.w e ^ 2 := by
  obtain ⟨hsub, -, -, -, -, hdisj, hb, -, -⟩ := hP
  set S := Finset.univ.filter (fun i => e ∈ P.Ed i) with hS
  have hne : (Finset.univ : Finset E).Nonempty := ⟨e, Finset.mem_univ _⟩
  have hwmin : 0 < G.wmin := by
    unfold DiGraph.wmin
    rw [dif_pos hne, Finset.lt_inf'_iff]
    exact fun x _ => hw x
  have hinj : Set.InjOn P.j S := by
    intro i hi i' hi' hj
    by_contra hii
    have h1 := hsub i ((Finset.mem_filter.1 hi).2)
    have h2 := hsub i' ((Finset.mem_filter.1 hi').2)
    simp only [DiGraph.inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.1 (hdisj i i' hii hj) h1.1 h2.1
  have hbdef : ∀ i, P.b G i = (2 : ℝ) ^ (P.j i) * G.wmin := fun i => rfl
  have hs1 : ∑ i ∈ S, P.b G i = G.wmin * ∑ j ∈ S.image P.j, (2 : ℝ) ^ j := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hbdef]; ring
  have hs2 : ∑ i ∈ S, P.b G i ^ 2 = G.wmin ^ 2 * ∑ j ∈ S.image P.j, ((2 : ℝ) ^ j) ^ 2 := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hbdef]; ring
  have hwe := hw e
  rcases (S.image P.j).eq_empty_or_nonempty with hJ | hJ
  · rw [hs1, hs2, hJ]
    simp only [Finset.sum_empty, mul_zero]
    constructor <;> positivity
  · set a := (S.image P.j).max' hJ
    obtain ⟨i0, hi0, hia⟩ := Finset.mem_image.1 ((S.image P.j).max'_mem hJ)
    have hba : (2 : ℝ) ^ a * G.wmin ≤ G.w e := by
      have : a = P.j i0 := hia.symm
      rw [this, ← hbdef]
      exact hb i0 e (Finset.mem_filter.1 hi0).2
    obtain ⟨g1, g2⟩ := es44_geo (S.image P.j) a (fun j hj => (S.image P.j).le_max' j hj)
    have hapos : 0 ≤ (2 : ℝ) ^ a * G.wmin := by positivity
    rw [hs1, hs2]
    constructor
    · calc G.wmin * ∑ j ∈ S.image P.j, (2 : ℝ) ^ j ≤ G.wmin * (2 * (2 : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left g1 hwmin.le
        _ = 2 * ((2 : ℝ) ^ a * G.wmin) := by ring
        _ ≤ 2 * G.w e := by linarith
    · have hsq : ((2 : ℝ) ^ a * G.wmin) ^ 2 ≤ G.w e ^ 2 := pow_le_pow_left₀ hapos hba 2
      calc G.wmin ^ 2 * ∑ j ∈ S.image P.j, ((2 : ℝ) ^ j) ^ 2
            ≤ G.wmin ^ 2 * (4 / 3 * ((2 : ℝ) ^ a) ^ 2) :=
            mul_le_mul_of_nonneg_left g2 (by positivity)
        _ = 4 / 3 * ((2 : ℝ) ^ a * G.wmin) ^ 2 := by ring
        _ ≤ 4 / 3 * G.w e ^ 2 := by linarith

#print axioms solution
