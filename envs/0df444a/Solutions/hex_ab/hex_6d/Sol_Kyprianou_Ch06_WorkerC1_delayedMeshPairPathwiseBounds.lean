-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.delayedMeshPairPathwiseBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:38:45.34243+00:00
-- url     : https://prove2.me/submissions/970113e6-56cb-4fd6-b12c-c3b3272e11dd

import Theorems.hex_42.hex_34.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshFiniteAtomicRepresentation
import Theorems.hex_28.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_finiteMeshUndiscountDifference
import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false
theorem solution
    (x y : Nat → WithTop NNReal) (d f : NNReal) (hd : 0 < d) (hf : 0 < f)
    (hx : ∀ i, x i + (d : WithTop NNReal) ≤ x (i+1))
    (hy : ∀ i, y i + (f : WithTop NNReal) ≤ y (i+1))
    (c a : NNReal) :
    let D (z : Nat → WithTop NNReal) (i : Nat) : Real :=
      if z i = ⊤ then 0 else Real.exp (-(((z i).untopD 0 : NNReal) : Real))
    let Z (z : Nat → WithTop NNReal) (q t : NNReal) : Real :=
      (q : Real) * ∑' i, if z i ≤ (t : WithTop NNReal) then D z i else 0
    (∀ t : NNReal, ∃ u > t, ∀ v ∈ Icc t u, Z x c v = Z x c t ∧ Z y a v = Z y a t) ∧
    (∀ b : NNReal, ∀ e : Real, 0 ≤ e →
      (∀ t : NNReal, t ≤ b → |Z x c t - Z y a t| ≤ e) →
      ∀ t : NNReal, t ≤ b →
        dist (c * ({i : Nat | x i ≤ (t : WithTop NNReal)}.ncard : NNReal))
          (a * ({i : Nat | y i ≤ (t : WithTop NNReal)}.ncard : NNReal)) ≤
          2 * Real.exp (b : Real) * e) := by
  classical
  dsimp only
  constructor
  · intro t
    obtain ⟨U,hU,hUx⟩ := Kyprianou.Ch06.WorkerC1.delayedMeshFiniteAtomicRepresentation x d hd hx (t+1)
    obtain ⟨V,hV,hVy⟩ := Kyprianou.Ch06.WorkerC1.delayedMeshFiniteAtomicRepresentation y f hf hy (t+1)
    let W := (U ∪ V).filter (fun v => t < v)
    have hex : ∃ u : NNReal, t < u ∧ u ≤ t+1 ∧ ∀ v ∈ U ∪ V, t < v → u < v := by
      by_cases hW : W.Nonempty
      · let m := W.min' hW
        have hm := Finset.min'_mem W hW
        have ht : t < m := (Finset.mem_filter.mp hm).2
        have hm' : m ≤ t+1 := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hm).1 with h | h
          · exact hU m h
          · exact hV m h
        obtain ⟨u,htu,hum⟩ := exists_between ht
        exact ⟨u,htu,hum.le.trans hm',fun v hv htv => hum.trans_le
          (Finset.min'_le W v (Finset.mem_filter.mpr ⟨hv,htv⟩))⟩
      · refine ⟨t+1,by simp,le_rfl,?_⟩
        intro v hv ht
        exact False.elim (hW ⟨v,Finset.mem_filter.mpr ⟨hv,ht⟩⟩)
    obtain ⟨u,htu,hub,hu⟩ := hex
    refine ⟨u,htu,?_⟩
    intro v hv
    have hvt : v ≤ t+1 := hv.2.trans hub
    have heq (S : Finset NNReal) (hS : S ⊆ U ∪ V) :
        S.filter (fun z => z ≤ v) = S.filter (fun z => z ≤ t) := by
      ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hz,hzv⟩
        refine ⟨hz,?_⟩
        by_contra! htz
        exact (not_lt_of_ge (hzv.trans hv.2)) (hu z (hS hz) htz)
      · rintro ⟨hz,hzt⟩
        exact ⟨hz,hzt.trans hv.1⟩
    have hxt := (hUx t (by simp)).2
    have hxv := (hUx v hvt).2
    have hyt := (hVy t (by simp)).2
    have hyv := (hVy v hvt).2
    rw [hxv,hxt,hyv,hyt,heq U (Finset.subset_union_left),heq V (Finset.subset_union_right)]
    exact ⟨rfl,rfl⟩
  · intro b e he h t ht
    obtain ⟨U,hU,hUx⟩ := Kyprianou.Ch06.WorkerC1.delayedMeshFiniteAtomicRepresentation x d hd hx t
    obtain ⟨V,hV,hVy⟩ := Kyprianou.Ch06.WorkerC1.delayedMeshFiniteAtomicRepresentation y f hf hy t
    have hUfull : U.filter (fun u => u ≤ t) = U := Finset.filter_eq_self.mpr hU
    have hVfull : V.filter (fun u => u ≤ t) = V := Finset.filter_eq_self.mpr hV
    have hdisc (s : NNReal) :
      |(c : Real) * ∑ u ∈ U.filter (fun u => u ≤ s), Real.exp (-(u : Real)) -
       (a : Real) * ∑ v ∈ V.filter (fun v => v ≤ s), Real.exp (-(v : Real))| ≤ e := by
      by_cases hst : s ≤ t
      · rw [← (hUx s hst).2, ← (hVy s hst).2]
        exact h s (hst.trans ht)
      · have hUf : U.filter (fun u => u ≤ s) = U := Finset.filter_eq_self.mpr
          (fun u hu => (hU u hu).trans (le_of_not_ge hst))
        have hVf : V.filter (fun v => v ≤ s) = V := Finset.filter_eq_self.mpr
          (fun v hv => (hV v hv).trans (le_of_not_ge hst))
        rw [hUf,hVf,← hUfull,← hVfull,← (hUx t le_rfl).2,← (hVy t le_rfl).2]
        exact h t ht
    have hb := Kyprianou.Ch06.WorkerC1.finiteMeshUndiscountDifference U V c a t e he hU hV hdisc
    have hUc := (hUx t le_rfl).1
    have hVc := (hVy t le_rfl).1
    rw [hUfull] at hUc
    rw [hVfull] at hVc
    rw [hUc,hVc] at hb
    change |(c : Real) * _ - (a : Real) * _| ≤ _
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast ht)) (by norm_num)) he)
