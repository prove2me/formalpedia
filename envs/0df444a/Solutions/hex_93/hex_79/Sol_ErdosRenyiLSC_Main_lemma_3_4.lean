-- Prove2me | solution 1 for ErdosRenyiLSC.Main.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:42:24.33615+00:00
-- url     : https://prove2.me/submissions/c10eb54c-0f08-40c1-b647-12d25cac76d1

import Mathlib
import Definitions.hex_09.hex_9b.Def_ErdosRenyiLSC_Main_Setting
import Definitions.hex_9f.hex_98.Def_ErdosRenyiLSC_Main_Resolvent

open ErdosRenyiLSC.Main

open scoped ComplexOrder

namespace ERLSC34Aux

lemma det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∀ i j, A i j = A j i) (z : ℂ) (hz : 0 < z.im) :
    (A.map (fun x : ℝ => (x : ℂ)) - z • (1 : Matrix n n ℂ)).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
  have hH : (A.map (fun x : ℝ => (x : ℂ))).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hA j i]
  have him := hH.im_star_dotProduct_mulVec_self v
  rw [hMv, dotProduct_smul] at him
  have hp := Matrix.dotProduct_star_self_pos_iff.mpr hv
  rw [Complex.pos_iff] at hp
  have hpos := hp.1
  have hreal := hp.2
  simp [← hreal] at him
  rcases him with h1 | h1 <;> linarith


variable {N : ℕ}

/-- Row identity: `X k i * (M Y)_{ij} + X k j = (δ Y)_{kj}`. -/
lemma rowL (M X Y : Fin N → Fin N → ℂ) (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S)
    (hXr : ∀ k ∈ S, ∀ l ∈ S, ∑ m ∈ S, X k m * M m l = if k = l then 1 else 0)
    (hYr : ∀ k ∈ S.erase i, ∀ l ∈ S.erase i,
      ∑ m ∈ S.erase i, M k m * Y m l = if k = l then 1 else 0)
    (k : Fin N) (hk : k ∈ S) (j : Fin N) (hj : j ∈ S.erase i) :
    X k i * (∑ l ∈ S.erase i, M i l * Y l j) + X k j =
      ∑ l ∈ S.erase i, (if k = l then (1 : ℂ) else 0) * Y l j := by
  have h1 : ∑ l ∈ S.erase i, (∑ m ∈ S, X k m * M m l) * Y l j =
      ∑ l ∈ S.erase i, (if k = l then (1 : ℂ) else 0) * Y l j :=
    Finset.sum_congr rfl (fun l hl => by rw [hXr k hk l (Finset.mem_of_mem_erase hl)])
  rw [← h1]
  simp_rw [← Finset.add_sum_erase S _ hi, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun m hm => by rw [hYr m hm j hj])]
  simp [hj]

/-- Column identity: `(Y M)_{ji} X i k + X j k = (Y δ)_{jk}`. -/
lemma colL (M X Y : Fin N → Fin N → ℂ) (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S)
    (hXl : ∀ k ∈ S, ∀ l ∈ S, ∑ m ∈ S, M k m * X m l = if k = l then 1 else 0)
    (hYl : ∀ k ∈ S.erase i, ∀ l ∈ S.erase i,
      ∑ m ∈ S.erase i, Y k m * M m l = if k = l then 1 else 0)
    (k : Fin N) (hk : k ∈ S) (j : Fin N) (hj : j ∈ S.erase i) :
    (∑ l ∈ S.erase i, Y j l * M l i) * X i k + X j k =
      ∑ l ∈ S.erase i, Y j l * (if l = k then (1 : ℂ) else 0) := by
  have h1 : ∑ l ∈ S.erase i, Y j l * (∑ m ∈ S, M l m * X m k) =
      ∑ l ∈ S.erase i, Y j l * (if l = k then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl (fun l hl => by rw [hXl l (Finset.mem_of_mem_erase hl) k hk])
  rw [← h1]
  simp_rw [← Finset.add_sum_erase S _ hi, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    ← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun m hm => by rw [hYl j hj m hm])]
  simp [hj]

/-- Diagonal Schur complement: `X i i * (M i i - Σ M i l Y l m M m i) = 1`. -/
lemma diagL (M X Y : Fin N → Fin N → ℂ) (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S)
    (hXr : ∀ k ∈ S, ∀ l ∈ S, ∑ m ∈ S, X k m * M m l = if k = l then 1 else 0)
    (hYr : ∀ k ∈ S.erase i, ∀ l ∈ S.erase i,
      ∑ m ∈ S.erase i, M k m * Y m l = if k = l then 1 else 0) :
    X i i * (M i i - ∑ l ∈ S.erase i, ∑ m ∈ S.erase i, M i l * Y l m * M m i) = 1 := by
  have h0 := hXr i hi i hi
  rw [if_pos rfl, ← Finset.add_sum_erase S _ hi] at h0
  have hr : ∀ m ∈ S.erase i, X i m = -(X i i * ∑ l ∈ S.erase i, M i l * Y l m) := by
    intro m hm
    have := rowL M X Y S i hi hXr hYr i hi m hm
    have hz : ∑ l ∈ S.erase i, (if i = l then (1 : ℂ) else 0) * Y l m = 0 :=
      Finset.sum_eq_zero (fun l hl => by
        rw [if_neg (Finset.ne_of_mem_erase hl).symm, zero_mul])
    rw [hz] at this
    linear_combination this
  rw [Finset.sum_congr rfl (fun m hm => by rw [hr m hm])] at h0
  rw [← h0, mul_sub, sub_eq_add_neg, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, neg_inj]
  exact Finset.sum_congr rfl (fun l _ => by ring)


lemma minor_inv (H : Matrix (Fin N) (Fin N) ℝ) (hsymm : ∀ i j : Fin N, H i j = H j i)
    (z : ℂ) (hz : 0 < z.im) (T : Finset (Fin N)) :
    (∀ k ∈ Finset.univ.filter (fun k => k ∉ T), ∀ l ∈ Finset.univ.filter (fun k => k ∉ T),
      ∑ m ∈ Finset.univ.filter (fun k => k ∉ T),
        ((H k m : ℂ) - if k = m then z else 0) * minorG H T z m l =
          if k = l then 1 else 0) ∧
    (∀ k ∈ Finset.univ.filter (fun k => k ∉ T), ∀ l ∈ Finset.univ.filter (fun k => k ∉ T),
      ∑ m ∈ Finset.univ.filter (fun k => k ∉ T),
        minorG H T z k m * ((H m l : ℂ) - if m = l then z else 0) =
          if k = l then 1 else 0) := by
  set B := (minor H T).map (fun x : ℝ => (x : ℂ)) - z • (1 : Matrix _ _ ℂ) with hBdef
  have hB : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr (det_ne_zero (minor H T) (fun i j => hsymm _ _) z hz)
  have h1 := Matrix.mul_nonsing_inv B hB
  have h2 := Matrix.nonsing_inv_mul B hB
  have hG : ∀ (m l : {i : Fin N // i ∉ T}), minorG H T z m l = B⁻¹ m l := by
    intro m l
    simp [minorG, m.2, l.2, minorResolvent, hBdef]
  have hM : ∀ (k m : {i : Fin N // i ∉ T}),
      ((H k m : ℂ) - if (k : Fin N) = m then z else 0) = B k m := by
    intro k m
    simp [hBdef, minor, Matrix.sub_apply, Matrix.one_apply, Subtype.ext_iff]
  refine ⟨fun k hk l hl => ?_, fun k hk l hl => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
    have := congrFun (congrFun h1 ⟨k, hk⟩) ⟨l, hl⟩
    rw [Matrix.mul_apply] at this
    rw [Finset.sum_subtype _ (p := fun m => m ∉ T) (by simp)]
    convert this using 1
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      have e1 := hG m ⟨l, hl⟩
      have e2 := hM ⟨k, hk⟩ m
      simp only at e1 e2
      rw [← e1, ← e2]
    · simp [Matrix.one_apply, Subtype.ext_iff]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
    have := congrFun (congrFun h2 ⟨k, hk⟩) ⟨l, hl⟩
    rw [Matrix.mul_apply] at this
    rw [Finset.sum_subtype _ (p := fun m => m ∉ T) (by simp)]
    convert this using 1
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      have e1 := hG ⟨k, hk⟩ m
      have e2 := hM m ⟨l, hl⟩
      simp only at e1 e2
      rw [← e1, ← e2]
    · simp [Matrix.one_apply, Subtype.ext_iff]

lemma res_inv (H : Matrix (Fin N) (Fin N) ℝ) (hsymm : ∀ i j : Fin N, H i j = H j i)
    (z : ℂ) (hz : 0 < z.im) :
    (∀ k ∈ (Finset.univ : Finset (Fin N)), ∀ l ∈ (Finset.univ : Finset (Fin N)),
      ∑ m ∈ Finset.univ, ((H k m : ℂ) - if k = m then z else 0) * resolvent H z m l =
          if k = l then 1 else 0) ∧
    (∀ k ∈ (Finset.univ : Finset (Fin N)), ∀ l ∈ (Finset.univ : Finset (Fin N)),
      ∑ m ∈ Finset.univ, resolvent H z k m * ((H m l : ℂ) - if m = l then z else 0) =
          if k = l then 1 else 0) := by
  set B := H.map (fun x : ℝ => (x : ℂ)) - z • (1 : Matrix _ _ ℂ) with hBdef
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (det_ne_zero H hsymm z hz)
  have h1 := Matrix.mul_nonsing_inv B hB
  have h2 := Matrix.nonsing_inv_mul B hB
  have hM : ∀ (k m : Fin N), ((H k m : ℂ) - if k = m then z else 0) = B k m := by
    intro k m
    simp [hBdef, Matrix.sub_apply, Matrix.one_apply]
  refine ⟨fun k _ l _ => ?_, fun k _ l _ => ?_⟩
  · have := congrFun (congrFun h1 k) l
    rw [Matrix.mul_apply] at this
    simp_rw [hM, show resolvent H z = B⁻¹ from rfl]
    rw [this, Matrix.one_apply]
  · have := congrFun (congrFun h2 k) l
    rw [Matrix.mul_apply] at this
    simp_rw [hM, show resolvent H z = B⁻¹ from rfl]
    rw [this, Matrix.one_apply]

end ERLSC34Aux

open ERLSC34Aux in
theorem solution {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hsymm : ∀ i j : Fin N, H i j = H j i) (z : ℂ) (hz : 0 < z.im) :
    (∀ i j k : Fin N, i ≠ k → j ≠ k →
      resolvent H z i j =
        minorG H {k} z i j + resolvent H z i k * resolvent H z k j / resolvent H z k k) ∧
    (∀ i j : Fin N, i ≠ j →
      resolvent H z i j =
        -(resolvent H z i i) * minorG H {i} z j j * ((H i j : ℂ) - Zpair H z i j)) ∧
    (∀ i : Fin N,
      resolvent H z i i = ((H i i : ℂ) - z - Zpair H z i i)⁻¹) := by
  set M : Fin N → Fin N → ℂ := fun k m => (H k m : ℂ) - if k = m then z else 0 with hMdef
  obtain ⟨hXl, hXr⟩ := res_inv H hsymm z hz
  have hS1 : ∀ k : Fin N,
      Finset.univ.filter (fun m => m ∉ ({k} : Finset (Fin N))) = Finset.univ.erase k := by
    intro k; ext; simp
  have hY : ∀ k : Fin N,
      (∀ a ∈ Finset.univ.erase k, ∀ b ∈ Finset.univ.erase k,
        ∑ m ∈ Finset.univ.erase k, M a m * minorG H {k} z m b = if a = b then 1 else 0) ∧
      (∀ a ∈ Finset.univ.erase k, ∀ b ∈ Finset.univ.erase k,
        ∑ m ∈ Finset.univ.erase k, minorG H {k} z a m * M m b = if a = b then 1 else 0) := by
    intro k
    have := minor_inv H hsymm z hz {k}
    rw [hS1] at this
    exact this
  have hMoff : ∀ a b : Fin N, a ≠ b → M a b = (H a b : ℂ) := by
    intro a b hab; simp [hMdef, hab]
  refine ⟨?_, ?_, ?_⟩
  · intro i j k hik hjk
    obtain ⟨hYr, _⟩ := hY k
    have hj : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩
    have hi : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩
    have A := rowL M (resolvent H z) (minorG H {k} z) Finset.univ k (Finset.mem_univ _)
      hXr hYr i (Finset.mem_univ _) j hj
    have B := rowL M (resolvent H z) (minorG H {k} z) Finset.univ k (Finset.mem_univ _)
      hXr hYr k (Finset.mem_univ _) j hj
    have D := diagL M (resolvent H z) (minorG H {k} z) Finset.univ k (Finset.mem_univ _)
      hXr hYr
    have hkk : resolvent H z k k ≠ 0 := left_ne_zero_of_mul_eq_one D
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hi, if_true] at A
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_erase, ne_eq,
      not_true_eq_false, false_and, if_false] at B
    field_simp
    linear_combination (resolvent H z k k) * A - (resolvent H z i k) * B
  · intro i j hij
    obtain ⟨hYr, hYl⟩ := hY i
    have hS2 : Finset.univ.filter (fun m => m ∉ ({i, j} : Finset (Fin N))) =
        (Finset.univ.erase i).erase j := by
      ext; simp; tauto
    obtain ⟨_, hWl⟩ := minor_inv H hsymm z hz {i, j}
    rw [hS2] at hWl
    have hj : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
    have A := rowL M (resolvent H z) (minorG H {i} z) Finset.univ i (Finset.mem_univ _)
      hXr hYr i (Finset.mem_univ _) j hj
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_erase, ne_eq,
      not_true_eq_false, false_and, if_false] at A
    have C : ∀ l ∈ (Finset.univ.erase i).erase j, minorG H {i} z l j =
        -((∑ m ∈ (Finset.univ.erase i).erase j, minorG H {i, j} z l m * M m j) *
          minorG H {i} z j j) := by
      intro l hl
      have := colL M (minorG H {i} z) (minorG H {i, j} z) (Finset.univ.erase i) j hj
        hYr hWl j hj l hl
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, if_false] at this
      linear_combination this
    have hs : ∑ l ∈ Finset.univ.erase i, M i l * minorG H {i} z l j =
        minorG H {i} z j j * ((H i j : ℂ) - Zpair H z i j) := by
      rw [← Finset.add_sum_erase _ _ hj, hMoff i j hij, Zpair, hS2, mul_sub, Finset.mul_sum,
        sub_eq_add_neg, ← Finset.sum_neg_distrib, mul_comm (H i j : ℂ)]
      congr 1
      refine Finset.sum_congr rfl (fun l hl => ?_)
      have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      rw [C l hl, hMoff i l (Ne.symm hli)]
      simp only [Finset.sum_mul, Finset.mul_sum, mul_neg, neg_inj]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [hMoff m j (Finset.ne_of_mem_erase hm)]
      ring
    linear_combination A - resolvent H z i i * hs
  · intro i
    obtain ⟨hYr, _⟩ := hY i
    have D := diagL M (resolvent H z) (minorG H {i} z) Finset.univ i (Finset.mem_univ _)
      hXr hYr
    have hii : ({i, i} : Finset (Fin N)) = {i} := by simp
    apply eq_inv_of_mul_eq_one_left
    rw [← D, Zpair, hii, hS1]
    congr 1
    rw [show M i i = (H i i : ℂ) - z by simp [hMdef]]
    congr 1
    refine Finset.sum_congr rfl (fun l hl => Finset.sum_congr rfl (fun m hm => ?_))
    rw [hMoff i l (Ne.symm (Finset.ne_of_mem_erase hl)), hMoff m i (Finset.ne_of_mem_erase hm)]
