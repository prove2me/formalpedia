-- Prove2me | solution 1 for RightEntanglement.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:35:01.449623+00:00
-- url     : https://prove2.me/submissions/c144ace2-e9db-49df-aa1f-4e679e4f40c4

import Theorems.hex_69.hex_35.Thm_RightEntanglement_lemma_9
import Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps
import Definitions.hex_89.hex_cf.Def_RightEntanglement_MagicSquare

open scoped InnerProductSpace ComplexOrder

namespace RightEntanglement
namespace W56H

universe u

section gen
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma pos_apply_eq_zero {T : H →L[ℂ] H} (hT : T.IsPositive) {y : H} (hy : ⟪T y, y⟫_ℂ = 0) :
    T y = 0 := by
  let c : PreInnerProductSpace.Core ℂ H :=
    { inner := fun x z => ⟪T x, z⟫_ℂ
      conj_inner_symm := fun x z => by
        show (starRingEnd ℂ) ⟪T z, x⟫_ℂ = ⟪T x, z⟫_ℂ
        rw [inner_conj_symm, ← hT.inner_left_eq_inner_right]
      re_inner_nonneg := fun x => hT.re_inner_nonneg_left x
      add_left := fun x y z => by simp [inner_add_left]
      smul_left := fun x y r => by simp [inner_smul_left, mul_comm] }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ H _ _ _ c y (T y)
  change ‖⟪T y, T y⟫_ℂ‖ * ‖⟪T (T y), y⟫_ℂ‖ ≤ (⟪T y, y⟫_ℂ).re * (⟪T (T y), T y⟫_ℂ).re at h
  rw [hy, Complex.zero_re, zero_mul, hT.inner_left_eq_inner_right (T y) y] at h
  have h2 : ‖⟪T y, T y⟫_ℂ‖ = ‖T y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [h2] at h
  have : ‖T y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T y‖]
  simpa using this

lemma le_proj_mul {E P : H →L[ℂ] H} (hE : E.IsPositive) (hPE : (P - E).IsPositive)
    (hP : IsStarProjection P) : E * (1 - P) = 0 := by
  have hPP : P * P = P := hP.isIdempotentElem
  ext x
  set y := (1 - P) x with hy
  have hPy : P y = 0 := by
    rw [hy, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub,
      ← ContinuousLinearMap.mul_apply, hPP, sub_self]
  have h1 := hE.inner_nonneg_left y
  have h2 := hPE.inner_nonneg_left y
  rw [ContinuousLinearMap.sub_apply, hPy, zero_sub, inner_neg_left] at h2
  have h3 : ⟪E y, y⟫_ℂ = 0 := le_antisymm (neg_nonneg.mp h2) h1
  show E ((1 - P) x) = 0
  exact pos_apply_eq_zero hE h3

lemma povm_ortho {α : Type*} [Fintype α] [DecidableEq α] {E : α → H →L[ℂ] H}
    (hE : IsPOVMOp E) (S : Finset α) (hP : IsStarProjection (∑ a ∈ S, E a)) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) : E a * E b = 0 := by
  set P := ∑ a ∈ S, E a with hPdef
  have h1 : E a * (1 - P) = 0 := by
    refine le_proj_mul (hE.1 a) ?_ hP
    rw [hPdef, ← Finset.add_sum_erase _ _ ha, add_sub_cancel_left]
    exact ContinuousLinearMap.isPositive_sum _ fun i _ => hE.1 i
  have hQ : 1 - P = ∑ a ∈ Sᶜ, E a := by
    rw [← hE.2, ← Finset.sum_add_sum_compl S E, hPdef, add_sub_cancel_left]
  have hQproj : IsStarProjection (1 - P) := hP.one_sub
  have h2 : E b * (1 - (1 - P)) = 0 := by
    refine le_proj_mul (hE.1 b) ?_ hQproj
    rw [hQ, ← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hb), add_sub_cancel_left]
    exact ContinuousLinearMap.isPositive_sum _ fun i _ => hE.1 i
  rw [sub_sub_cancel] at h2
  have h3 : P * E b = 0 := by
    have := congrArg star h2
    rwa [star_mul, (hE.1 b).isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq, star_zero] at this
  calc E a * E b = E a * (P + (1 - P)) * E b := by rw [add_sub_cancel, mul_one]
    _ = E a * (P * E b) + E a * (1 - P) * E b := by noncomm_ring
    _ = 0 := by rw [h3, h1, mul_zero, zero_mul, add_zero]

lemma povm_idem {α : Type*} [Fintype α] [DecidableEq α] {E : α → H →L[ℂ] H}
    (hE : IsPOVMOp E) (hor : ∀ a b, a ≠ b → E a * E b = 0) (a : α) : E a * E a = E a := by
  calc E a * E a = E a * ∑ b, E b := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        rw [Finset.sum_eq_zero (fun b hb => hor a b (Finset.ne_of_mem_erase hb).symm), add_zero]
    _ = E a := by rw [hE.2, mul_one]

lemma diag_mul {α : Type*} [Fintype α] [DecidableEq α] {E : α → H →L[ℂ] H}
    (hor : ∀ a b, a ≠ b → E a * E b = 0) (hid : ∀ a, E a * E a = E a) (f g : α → ℂ) :
    (∑ a, f a • E a) * (∑ a, g a • E a) = ∑ a, (f a * g a) • E a := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [Finset.sum_eq_zero (fun b hb => by
    rw [smul_mul_assoc, mul_smul_comm, hor a b (Finset.ne_of_mem_erase hb).symm, smul_zero,
      smul_zero]), add_zero, smul_mul_assoc, mul_smul_comm, hid, smul_smul]

end gen

section ringlemma
variable {R : Type*} [Ring R]
lemma ms_anticomm' (a b c d : R)
    (hbb : b * b = 1) (hcc : c * c = 1) (hdd : d * d = 1) (haa : a * a = 1)
    (hab : a * b = b * a) (hcd : c * d = d * c)
    (h2 : a * c * (b * d) = -(a * b * (c * d))) (h3 : a * c * (b * d) = b * d * (a * c)) :
    b * c = -(c * b) ∧ a * d = -(d * a) := by
  have k1 : c * b * d = -(b * c * d) := by
    calc c * b * d = (a * a) * (c * b * d) := by rw [haa, one_mul]
      _ = a * (a * c * (b * d)) := by noncomm_ring
      _ = a * -(a * b * (c * d)) := by rw [h2]
      _ = -((a * a) * (b * c * d)) := by noncomm_ring
      _ = -(b * c * d) := by rw [haa, one_mul]
  have k1' : b * c * d = -(c * b * d) := by rw [k1, neg_neg]
  have hbc : b * c = -(c * b) := by
    calc b * c = b * c * (d * d) := by rw [hdd, mul_one]
      _ = (b * c * d) * d := by noncomm_ring
      _ = -(c * b * d) * d := by rw [k1']
      _ = -(c * b * (d * d)) := by noncomm_ring
      _ = -(c * b) := by rw [hdd, mul_one]
  have k2 : b * d * (a * c) = -(b * a * (d * c)) := by
    rw [← h3, h2, hab, hcd]
  have k3 : d * a * c = -(a * d * c) := by
    calc d * a * c = (b * b) * (d * a * c) := by rw [hbb, one_mul]
      _ = b * (b * d * (a * c)) := by noncomm_ring
      _ = b * -(b * a * (d * c)) := by rw [k2]
      _ = -((b * b) * (a * d * c)) := by noncomm_ring
      _ = -(a * d * c) := by rw [hbb, one_mul]
  have had : d * a = -(a * d) := by
    calc d * a = d * a * (c * c) := by rw [hcc, mul_one]
      _ = (d * a * c) * c := by noncomm_ring
      _ = -(a * d * c) * c := by rw [k3]
      _ = -(a * d * (c * c)) := by noncomm_ring
      _ = -(a * d) := by rw [hcc, mul_one]
  exact ⟨hbc, by rw [had, neg_neg]⟩
end ringlemma

lemma signC_sq (u : ℤˣ) : signC u * signC u = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> subst h <;> simp [signC]

lemma signC_mul (u v : ℤˣ) : signC (u * v) = signC u * signC v := by
  simp [signC]

lemma signC_star (u : ℤˣ) : star (signC u) = signC u := by
  rcases Int.units_eq_one_or u with h | h <;> subst h <;> simp [signC]

lemma row_s2 {i : Fin 3} (s : RowAns i) : s.1 2 = s.1 0 * s.1 1 := by
  have h := s.2
  have h0 := Int.units_mul_self (s.1 0)
  have h1 := Int.units_mul_self (s.1 1)
  calc s.1 2 = (s.1 0 * s.1 0) * (s.1 1 * s.1 1) * s.1 2 := by rw [h0, h1]; simp
    _ = (s.1 0 * s.1 1) * (s.1 0 * s.1 1 * s.1 2) := by ac_rfl
    _ = s.1 0 * s.1 1 := by rw [h, mul_one]

lemma col_s2 {j : Fin 3} (t : ColAns j) : t.1 2 = colParity j * (t.1 0 * t.1 1) := by
  have h := t.2
  have h0 := Int.units_mul_self (t.1 0)
  have h1 := Int.units_mul_self (t.1 1)
  calc t.1 2 = (t.1 0 * t.1 0) * (t.1 1 * t.1 1) * t.1 2 := by rw [h0, h1]; simp
    _ = (t.1 0 * t.1 1 * t.1 2) * (t.1 0 * t.1 1) := by ac_rfl
    _ = colParity j * (t.1 0 * t.1 1) := by rw [h]


/-- splitting a signed sum -/
lemma sum_sign {α : Type*} [Fintype α] [DecidableEq α] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (E : α → M) (σ : α → ℤˣ) :
    ∑ a, signC (σ a) • E a =
      ∑ a ∈ Finset.univ.filter (fun a => σ a = 1), E a -
        ∑ a ∈ Finset.univ.filter (fun a => σ a = -1), E a := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => σ a = 1)]
  have h1 : ∀ a ∈ Finset.univ.filter (fun a => σ a = 1), signC (σ a) • E a = E a := by
    intro a ha; rw [(Finset.mem_filter.mp ha).2]; simp [signC]
  have h2 : Finset.univ.filter (fun a => ¬ σ a = 1) = Finset.univ.filter (fun a => σ a = -1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (σ a) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl h1, h2]
  have h3 : ∀ a ∈ Finset.univ.filter (fun a => σ a = -1), signC (σ a) • E a = -E a := by
    intro a ha; rw [(Finset.mem_filter.mp ha).2]; simp [signC]
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Alice's observable `O_{ij} = ∑_s s_j A^i_s` -/
noncomputable def OA {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : (i : Fin 3) → RowAns i → (H →L[ℂ] H)) (i j : Fin 3) : H →L[ℂ] H :=
  ∑ s, signC (s.1 j) • A i s
/-- Bob's observable `O_{ij} = ∑_t t_i B^j_t` -/
noncomputable def OB {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : (j : Fin 3) → ColAns j → (H →L[ℂ] H)) (i j : Fin 3) : H →L[ℂ] H :=
  ∑ t, signC (t.1 i) • B j t

section ms
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : (i : Fin 3) → RowAns i → (H →L[ℂ] H)} {B : (j : Fin 3) → ColAns j → (H →L[ℂ] H)}
  (hA : ∀ i, IsPOVMOp (A i)) (hB : ∀ j, IsPOVMOp (B j))
  (h16 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i → A i s * B j t = 0)
include hA hB h16

lemma cellH (i j : Fin 3) (ε : ℤˣ) :
    ∑ s ∈ Finset.univ.filter (fun s : RowAns i => s.1 j = ε), A i s =
      ∑ t ∈ Finset.univ.filter (fun t : ColAns j => t.1 i = ε), B j t ∧
    IsStarProjection (∑ s ∈ Finset.univ.filter (fun s : RowAns i => s.1 j = ε), A i s) :=
  lemma_9 (A i) (B j) (hA i) (hB j) _ _ (fun a b h => h16 i j a b (by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; rw [ha]; exact Ne.symm hb
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; rw [hb]; exact ha))

lemma A_ortho (i : Fin 3) (s s' : RowAns i) (h : s ≠ s') : A i s * A i s' = 0 := by
  have : ∃ j, s.1 j ≠ s'.1 j := by
    by_contra hc; push_neg at hc; exact h (Subtype.ext (funext hc))
  obtain ⟨j, hj⟩ := this
  exact povm_ortho (hA i) _ (cellH hA hB h16 i j (s.1 j)).2 (by simp)
    (by simpa using Ne.symm hj)

lemma B_ortho (j : Fin 3) (t t' : ColAns j) (h : t ≠ t') : B j t * B j t' = 0 := by
  have : ∃ i, t.1 i ≠ t'.1 i := by
    by_contra hc; push_neg at hc; exact h (Subtype.ext (funext hc))
  obtain ⟨i, hi⟩ := this
  have hc := cellH hA hB h16 i j (t.1 i)
  have hP := hc.2
  rw [hc.1] at hP
  exact povm_ortho (hB j) _ hP (by simp) (by simpa using Ne.symm hi)

lemma A_idem (i : Fin 3) (s : RowAns i) : A i s * A i s = A i s :=
  povm_idem (hA i) (A_ortho hA hB h16 i) s

lemma B_idem (j : Fin 3) (t : ColAns j) : B j t * B j t = B j t :=
  povm_idem (hB j) (B_ortho hA hB h16 j) t

lemma cellO (i j : Fin 3) : OA A i j = OB B i j := by
  unfold OA OB
  rw [sum_sign, sum_sign, (cellH hA hB h16 i j 1).1, (cellH hA hB h16 i j (-1)).1]

lemma OA_mul (i j k : Fin 3) :
    OA A i j * OA A i k = ∑ s, (signC (s.1 j) * signC (s.1 k)) • A i s :=
  diag_mul (A_ortho hA hB h16 i) (A_idem hA hB h16 i) _ _

lemma OB_mul (i k j : Fin 3) :
    OB B i j * OB B k j = ∑ t, (signC (t.1 i) * signC (t.1 k)) • B j t :=
  diag_mul (B_ortho hA hB h16 j) (B_idem hA hB h16 j) _ _

lemma OA_sq (i j : Fin 3) : OA A i j * OA A i j = 1 := by
  rw [OA_mul hA hB h16]; simp_rw [signC_sq, one_smul]; exact (hA i).2

lemma OA_comm (i j k : Fin 3) : OA A i j * OA A i k = OA A i k * OA A i j := by
  rw [OA_mul hA hB h16, OA_mul hA hB h16]
  exact Finset.sum_congr rfl fun s _ => by rw [mul_comm (signC (s.1 j))]

lemma OB_comm (i k j : Fin 3) : OB B i j * OB B k j = OB B k j * OB B i j := by
  rw [OB_mul hA hB h16, OB_mul hA hB h16]
  exact Finset.sum_congr rfl fun t _ => by rw [mul_comm (signC (t.1 i))]

lemma OA_2 (i : Fin 3) : OA A i 2 = OA A i 0 * OA A i 1 := by
  rw [OA_mul hA hB h16]; unfold OA
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [row_s2, signC_mul]

lemma OB_2 (j : Fin 3) : OB B 2 j = signC (colParity j) • (OB B 0 j * OB B 1 j) := by
  rw [OB_mul hA hB h16]; unfold OB
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [col_s2, signC_mul, signC_mul, smul_smul]

lemma ms_rel : OA A 0 1 * OA A 1 0 = -(OA A 1 0 * OA A 0 1) ∧
    OA A 0 0 * OA A 1 1 = -(OA A 1 1 * OA A 0 0) := by
  have ha' := cellO hA hB h16 0 0
  have hb' := cellO hA hB h16 0 1
  have hc' := cellO hA hB h16 1 0
  have hd' := cellO hA hB h16 1 1
  have hac2 : OA A 0 0 * OA A 1 0 = OA A 2 0 := by
    rw [ha', hc', cellO hA hB h16 2 0, OB_2 hA hB h16 0]
    simp [colParity, signC]
  have hbd2 : OA A 0 1 * OA A 1 1 = OA A 2 1 := by
    rw [hb', hd', cellO hA hB h16 2 1, OB_2 hA hB h16 1]
    simp [colParity, signC]
  refine ms_anticomm' _ _ _ _ (OA_sq hA hB h16 0 1) (OA_sq hA hB h16 1 0)
    (OA_sq hA hB h16 1 1) (OA_sq hA hB h16 0 0) (OA_comm hA hB h16 0 0 1)
    (OA_comm hA hB h16 1 0 1) ?_ ?_
  · rw [hac2, hbd2, ← OA_2 hA hB h16, ← OA_2 hA hB h16 0, ← OA_2 hA hB h16 1,
      cellO hA hB h16 2 2, cellO hA hB h16 0 2, cellO hA hB h16 1 2,
      OB_2 hA hB h16 2]
    simp [colParity, signC]
  · rw [hac2, hbd2, OA_comm hA hB h16 2 0 1]

end ms


open scoped Matrix Kronecker

lemma Q2_add_eq_zero : ∀ z z' : Q2, z + z' = 0 ↔ z = z' := by decide

lemma coefZ1 : ∀ z z' : Q2, (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) z z' =
    if z + z' = 0 then (if z'.1 = 0 then (1:ℂ) else -1) else 0 := by
  intro z z'; obtain ⟨z1, z2⟩ := z; obtain ⟨w1, w2⟩ := z'
  fin_cases z1 <;> fin_cases z2 <;> fin_cases w1 <;> fin_cases w2 <;> simp [pauliZ] <;> rfl

lemma coefZ2 : ∀ z z' : Q2, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) z z' =
    if z + z' = 0 then (if z'.2 = 0 then (1:ℂ) else -1) else 0 := by
  intro z z'; obtain ⟨z1, z2⟩ := z; obtain ⟨w1, w2⟩ := z'
  fin_cases z1 <;> fin_cases z2 <;> fin_cases w1 <;> fin_cases w2 <;> simp [pauliZ] <;> rfl

lemma coefX1 : ∀ z z' : Q2, (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) z z' =
    if z + ((1, 0) + z') = 0 then (1:ℂ) else 0 := by
  intro z z'; obtain ⟨z1, z2⟩ := z; obtain ⟨w1, w2⟩ := z'
  fin_cases z1 <;> fin_cases z2 <;> fin_cases w1 <;> fin_cases w2 <;> simp [pauliX] <;> rfl

lemma coefX2 : ∀ z z' : Q2, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) z z' =
    if z + ((0, 1) + z') = 0 then (1:ℂ) else 0 := by
  intro z z'; obtain ⟨z1, z2⟩ := z; obtain ⟨w1, w2⟩ := z'
  fin_cases z1 <;> fin_cases z2 <;> fin_cases w1 <;> fin_cases w2 <;> simp [pauliX] <;> rfl


section pauliH
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `x^z` for `z ∈ {0,1}` -/
def pw (x : H →L[ℂ] H) (z : Fin 2) : H →L[ℂ] H := if z = 0 then 1 else x

/-- `d^{z_1} c^{z_2}` -/
def Yz (c d : H →L[ℂ] H) (z : Q2) : H →L[ℂ] H := pw d z.1 * pw c z.2

omit [CompleteSpace H] in
lemma pw_mul {x : H →L[ℂ] H} (hx : x * x = 1) (z z' : Fin 2) :
    pw x z * pw x z' = pw x (z + z') := by
  fin_cases z <;> fin_cases z' <;> simp [pw, hx] <;> rfl

omit [CompleteSpace H] in
lemma pw_comm {x y : H →L[ℂ] H} (h : x * y = y * x) (z z' : Fin 2) :
    pw x z * pw y z' = pw y z' * pw x z := by
  fin_cases z <;> fin_cases z' <;> simp [pw, h]

omit [CompleteSpace H] in
lemma pw_anti {x y : H →L[ℂ] H} (h : x * y = -(y * x)) (z : Fin 2) :
    x * pw y z = (if z = 0 then (1:ℂ) else -1) • (pw y z * x) := by
  fin_cases z <;> simp [pw, h]

omit [CompleteSpace H] in
lemma pw_commx {x y : H →L[ℂ] H} (h : x * y = y * x) (z : Fin 2) :
    x * pw y z = pw y z * x := by
  fin_cases z <;> simp [pw, h]

omit [CompleteSpace H] in
lemma pw_shift {x : H →L[ℂ] H} (hx : x * x = 1) (z : Fin 2) : x * pw x z = pw x (1 + z) := by
  fin_cases z <;> simp [pw, hx] <;> rfl

lemma pw_star {x : H →L[ℂ] H} (hx : star x = x) (z : Fin 2) : star (pw x z) = pw x z := by
  fin_cases z <;> simp [pw, hx]

variable {c d : H →L[ℂ] H}

lemma Yz_star (hc : star c = c) (hd : star d = d) (hcd : c * d = d * c) (z : Q2) :
    star (Yz c d z) = Yz c d z := by
  unfold Yz
  rw [star_mul, pw_star hc, pw_star hd, pw_comm hcd]

omit [CompleteSpace H] in
lemma Yz_mul (hcc : c * c = 1) (hdd : d * d = 1) (hcd : c * d = d * c) (z z' : Q2) :
    Yz c d z * Yz c d z' = Yz c d (z + z') := by
  unfold Yz
  calc pw d z.1 * pw c z.2 * (pw d z'.1 * pw c z'.2)
      = pw d z.1 * (pw c z.2 * pw d z'.1) * pw c z'.2 := by noncomm_ring
    _ = pw d z.1 * (pw d z'.1 * pw c z.2) * pw c z'.2 := by rw [pw_comm hcd]
    _ = (pw d z.1 * pw d z'.1) * (pw c z.2 * pw c z'.2) := by noncomm_ring
    _ = pw d (z + z').1 * pw c (z + z').2 := by rw [pw_mul hdd, pw_mul hcc]; rfl

omit [CompleteSpace H] in
lemma vanishE {E x M : H →L[ℂ] H} (hxE : x * E = E) (hEx : E * x = E)
    (h : x * M = -(M * x)) : E * M * E = 0 := by
  have h1 : E * M * E = -(E * M * E) := by
    calc E * M * E = E * M * (x * E) := by rw [hxE]
      _ = E * (M * x) * E := by noncomm_ring
      _ = E * (-(x * M)) * E := by rw [h, neg_neg]
      _ = -((E * x) * M * E) := by noncomm_ring
      _ = -(E * M * E) := by rw [hEx]
  have h2 : (2:ℂ) • (E * M * E) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h1]; simp
  have := congrArg (fun Y => (1/2:ℂ) • Y) h2
  simpa [smul_smul] using this

end pauliH


section IA
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Q2 => K))

lemma IA_mul {T1 T2 : H →L[ℂ] H} {M1 M2 : Matrix Q2 Q2 ℂ} (h1 : IntertwinesAmpl U T1 M1)
    (h2 : IntertwinesAmpl U T2 M2) : IntertwinesAmpl U (T1 * T2) (M1 * M2) := by
  intro v k
  have e : (T1 * T2) (U.symm v) = T1 (U.symm (U (T2 (U.symm v)))) := by
    rw [LinearIsometryEquiv.symm_apply_apply]; rfl
  rw [e, h1]
  refine (Finset.sum_congr rfl fun j _ => by rw [h2 v j]).trans ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]

lemma IA_one : IntertwinesAmpl U 1 (1 : Matrix Q2 Q2 ℂ) := by
  intro v k
  simp only [ContinuousLinearMap.one_apply, LinearIsometryEquiv.apply_symm_apply,
    Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma IA_add {T1 T2 : H →L[ℂ] H} {M1 M2 : Matrix Q2 Q2 ℂ} (h1 : IntertwinesAmpl U T1 M1)
    (h2 : IntertwinesAmpl U T2 M2) : IntertwinesAmpl U (T1 + T2) (M1 + M2) := by
  intro v k
  rw [ContinuousLinearMap.add_apply, map_add, PiLp.add_apply, h1, h2, ← Finset.sum_add_distrib]
  simp [add_smul]

lemma IA_smul {T : H →L[ℂ] H} {M : Matrix Q2 Q2 ℂ} (h : IntertwinesAmpl U T M) (r : ℂ) :
    IntertwinesAmpl U (r • T) (r • M) := by
  intro v k
  rw [ContinuousLinearMap.smul_apply, map_smul, PiLp.smul_apply, h, Finset.smul_sum]
  simp [smul_smul]

lemma IA_half {T : H →L[ℂ] H} {M : Matrix Q2 Q2 ℂ} (h : IntertwinesAmpl U T M) (σ : ℂ) :
    IntertwinesAmpl U ((1/2:ℂ) • (1 + σ • T)) ((1/2:ℂ) • (1 + σ • M)) :=
  IA_smul U (IA_add U (IA_one U) (IA_smul U h σ)) _

end IA


section pauliH2
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pauli_repH (a b c d : H →L[ℂ] H) (ha : star a = a) (hb : star b = b) (hc : star c = c)
    (hd : star d = d) (haa : a * a = 1) (hbb : b * b = 1) (hcc : c * c = 1) (hdd : d * d = 1)
    (hab : a * b = b * a) (hac : a * c = c * a) (hbd : b * d = d * b) (hcd : c * d = d * c)
    (hbc : b * c = -(c * b)) (had : a * d = -(d * a)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Q2 => K)),
      IntertwinesAmpl U a (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      IntertwinesAmpl U b ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) ∧
      IntertwinesAmpl U c ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) ∧
      IntertwinesAmpl U d (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  classical
  set pa : H →L[ℂ] H := (1/2:ℂ) • (1 + a) with hpa
  set pb : H →L[ℂ] H := (1/2:ℂ) • (1 + b) with hpb
  set pa' : H →L[ℂ] H := (1/2:ℂ) • (1 - a) with hpa'
  set pb' : H →L[ℂ] H := (1/2:ℂ) • (1 - b) with hpb'
  have hpaa : pa * pa = pa := by
    simp only [hpa, smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, one_mul,
      mul_one, haa]
    module
  have hpbb : pb * pb = pb := by
    simp only [hpb, smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, one_mul,
      mul_one, hbb]
    module
  have hpab : pa * pb = pb * pa := by
    simp only [hpa, hpb, smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, one_mul,
      mul_one, hab]
    module
  have hpas : star pa = pa := by simp [hpa, star_smul, ha]
  have hpbs : star pb = pb := by simp [hpb, star_smul, hb]
  have hEE : pa * pb * (pa * pb) = pa * pb := by
    calc pa * pb * (pa * pb) = pa * (pb * pa) * pb := by noncomm_ring
      _ = pa * (pa * pb) * pb := by rw [hpab]
      _ = (pa * pa) * (pb * pb) := by noncomm_ring
      _ = pa * pb := by rw [hpaa, hpbb]
  have hEs : star (pa * pb) = pa * pb := by rw [star_mul, hpas, hpbs, hpab]
  have hapa : a * pa = pa := by
    simp only [hpa, mul_smul_comm, mul_add, mul_one, haa]; rw [add_comm]
  have hpaa' : pa * a = pa := by
    simp only [hpa, smul_mul_assoc, add_mul, one_mul, haa]; rw [add_comm]
  have hbpb : b * pb = pb := by
    simp only [hpb, mul_smul_comm, mul_add, mul_one, hbb]; rw [add_comm]
  have hpbb' : pb * b = pb := by
    simp only [hpb, smul_mul_assoc, add_mul, one_mul, hbb]; rw [add_comm]
  have hbpa : b * pa = pa * b := by
    simp only [hpa, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hab]
  have haE : a * (pa * pb) = pa * pb := by rw [← mul_assoc, hapa]
  have hpba : pb * a = a * pb := by
    simp only [hpb, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hab]
  have hEa : pa * pb * a = pa * pb := by rw [mul_assoc, hpba, ← mul_assoc, hpaa']
  have hbE : b * (pa * pb) = pa * pb := by rw [← mul_assoc, hbpa, mul_assoc, hbpb]
  have hEb : pa * pb * b = pa * pb := by rw [mul_assoc, hpbb']
  -- `E₀ Y_w E₀ = δ_{w,0} E₀`
  have hEYE : ∀ w : Q2, pa * pb * Yz c d w * (pa * pb) = if w = 0 then pa * pb else 0 := by
    intro w
    obtain ⟨w1, w2⟩ := w
    fin_cases w1 <;> fin_cases w2
    · simp [Yz, pw, hEE]
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.zero_eta, if_true, Fin.mk_one, one_ne_zero, if_false, one_mul]
      rw [if_neg (by decide)]
      exact vanishE hbE hEb hbc
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.zero_eta, if_true, Fin.mk_one, one_ne_zero, if_false, mul_one]
      rw [if_neg (by decide)]
      exact vanishE haE hEa had
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.mk_one, one_ne_zero, if_false]
      rw [if_neg (by decide)]
      refine vanishE haE hEa ?_
      rw [← mul_assoc, had, neg_mul, mul_assoc, hac, ← mul_assoc]
  -- `∑_z Y_z E₀ Y_z = 1`
  have hsum1 : ∑ z : Q2, Yz c d z * (pa * pb) * Yz c d z = 1 := by
    have hcbc : c * b * c = -b := by
      rw [show c * b = -(b * c) by rw [hbc, neg_neg], neg_mul, mul_assoc, hcc, mul_one]
    have hdad : d * a * d = -a := by
      rw [show d * a = -(a * d) by rw [had, neg_neg], neg_mul, mul_assoc, hdd, mul_one]
    have hcpa : c * pa = pa * c := by
      simp only [hpa, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hac]
    have hcpbc : c * pb * c = pb' := by
      simp only [hpb, hpb', mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul,
        hcc, hcbc, sub_eq_add_neg]
    have hdpad : d * pa * d = pa' := by
      simp only [hpa, hpa', mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul,
        hdd, hdad, sub_eq_add_neg]
    have hdpb : d * pb * d = pb := by
      simp only [hpb, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hdd,
        ← hbd, mul_assoc]
    have hdpb' : d * pb' * d = pb' := by
      simp only [hpb', mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hdd,
        ← hbd, mul_assoc]
    have hsand : ∀ X Y : H →L[ℂ] H, d * (X * Y) * d = (d * X * d) * (d * Y * d) := by
      intro X Y
      calc d * (X * Y) * d = d * X * (d * d) * Y * d := by rw [hdd]; noncomm_ring
        _ = (d * X * d) * (d * Y * d) := by noncomm_ring
    have t2 : c * (pa * pb) * c = pa * pb' := by
      calc c * (pa * pb) * c = (c * pa) * pb * c := by noncomm_ring
        _ = pa * (c * pb * c) := by rw [hcpa]; noncomm_ring
        _ = pa * pb' := by rw [hcpbc]
    have t3 : d * (pa * pb) * d = pa' * pb := by rw [hsand, hdpad, hdpb]
    have t4 : d * c * (pa * pb) * (d * c) = pa' * pb' := by
      have : d * (c * (pa * pb) * c) * d = d * c * (pa * pb) * (d * c) := by
        calc d * (c * (pa * pb) * c) * d = d * c * (pa * pb) * (c * d) := by noncomm_ring
          _ = d * c * (pa * pb) * (d * c) := by rw [hcd]
      rw [← this, t2, hsand, hdpad, hdpb']
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Yz, pw, Fin.isValue, if_true, one_ne_zero, if_false, one_mul, mul_one]
    rw [t2, t3, t4]
    simp only [hpa, hpb, hpa', hpb', smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul,
      mul_sub, one_mul, mul_one, smul_smul]
    module
  -- the multiplicity space
  set E0 : H →L[ℂ] H := pa * pb with hE0
  have hE0sa : IsSelfAdjoint E0 := hEs
  let Ks : Submodule ℂ H := LinearMap.ker (((1 : H →L[ℂ] H) - E0 : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hmem : ∀ v, v ∈ Ks ↔ E0 v = v := fun v => by
    rw [LinearMap.mem_ker]
    show v - E0 v = 0 ↔ E0 v = v
    rw [sub_eq_zero, eq_comm]
  have hEmem : ∀ v, E0 v ∈ Ks := fun v => by
    rw [hmem, ← ContinuousLinearMap.mul_apply, hEE]
  haveI hKc : CompleteSpace Ks :=
    (ContinuousLinearMap.isClosed_ker ((1 : H →L[ℂ] H) - E0)).completeSpace_coe
  have hYs := Yz_star hc hd hcd
  have hYM := Yz_mul hcc hdd hcd
  have hsymE : ∀ x y : H, ⟪E0 x, y⟫_ℂ = ⟪x, E0 y⟫_ℂ := fun x y => hE0sa.isSymmetric x y
  have hsymY : ∀ (z : Q2) (x y : H), ⟪Yz c d z x, y⟫_ℂ = ⟪x, Yz c d z y⟫_ℂ := fun z x y =>
    IsSelfAdjoint.isSymmetric (A := Yz c d z) (hYs z) x y
  -- the isometry
  let f : H →ₗ[ℂ] PiLp 2 (fun _ : Q2 => Ks) :=
    { toFun := fun v => WithLp.toLp 2 (fun z => (⟨E0 (Yz c d z v), hEmem _⟩ : Ks))
      map_add' := fun v w => by
        refine PiLp.ext fun z => Subtype.ext ?_
        simp [map_add]
      map_smul' := fun r v => by
        refine PiLp.ext fun z => Subtype.ext ?_
        simp [map_smul] }
  have hf : ∀ v z, ((f v z : Ks) : H) = E0 (Yz c d z v) := fun v z => rfl
  have hnorm : ∀ v, ‖f v‖ = ‖v‖ := by
    intro v
    have h1 : ‖f v‖ ^ 2 = ∑ z, ‖E0 (Yz c d z v)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    have h2 : ∑ z, ‖E0 (Yz c d z v)‖ ^ 2 = ‖v‖ ^ 2 := by
      calc ∑ z, ‖E0 (Yz c d z v)‖ ^ 2
          = ∑ z, (⟪v, (Yz c d z * E0 * Yz c d z) v⟫_ℂ).re := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [@norm_sq_eq_re_inner ℂ, hsymE, ← ContinuousLinearMap.mul_apply E0 E0, hE0, hEE,
              ← hE0, hsymY]
            rfl
        _ = (⟪v, (∑ z, Yz c d z * E0 * Yz c d z) v⟫_ℂ).re := by
            rw [ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
        _ = ‖v‖ ^ 2 := by
            rw [hsum1, ContinuousLinearMap.one_apply, @norm_sq_eq_re_inner ℂ]; rfl
    have h3 : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := h1.trans h2
    have := norm_nonneg (f v)
    have := norm_nonneg v
    nlinarith [sq_nonneg (‖f v‖ - ‖v‖), sq_nonneg (‖f v‖ + ‖v‖)]
  let fi : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Q2 => Ks) := { f with norm_map' := hnorm }
  let inv : PiLp 2 (fun _ : Q2 => Ks) → H := fun w => ∑ z, Yz c d z ((w z : Ks) : H)
  have hEw : ∀ (w : PiLp 2 (fun _ : Q2 => Ks)) z, E0 ((w z : Ks) : H) = w z := fun w z =>
    (hmem _).mp (w z).2
  have hkill : ∀ (z z' : Q2) (x : H), E0 x = x →
      E0 (Yz c d z (Yz c d z' x)) = if z = z' then x else 0 := by
    intro z z' x hx
    have : E0 (Yz c d z (Yz c d z' x)) = (E0 * Yz c d (z + z') * E0) x := by
      rw [← hYM]
      show E0 (Yz c d z (Yz c d z' x)) = E0 (Yz c d z (Yz c d z' (E0 x)))
      rw [hx]
    rw [this, hEYE]
    by_cases h : z = z'
    · subst h; rw [if_pos ((Q2_add_eq_zero z z).mpr rfl), if_pos rfl, hx]
    · rw [if_neg (fun h' => h ((Q2_add_eq_zero z z').mp h')), if_neg h]; rfl
  have hright : ∀ w, fi (inv w) = w := by
    intro w
    refine PiLp.ext fun z => Subtype.ext ?_
    show E0 (Yz c d z (∑ z', Yz c d z' ((w z' : Ks) : H))) = ((w z : Ks) : H)
    rw [map_sum, map_sum]
    simp_rw [hkill z _ _ (hEw w _)]
    simp
  let U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Q2 => Ks) :=
    LinearIsometryEquiv.ofSurjective fi (fun w => ⟨inv w, hright w⟩)
  have hUsymm : ∀ w, U.symm w = inv w := fun w => by
    rw [LinearIsometryEquiv.symm_apply_eq]; exact (hright w).symm
  have hUapp : ∀ v, U v = fi v := fun v => rfl
  -- intertwining from the action on the basis `Y_z E₀`
  have IAb : ∀ (T : H →L[ℂ] H) (M : Matrix Q2 Q2 ℂ),
      (∀ z, T * Yz c d z * E0 = ∑ z', M z' z • (Yz c d z' * E0)) → IntertwinesAmpl U T M := by
    intro T M hT v k
    rw [hUsymm, hUapp]
    refine Subtype.ext ?_
    show E0 (Yz c d k (T (∑ z, Yz c d z ((v z : Ks) : H)))) = ((∑ j, M k j • v j : Ks) : H)
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hop : E0 * Yz c d k * T * Yz c d z * E0 = M k z • E0 := by
      calc E0 * Yz c d k * T * Yz c d z * E0 = E0 * Yz c d k * (T * Yz c d z * E0) := by
            noncomm_ring
        _ = ∑ z', M z' z • (E0 * Yz c d k * (Yz c d z' * E0)) := by
            rw [hT, Finset.mul_sum]; simp_rw [mul_smul_comm]
        _ = ∑ z', M z' z • (if k = z' then E0 else 0) := by
            refine Finset.sum_congr rfl fun z' _ => ?_
            congr 1
            rw [show E0 * Yz c d k * (Yz c d z' * E0) = E0 * (Yz c d k * Yz c d z') * E0 by
              noncomm_ring, hYM, hEYE]
            by_cases h : k = z'
            · subst h; rw [if_pos ((Q2_add_eq_zero k k).mpr rfl), if_pos rfl]
            · rw [if_neg (fun h' => h ((Q2_add_eq_zero k z').mp h')), if_neg h]
        _ = M k z • E0 := by simp
    have := congrArg (fun F => F ((v z : Ks) : H)) hop
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, hEw] at this
    exact this
  -- the four symmetries on the basis
  have hσa : ∀ z : Q2, a * Yz c d z = (if z.1 = 0 then (1:ℂ) else -1) • (Yz c d z * a) := by
    intro z; unfold Yz
    rw [← mul_assoc, pw_anti had, smul_mul_assoc, mul_assoc, pw_commx hac, ← mul_assoc]
  have hσb : ∀ z : Q2, b * Yz c d z = (if z.2 = 0 then (1:ℂ) else -1) • (Yz c d z * b) := by
    intro z; unfold Yz
    rw [← mul_assoc, pw_commx hbd, mul_assoc, pw_anti hbc, mul_smul_comm, ← mul_assoc]
  have hσd : ∀ z : Q2, d * Yz c d z = Yz c d ((1, 0) + z) := by
    intro z; unfold Yz
    rw [← mul_assoc, pw_shift hdd, Prod.fst_add, Prod.snd_add, zero_add]
  have hσc : ∀ z : Q2, c * Yz c d z = Yz c d ((0, 1) + z) := by
    intro z; unfold Yz
    rw [← mul_assoc, pw_commx hcd, mul_assoc, pw_shift hcc, Prod.fst_add, Prod.snd_add,
      zero_add]
  have hsingle : ∀ (w : Q2) (g : Q2 → ℂ) (X : Q2 → H →L[ℂ] H),
      ∑ z', (if z' + w = 0 then g z' else 0) • X z' = g w • X w := by
    intro w g X
    rw [Finset.sum_eq_single w]
    · rw [if_pos ((Q2_add_eq_zero w w).mpr rfl)]
    · intro z' _ hz'
      rw [if_neg (fun h => hz' ((Q2_add_eq_zero z' w).mp h)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ w) h
  refine ⟨Ks, inferInstance, inferInstance, hKc, U, ?_, ?_, ?_, ?_⟩
  · refine IAb a _ fun z => ?_
    simp_rw [coefZ1]
    rw [hsingle z (fun _ => if z.1 = 0 then (1:ℂ) else -1) (fun z' => Yz c d z' * E0)]
    rw [hσa, smul_mul_assoc, mul_assoc, haE]
  · refine IAb b _ fun z => ?_
    simp_rw [coefZ2]
    rw [hsingle z (fun _ => if z.2 = 0 then (1:ℂ) else -1) (fun z' => Yz c d z' * E0)]
    rw [hσb, smul_mul_assoc, mul_assoc, hbE]
  · refine IAb c _ fun z => ?_
    simp_rw [coefX2]
    rw [hsingle ((0, 1) + z) (fun _ => (1:ℂ)) (fun z' => Yz c d z' * E0), one_smul, hσc]
  · refine IAb d _ fun z => ?_
    simp_rw [coefX1]
    rw [hsingle ((1, 0) + z) (fun _ => (1:ℂ)) (fun z' => Yz c d z' * E0), one_smul, hσd]

end pauliH2

section pauliid
lemma m00 : msObs 0 0 = pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
lemma m01 : msObs 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ := rfl
lemma m10 : msObs 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX := rfl
lemma m11 : msObs 1 1 = pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
lemma m02 : msObs 0 2 = (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl
lemma m12 : msObs 1 2 = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) *
    (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl
lemma m20 : msObs 2 0 = (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl
lemma m21 : msObs 2 1 = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) *
    (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl
lemma m22 : msObs 2 2 = (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) *
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  show pauliY ⊗ₖ pauliY = _
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
end pauliid

section final2
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma half_coef (u v : ℤˣ) : (1/2:ℂ) * (1 + signC u * signC v) = if u = v then 1 else 0 := by
  rcases Int.units_eq_one_or u with h | h <;> rcases Int.units_eq_one_or v with h' | h' <;>
    subst h <;> subst h' <;> norm_num [signC]

omit [CompleteSpace H] in
lemma factor_eq {α : Type*} [Fintype α] {E : α → H →L[ℂ] H} (hE : ∑ a, E a = 1)
    (σ : α → ℤˣ) (u : ℤˣ) :
    (1/2:ℂ) • (1 + signC u • ∑ a', signC (σ a') • E a') =
      ∑ a', (if u = σ a' then (1:ℂ) else 0) • E a' := by
  conv_lhs => rw [← hE]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [smul_smul, ← half_coef]
  module

lemma prod3 {α : Type*} [Fintype α] [DecidableEq α] {E : α → H →L[ℂ] H}
    (hE : ∑ a, E a = 1) (hor : ∀ a b, a ≠ b → E a * E b = 0) (hid : ∀ a, E a * E a = E a)
    (σ : α → Fin 3 → ℤˣ) (hσ : Function.Injective σ) (a : α) :
    E a = ((1/2:ℂ) • (1 + signC (σ a 0) • ∑ a', signC (σ a' 0) • E a')) *
      ((1/2:ℂ) • (1 + signC (σ a 1) • ∑ a', signC (σ a' 1) • E a')) *
      ((1/2:ℂ) • (1 + signC (σ a 2) • ∑ a', signC (σ a' 2) • E a')) := by
  rw [factor_eq hE (fun a' => σ a' 0), factor_eq hE (fun a' => σ a' 1),
    factor_eq hE (fun a' => σ a' 2), diag_mul hor hid, diag_mul hor hid]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [Finset.sum_eq_zero (fun b hb => by
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have : ¬ (σ a 0 = σ b 0 ∧ σ a 1 = σ b 1 ∧ σ a 2 = σ b 2) := fun h => hab (hσ (funext fun i => by
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2))
    by_cases h0 : σ a 0 = σ b 0
    · by_cases h1 : σ a 1 = σ b 1
      · have h2 : ¬ σ a 2 = σ b 2 := fun h2 => this ⟨h0, h1, h2⟩
        simp [h2]
      · simp [h1]
    · simp [h0])]
  simp

theorem prop2 (A : (i : Fin 3) → RowAns i → (H →L[ℂ] H))
    (B : (j : Fin 3) → ColAns j → (H →L[ℂ] H)) (hA : ∀ i, IsPOVMOp (A i))
    (hB : ∀ j, IsPOVMOp (B j))
    (h16 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i → A i s * B j t = 0) :
    (∀ i s, IsIdempotentElem (A i s)) ∧ (∀ j t, IsIdempotentElem (B j t)) ∧
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Q2 => K)),
        (∀ i s, IntertwinesAmpl U (A i s) (rowProj i s.1)) ∧
        (∀ j t, IntertwinesAmpl U (B j t) (colProj j t.1)) := by
  classical
  have herm : ∀ i j, star (OA A i j) = OA A i j := by
    intro i j
    unfold OA
    rw [star_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [star_smul, signC_star, ((hA i).1 s).isSelfAdjoint.star_eq]
  obtain ⟨hbc, had⟩ := ms_rel hA hB h16
  have hac : OA A 0 0 * OA A 1 0 = OA A 1 0 * OA A 0 0 := by
    rw [cellO hA hB h16 0 0, cellO hA hB h16 1 0]; exact OB_comm hA hB h16 0 1 0
  have hbd : OA A 0 1 * OA A 1 1 = OA A 1 1 * OA A 0 1 := by
    rw [cellO hA hB h16 0 1, cellO hA hB h16 1 1]; exact OB_comm hA hB h16 0 1 1
  obtain ⟨K, i1, i2, i3, U, hUa, hUb, hUc, hUd⟩ := pauli_repH (OA A 0 0) (OA A 0 1)
    (OA A 1 0) (OA A 1 1) (herm 0 0) (herm 0 1) (herm 1 0) (herm 1 1)
    (OA_sq hA hB h16 0 0) (OA_sq hA hB h16 0 1) (OA_sq hA hB h16 1 0)
    (OA_sq hA hB h16 1 1) (OA_comm hA hB h16 0 0 1) hac hbd (OA_comm hA hB h16 1 0 1)
    hbc had
  have hO : ∀ i j, IntertwinesAmpl U (OA A i j) (msObs i j) := by
    have e02 := OA_2 hA hB h16 0
    have e12 := OA_2 hA hB h16 1
    have e20 : OA A 2 0 = OA A 0 0 * OA A 1 0 := by
      rw [cellO hA hB h16 2 0, OB_2 hA hB h16 0, cellO hA hB h16 0 0, cellO hA hB h16 1 0]
      simp [colParity, signC]
    have e21 : OA A 2 1 = OA A 0 1 * OA A 1 1 := by
      rw [cellO hA hB h16 2 1, OB_2 hA hB h16 1, cellO hA hB h16 0 1, cellO hA hB h16 1 1]
      simp [colParity, signC]
    have e22 := OA_2 hA hB h16 2
    intro i j
    fin_cases i <;> fin_cases j
    · exact hUa
    · exact hUb
    · show IntertwinesAmpl U (OA A 0 2) (msObs 0 2)
      rw [e02, m02]; exact IA_mul U hUa hUb
    · exact hUc
    · exact hUd
    · show IntertwinesAmpl U (OA A 1 2) (msObs 1 2)
      rw [e12, m12]; exact IA_mul U hUc hUd
    · show IntertwinesAmpl U (OA A 2 0) (msObs 2 0)
      rw [e20, m20]; exact IA_mul U hUa hUc
    · show IntertwinesAmpl U (OA A 2 1) (msObs 2 1)
      rw [e21, m21]; exact IA_mul U hUb hUd
    · show IntertwinesAmpl U (OA A 2 2) (msObs 2 2)
      rw [e22, e20, e21, m22]; exact IA_mul U (IA_mul U hUa hUc) (IA_mul U hUb hUd)
  refine ⟨A_idem hA hB h16, B_idem hA hB h16, K, i1, i2, i3, U, fun i s => ?_, fun j t => ?_⟩
  · rw [prod3 (hA i).2 (A_ortho hA hB h16 i) (A_idem hA hB h16 i) Subtype.val
      Subtype.val_injective s]
    exact IA_mul U (IA_mul U (IA_half U (hO i 0) _) (IA_half U (hO i 1) _)) (IA_half U (hO i 2) _)
  · rw [prod3 (hB j).2 (B_ortho hA hB h16 j) (B_idem hA hB h16 j) Subtype.val
      Subtype.val_injective t]
    have h0 : IntertwinesAmpl U (OB B 0 j) (msObs 0 j) := (cellO hA hB h16 0 j) ▸ hO 0 j
    have h1 : IntertwinesAmpl U (OB B 1 j) (msObs 1 j) := (cellO hA hB h16 1 j) ▸ hO 1 j
    have h2 : IntertwinesAmpl U (OB B 2 j) (msObs 2 j) := (cellO hA hB h16 2 j) ▸ hO 2 j
    exact IA_mul U (IA_mul U (IA_half U h0 _) (IA_half U h1 _)) (IA_half U h2 _)

end final2

end W56H
end RightEntanglement

open RightEntanglement
universe u

theorem solution {K₀ : Type u} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] (A : (i : Fin 3) → RowAns i → (K₀ →L[ℂ] K₀))
    (B : (j : Fin 3) → ColAns j → (K₀ →L[ℂ] K₀)) (hA : ∀ i, IsPOVMOp (A i))
    (hB : ∀ j, IsPOVMOp (B j))
    (h16 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i → A i s * B j t = 0) :
    (∀ i s, IsIdempotentElem (A i s)) ∧ (∀ j t, IsIdempotentElem (B j t)) ∧
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (U : K₀ ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Q2 => K)),
        (∀ i s, IntertwinesAmpl U (A i s) (rowProj i s.1)) ∧
        (∀ j t, IntertwinesAmpl U (B j t) (colProj j t.1)) :=
  W56H.prop2 A B hA hB h16
