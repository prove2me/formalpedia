-- Prove2me | solution 1 for RightEntanglement.proposition_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:19:18.000394+00:00
-- url     : https://prove2.me/submissions/00a3d7da-8605-4f53-bf16-0969da33cbad

import Theorems.hex_e8.hex_43.Thm_RightEntanglement_lemma_14
import Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games
import Definitions.hex_89.hex_cf.Def_RightEntanglement_MagicSquare

open scoped ComplexOrder Matrix Kronecker

namespace RightEntanglement
namespace W56P

section gen
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mat_eq_zero_of_mulVec {M : Matrix ι ι ℂ} (h : ∀ x, M *ᵥ x = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma le_proj_mul {E P : Matrix ι ι ℂ} (hE : E.PosSemidef) (hPE : (P - E).PosSemidef)
    (hP : IsStarProjection P) : E * (1 - P) = 0 := by
  have hPP : P * P = P := hP.isIdempotentElem
  apply mat_eq_zero_of_mulVec
  intro x
  rw [← Matrix.mulVec_mulVec]
  set y := (1 - P) *ᵥ x with hy
  have hPy : P *ᵥ y = 0 := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self,
      Matrix.zero_mulVec]
  have h1 := hE.dotProduct_mulVec_nonneg y
  have h2 := hPE.dotProduct_mulVec_nonneg y
  rw [Matrix.sub_mulVec, dotProduct_sub, hPy, dotProduct_zero, zero_sub] at h2
  have h3 : star y ⬝ᵥ (E *ᵥ y) = 0 := le_antisymm (neg_nonneg.mp h2) h1
  exact (hE.dotProduct_mulVec_zero_iff y).mp h3

lemma posSemidef_sum' {α : Type*} (s : Finset α) {E : α → Matrix ι ι ℂ}
    (hE : ∀ a, (E a).PosSemidef) : (∑ a ∈ s, E a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hE a).add ih

lemma povm_ortho {α : Type*} [Fintype α] [DecidableEq α] {E : α → Matrix ι ι ℂ}
    (hE : IsPOVM E) (S : Finset α) (hP : IsStarProjection (∑ a ∈ S, E a)) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) : E a * E b = 0 := by
  set P := ∑ a ∈ S, E a with hPdef
  have h1 : E a * (1 - P) = 0 := by
    refine le_proj_mul (hE.1 a) ?_ hP
    rw [hPdef, ← Finset.add_sum_erase _ _ ha, add_sub_cancel_left]
    exact posSemidef_sum' _ hE.1
  have hQ : 1 - P = ∑ a ∈ Sᶜ, E a := by
    rw [← hE.2, ← Finset.sum_add_sum_compl S E, hPdef, add_sub_cancel_left]
  have hQproj : IsStarProjection (1 - P) := hP.one_sub
  have h2 : E b * (1 - (1 - P)) = 0 := by
    refine le_proj_mul (hE.1 b) ?_ hQproj
    rw [hQ, ← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hb), add_sub_cancel_left]
    exact posSemidef_sum' _ hE.1
  rw [sub_sub_cancel] at h2
  have h3 : P * E b = 0 := by
    have hPH : Pᴴ = P := (Matrix.star_eq_conjTranspose P).symm.trans hP.isSelfAdjoint.star_eq
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, (hE.1 b).1.eq, hPH, Matrix.conjTranspose_zero] at this
  calc E a * E b = E a * (P + (1 - P)) * E b := by rw [add_sub_cancel, Matrix.mul_one]
    _ = E a * (P * E b) + E a * (1 - P) * E b := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h3, h1, Matrix.mul_zero, Matrix.zero_mul, add_zero]

lemma povm_idem {α : Type*} [Fintype α] [DecidableEq α] {E : α → Matrix ι ι ℂ}
    (hE : IsPOVM E) (hor : ∀ a b, a ≠ b → E a * E b = 0) (a : α) : E a * E a = E a := by
  calc E a * E a = E a * ∑ b, E b := by
        rw [Matrix.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        rw [Finset.sum_eq_zero (fun b hb => hor a b (Finset.ne_of_mem_erase hb).symm), add_zero]
    _ = E a := by rw [hE.2, Matrix.mul_one]

lemma diag_mul {α : Type*} [Fintype α] [DecidableEq α] {E : α → Matrix ι ι ℂ}
    (hor : ∀ a b, a ≠ b → E a * E b = 0) (hid : ∀ a, E a * E a = E a) (f g : α → ℂ) :
    (∑ a, f a • E a) * (∑ a, g a • E a) = ∑ a, (f a * g a) • E a := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [Finset.sum_eq_zero (fun b hb => by
    rw [Matrix.smul_mul, Matrix.mul_smul, hor a b (Finset.ne_of_mem_erase hb).symm, smul_zero,
      smul_zero]), add_zero, Matrix.smul_mul, Matrix.mul_smul, hid, smul_smul]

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
lemma sum_sign {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (E : α → Matrix ι ι ℂ) (σ : α → ℤˣ) :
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
noncomputable def OA {ι : Type*} [Fintype ι] (A : (i : Fin 3) → RowAns i → Matrix ι ι ℂ)
    (i j : Fin 3) : Matrix ι ι ℂ := ∑ s, signC (s.1 j) • A i s
/-- Bob's observable `O_{ij} = ∑_t t_i B^j_t` -/
noncomputable def OB {ι : Type*} [Fintype ι] (B : (j : Fin 3) → ColAns j → Matrix ι ι ℂ)
    (i j : Fin 3) : Matrix ι ι ℂ := ∑ t, signC (t.1 i) • B j t

section ms
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℂ} (hD : D.PosDef)
  {A : (i : Fin 3) → RowAns i → Matrix ι ι ℂ} {B : (j : Fin 3) → ColAns j → Matrix ι ι ℂ}
  (hA : ∀ i, IsPOVM (A i)) (hB : ∀ j, IsPOVM (B j))
  (h40 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i → A i s * D * B j t = 0)
include hD hA hB h40

lemma cell15 (i j : Fin 3) (ε : ℤˣ) :
    ∑ s ∈ Finset.univ.filter (fun s : RowAns i => s.1 j = ε), A i s =
      ∑ t ∈ Finset.univ.filter (fun t : ColAns j => t.1 i = ε), B j t ∧
    IsStarProjection (∑ s ∈ Finset.univ.filter (fun s : RowAns i => s.1 j = ε), A i s) ∧
    Commute (∑ s ∈ Finset.univ.filter (fun s : RowAns i => s.1 j = ε), A i s) D :=
  lemma_14 D hD (A i) (B j) (hA i) (hB j) _ _ (fun a b h => h40 i j a b (by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; rw [ha]; exact Ne.symm hb
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; rw [hb]; exact ha))

lemma A_ortho (i : Fin 3) (s s' : RowAns i) (h : s ≠ s') : A i s * A i s' = 0 := by
  have : ∃ j, s.1 j ≠ s'.1 j := by
    by_contra hc; push_neg at hc; exact h (Subtype.ext (funext hc))
  obtain ⟨j, hj⟩ := this
  exact povm_ortho (hA i) _ (cell15 hD hA hB h40 i j (s.1 j)).2.1 (by simp)
    (by simpa using Ne.symm hj)

lemma B_ortho (j : Fin 3) (t t' : ColAns j) (h : t ≠ t') : B j t * B j t' = 0 := by
  have : ∃ i, t.1 i ≠ t'.1 i := by
    by_contra hc; push_neg at hc; exact h (Subtype.ext (funext hc))
  obtain ⟨i, hi⟩ := this
  have hc := cell15 hD hA hB h40 i j (t.1 i)
  have hP := hc.2.1
  rw [hc.1] at hP
  exact povm_ortho (hB j) _ hP (by simp) (by simpa using Ne.symm hi)

lemma A_idem (i : Fin 3) (s : RowAns i) : A i s * A i s = A i s :=
  povm_idem (hA i) (A_ortho hD hA hB h40 i) s

lemma B_idem (j : Fin 3) (t : ColAns j) : B j t * B j t = B j t :=
  povm_idem (hB j) (B_ortho hD hA hB h40 j) t

lemma cellO (i j : Fin 3) : OA A i j = OB B i j := by
  unfold OA OB
  rw [sum_sign, sum_sign, (cell15 hD hA hB h40 i j 1).1, (cell15 hD hA hB h40 i j (-1)).1]

lemma OA_commD (i j : Fin 3) : Commute (OA A i j) D := by
  unfold OA; rw [sum_sign]
  exact (cell15 hD hA hB h40 i j 1).2.2.sub_left (cell15 hD hA hB h40 i j (-1)).2.2

lemma OA_mul (i j k : Fin 3) :
    OA A i j * OA A i k = ∑ s, (signC (s.1 j) * signC (s.1 k)) • A i s :=
  diag_mul (A_ortho hD hA hB h40 i) (A_idem hD hA hB h40 i) _ _

lemma OB_mul (i k j : Fin 3) :
    OB B i j * OB B k j = ∑ t, (signC (t.1 i) * signC (t.1 k)) • B j t :=
  diag_mul (B_ortho hD hA hB h40 j) (B_idem hD hA hB h40 j) _ _

lemma OA_sq (i j : Fin 3) : OA A i j * OA A i j = 1 := by
  rw [OA_mul hD hA hB h40]; simp_rw [signC_sq, one_smul]; exact (hA i).2

lemma OA_comm (i j k : Fin 3) : OA A i j * OA A i k = OA A i k * OA A i j := by
  rw [OA_mul hD hA hB h40, OA_mul hD hA hB h40]
  exact Finset.sum_congr rfl fun s _ => by rw [mul_comm (signC (s.1 j))]

lemma OB_comm (i k j : Fin 3) : OB B i j * OB B k j = OB B k j * OB B i j := by
  rw [OB_mul hD hA hB h40, OB_mul hD hA hB h40]
  exact Finset.sum_congr rfl fun t _ => by rw [mul_comm (signC (t.1 i))]

lemma OA_2 (i : Fin 3) : OA A i 2 = OA A i 0 * OA A i 1 := by
  rw [OA_mul hD hA hB h40]; unfold OA
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [row_s2, signC_mul]

lemma OB_2 (j : Fin 3) : OB B 2 j = signC (colParity j) • (OB B 0 j * OB B 1 j) := by
  rw [OB_mul hD hA hB h40]; unfold OB
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [col_s2, signC_mul, signC_mul, smul_smul]

lemma ms_rel : OA A 0 1 * OA A 1 0 = -(OA A 1 0 * OA A 0 1) ∧
    OA A 0 0 * OA A 1 1 = -(OA A 1 1 * OA A 0 0) := by
  have ha' := cellO hD hA hB h40 0 0
  have hb' := cellO hD hA hB h40 0 1
  have hc' := cellO hD hA hB h40 1 0
  have hd' := cellO hD hA hB h40 1 1
  have hac2 : OA A 0 0 * OA A 1 0 = OA A 2 0 := by
    rw [ha', hc', cellO hD hA hB h40 2 0, OB_2 hD hA hB h40 0]
    simp [colParity, signC]
  have hbd2 : OA A 0 1 * OA A 1 1 = OA A 2 1 := by
    rw [hb', hd', cellO hD hA hB h40 2 1, OB_2 hD hA hB h40 1]
    simp [colParity, signC]
  refine ms_anticomm' _ _ _ _ (OA_sq hD hA hB h40 0 1) (OA_sq hD hA hB h40 1 0)
    (OA_sq hD hA hB h40 1 1) (OA_sq hD hA hB h40 0 0) (OA_comm hD hA hB h40 0 0 1)
    (OA_comm hD hA hB h40 1 0 1) ?_ ?_
  · rw [hac2, hbd2, ← OA_2 hD hA hB h40, ← OA_2 hD hA hB h40 0, ← OA_2 hD hA hB h40 1,
      cellO hD hA hB h40 2 2, cellO hD hA hB h40 0 2, cellO hD hA hB h40 1 2,
      OB_2 hD hA hB h40 2]
    simp [colParity, signC]
  · rw [hac2, hbd2, OA_comm hD hA hB h40 2 0 1]

end ms

section pauli
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- a Hermitian idempotent matrix is `W W†` for an isometry `W` -/
lemma proj_isometry {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) :
    ∃ (k : ℕ) (W : Matrix ι (Fin k) ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = P := by
  classical
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hD : star U * P * U = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    rw [this]; rfl
  have hPU : P = U * Matrix.diagonal (fun j => (lam j : ℂ)) * star U := by
    rw [← hD]
    calc P = (U * star U) * P * (U * star U) := by rw [hUU']; simp
      _ = U * (star U * P * U) * star U := by noncomm_ring
  have hlam1 : ∀ j, (lam j : ℂ) * lam j = lam j := by
    intro j
    have h1 : Matrix.diagonal (fun j => (lam j : ℂ)) * Matrix.diagonal (fun j => (lam j : ℂ)) =
        Matrix.diagonal (fun j => (lam j : ℂ)) := by
      rw [← hD]
      calc star U * P * U * (star U * P * U) = star U * P * (U * star U) * P * U := by
            noncomm_ring
        _ = star U * (P * P) * U := by rw [hUU']; noncomm_ring
        _ = star U * P * U := by rw [hP]
    have := congrFun (congrFun h1 j) j
    simpa [Matrix.diagonal_mul_diagonal] using this
  let K := {j : ι // lam j ≠ 0}
  have hlamK : ∀ k : K, (lam k.1 : ℂ) = 1 := fun k => by
    have h := hlam1 k.1
    have hne : (lam k.1 : ℂ) ≠ 0 := by exact_mod_cast k.2
    exact (mul_left_cancel₀ hne (h.trans (mul_one _).symm))
  let eK := Fintype.equivFin K
  refine ⟨Fintype.card K, Matrix.of fun i m => U i (eK.symm m).1, ?_, ?_⟩
  · ext m l
    have := congrFun (congrFun hUU (eK.symm m).1) (eK.symm l).1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h : m = l
    · subst h; simp
    · have h' : (eK.symm m).1 ≠ (eK.symm l).1 := fun h'' =>
        h (eK.symm.injective (Subtype.ext h''))
      rw [if_neg h, if_neg h']
  · ext i i'
    rw [hPU]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => lam j ≠ 0)]
    have h0 : ∑ j : {j // ¬ lam j ≠ 0}, U i j.1 * (lam j.1 : ℂ) * star (U i' j.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : lam j.1 = 0 := not_not.mp j.2
      simp [this]
    rw [h0, add_zero]
    rw [← Equiv.sum_comp eK.symm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hlamK]; ring

end pauli

/-- `x^z` for `z ∈ {0,1}` -/
def pw {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Matrix ι ι ℂ) (z : Fin 2) : Matrix ι ι ℂ :=
  if z = 0 then 1 else x

/-- `d^{z_1} c^{z_2}` -/
def Yz {ι : Type*} [Fintype ι] [DecidableEq ι] (c d : Matrix ι ι ℂ) (z : Q2) : Matrix ι ι ℂ :=
  pw d z.1 * pw c z.2

section pauli2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pw_mul {x : Matrix ι ι ℂ} (hx : x * x = 1) (z z' : Fin 2) :
    pw x z * pw x z' = pw x (z + z') := by
  fin_cases z <;> fin_cases z' <;> simp [pw, hx] <;> rfl

lemma pw_comm {x y : Matrix ι ι ℂ} (h : x * y = y * x) (z z' : Fin 2) :
    pw x z * pw y z' = pw y z' * pw x z := by
  fin_cases z <;> fin_cases z' <;> simp [pw, h]

lemma pw_herm {x : Matrix ι ι ℂ} (hx : xᴴ = x) (z : Fin 2) : (pw x z)ᴴ = pw x z := by
  fin_cases z <;> simp [pw, hx]

lemma pw_anti {x y : Matrix ι ι ℂ} (h : x * y = -(y * x)) (z : Fin 2) :
    x * pw y z = (if z = 0 then (1:ℂ) else -1) • (pw y z * x) := by
  fin_cases z <;> simp [pw, h]

lemma pw_commx {x y : Matrix ι ι ℂ} (h : x * y = y * x) (z : Fin 2) :
    x * pw y z = pw y z * x := by
  fin_cases z <;> simp [pw, h]

lemma pw_shift {x : Matrix ι ι ℂ} (hx : x * x = 1) (z : Fin 2) : x * pw x z = pw x (1 + z) := by
  fin_cases z <;> simp [pw, hx] <;> rfl

variable {c d : Matrix ι ι ℂ}

lemma Yz_herm (hc : cᴴ = c) (hd : dᴴ = d) (hcd : c * d = d * c) (z : Q2) :
    (Yz c d z)ᴴ = Yz c d z := by
  unfold Yz
  rw [Matrix.conjTranspose_mul, pw_herm hc, pw_herm hd, pw_comm hcd]

lemma Yz_mul (hcc : c * c = 1) (hdd : d * d = 1) (hcd : c * d = d * c) (z z' : Q2) :
    Yz c d z * Yz c d z' = Yz c d (z + z') := by
  unfold Yz
  calc pw d z.1 * pw c z.2 * (pw d z'.1 * pw c z'.2)
      = pw d z.1 * (pw c z.2 * pw d z'.1) * pw c z'.2 := by noncomm_ring
    _ = pw d z.1 * (pw d z'.1 * pw c z.2) * pw c z'.2 := by rw [pw_comm hcd]
    _ = (pw d z.1 * pw d z'.1) * (pw c z.2 * pw c z'.2) := by noncomm_ring
    _ = pw d (z + z').1 * pw c (z + z').2 := by rw [pw_mul hdd, pw_mul hcc]; rfl

lemma vanish {k : Type*} [Fintype k] {W : Matrix ι k ℂ} {x M : Matrix ι ι ℂ} (hxW : x * W = W) (hWx : Wᴴ * x = Wᴴ)
    (h : x * M = -(M * x)) : Wᴴ * M * W = 0 := by
  have h1 : Wᴴ * M * W = -(Wᴴ * M * W) := by
    calc Wᴴ * M * W = Wᴴ * M * (x * W) := by rw [hxW]
      _ = Wᴴ * (M * x) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (-(x * M)) * W := by rw [h, neg_neg]
      _ = -((Wᴴ * x) * M * W) := by
          rw [Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = -(Wᴴ * M * W) := by rw [hWx]
  have h2 : (2:ℂ) • (Wᴴ * M * W) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h1]; simp
  have := congrArg (fun Y => (1/2:ℂ) • Y) h2
  simpa [smul_smul] using this

end pauli2

section pauli3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma Q2_add_eq_zero : ∀ z z' : Q2, z + z' = 0 ↔ z = z' := by decide

lemma anti_mulD {x M D : Matrix ι ι ℂ} (h : x * M = -(M * x)) (hD : x * D = D * x) :
    x * (M * D) = -((M * D) * x) := by
  rw [← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.mul_assoc, hD, ← Matrix.mul_assoc]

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

theorem pauli_rep (a b c d D : Matrix ι ι ℂ) (ha : aᴴ = a) (hb : bᴴ = b) (hc : cᴴ = c)
    (hd : dᴴ = d) (haa : a * a = 1) (hbb : b * b = 1) (hcc : c * c = 1) (hdd : d * d = 1)
    (hab : a * b = b * a) (hac : a * c = c * a) (hbd : b * d = d * b) (hcd : c * d = d * c)
    (hbc : b * c = -(c * b)) (had : a * d = -(d * a))
    (hDa : a * D = D * a) (hDb : b * D = D * b) (hDc : c * D = D * c) (hDd : d * D = D * d)
    (hD : D.PosDef) :
    ∃ (k : ℕ) (U : Matrix (Q2 × Fin k) ι ℂ) (DK : Matrix (Fin k) (Fin k) ℂ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ DK.PosDef ∧
      U * a * Uᴴ = (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) ∧
      U * b * Uᴴ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) ∧
      U * c * Uᴴ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) ∧
      U * d * Uᴴ = (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) ∧
      U * D * Uᴴ = (1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK := by
  classical
  -- spectral projections of `a` and `b`
  set pa : Matrix ι ι ℂ := (1/2:ℂ) • (1 + a) with hpa
  set pb : Matrix ι ι ℂ := (1/2:ℂ) • (1 + b) with hpb
  set pa' : Matrix ι ι ℂ := (1/2:ℂ) • (1 - a) with hpa'
  set pb' : Matrix ι ι ℂ := (1/2:ℂ) • (1 - b) with hpb'
  have hpaa : pa * pa = pa := by
    simp only [hpa, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, haa]
    module
  have hpbb : pb * pb = pb := by
    simp only [hpb, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hbb]
    module
  have hpab : pa * pb = pb * pa := by
    simp only [hpa, hpb, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hab]
    module
  have hpaH : paᴴ = pa := by
    simp [hpa, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, ha]
  have hpbH : pbᴴ = pb := by
    simp [hpb, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hb]
  have hE0H : (pa * pb).IsHermitian := by
    show (pa * pb)ᴴ = pa * pb
    rw [Matrix.conjTranspose_mul, hpaH, hpbH, hpab]
  have hE0P : pa * pb * (pa * pb) = pa * pb := by
    calc pa * pb * (pa * pb) = pa * (pb * pa) * pb := by noncomm_ring
      _ = pa * (pa * pb) * pb := by rw [hpab]
      _ = (pa * pa) * (pb * pb) := by noncomm_ring
      _ = pa * pb := by rw [hpaa, hpbb]
  obtain ⟨k, W, hWW, hWE⟩ := proj_isometry hE0H hE0P
  have hWfix : ∀ x : Matrix ι ι ℂ, x * (pa * pb) = pa * pb → x * W = W := fun x hx => by
    calc x * W = x * (W * (Wᴴ * W)) := by rw [hWW, Matrix.mul_one]
      _ = (x * (W * Wᴴ)) * W := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hWE, hx, ← hWE, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have haE : a * (pa * pb) = pa * pb := by
    have : a * pa = pa := by
      simp only [hpa, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, haa]; rw [add_comm]
    rw [← Matrix.mul_assoc, this]
  have hbE : b * (pa * pb) = pa * pb := by
    have h1 : b * pb = pb := by
      simp only [hpb, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hbb]; rw [add_comm]
    have h2 : b * pa = pa * b := by
      simp only [hpa, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hab]
    rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, h1]
  have haW := hWfix a haE
  have hbW := hWfix b hbE
  have hWa : Wᴴ * a = Wᴴ := by
    have := congrArg Matrix.conjTranspose haW
    rwa [Matrix.conjTranspose_mul, ha] at this
  have hWb : Wᴴ * b = Wᴴ := by
    have := congrArg Matrix.conjTranspose hbW
    rwa [Matrix.conjTranspose_mul, hb] at this
  -- the group `{1, c, d, dc}`
  have hYH := Yz_herm hc hd hcd
  have hYM := Yz_mul hcc hdd hcd
  have hYW : ∀ w : Q2, Wᴴ * Yz c d w * W = if w = 0 then 1 else 0 := by
    intro w
    obtain ⟨w1, w2⟩ := w
    fin_cases w1 <;> fin_cases w2
    · simp [Yz, pw, hWW]
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.zero_eta, if_true, Fin.mk_one, one_ne_zero, if_false,
        Matrix.one_mul]
      rw [if_neg (by decide)]
      exact vanish hbW hWb hbc
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.zero_eta, if_true, Fin.mk_one, one_ne_zero, if_false,
        Matrix.mul_one]
      rw [if_neg (by decide)]
      exact vanish haW hWa had
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.mk_one, one_ne_zero, if_false]
      rw [if_neg (by decide)]
      refine vanish haW hWa ?_
      rw [← Matrix.mul_assoc, had, Matrix.neg_mul, Matrix.mul_assoc, hac, ← Matrix.mul_assoc]
  -- the unitary
  let Us : Matrix ι (Q2 × Fin k) ℂ := Matrix.of fun i p => (Yz c d p.1 * W) i p.2
  have hconj : ∀ (X : Matrix ι ι ℂ) (z : Q2) (m : Fin k) (z' : Q2) (m' : Fin k),
      (Usᴴ * X * Us) (z, m) (z', m') = (Wᴴ * (Yz c d z * X * Yz c d z') * W) m m' := by
    intro X z m z' m'
    have : Wᴴ * (Yz c d z * X * Yz c d z') * W = (Yz c d z * W)ᴴ * X * (Yz c d z' * W) := by
      rw [Matrix.conjTranspose_mul, hYH]; simp only [Matrix.mul_assoc]
    rw [this]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Us, Matrix.of_apply]
  have hsum : Us * Usᴴ = ∑ z : Q2, Yz c d z * (pa * pb) * Yz c d z := by
    ext i i'
    have : ∀ z : Q2, Yz c d z * (pa * pb) * Yz c d z = (Yz c d z * W) * (Yz c d z * W)ᴴ := by
      intro z
      rw [Matrix.conjTranspose_mul, hYH, ← hWE]; simp only [Matrix.mul_assoc]
    simp_rw [this]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Us, Matrix.of_apply,
      Matrix.sum_apply, Fintype.sum_prod_type]
  -- conjugation rules
  have hσa : ∀ z' : Q2, a * Yz c d z' = (if z'.1 = 0 then (1:ℂ) else -1) • (Yz c d z' * a) := by
    intro z'
    unfold Yz
    rw [← Matrix.mul_assoc, pw_anti had, Matrix.smul_mul, Matrix.mul_assoc, pw_commx hac,
      ← Matrix.mul_assoc]
  have hσb : ∀ z' : Q2, b * Yz c d z' = (if z'.2 = 0 then (1:ℂ) else -1) • (Yz c d z' * b) := by
    intro z'
    unfold Yz
    rw [← Matrix.mul_assoc, pw_commx hbd, Matrix.mul_assoc, pw_anti hbc, Matrix.mul_smul,
      ← Matrix.mul_assoc]
  have hσd : ∀ z' : Q2, d * Yz c d z' = Yz c d ((1, 0) + z') := by
    intro z'
    unfold Yz
    rw [← Matrix.mul_assoc, pw_shift hdd, Prod.fst_add, Prod.snd_add, zero_add]
  have hσc : ∀ z' : Q2, c * Yz c d z' = Yz c d ((0, 1) + z') := by
    intro z'
    unfold Yz
    rw [← Matrix.mul_assoc, pw_commx hcd, Matrix.mul_assoc, pw_shift hcc, Prod.fst_add,
      Prod.snd_add, zero_add]
  have hσD : ∀ z' : Q2, D * Yz c d z' = Yz c d z' * D := by
    intro z'
    unfold Yz
    rw [← Matrix.mul_assoc, pw_commx hDd.symm, Matrix.mul_assoc, pw_commx hDc.symm,
      ← Matrix.mul_assoc]
  -- vanishing against `D`
  have hYDW : ∀ w : Q2, Wᴴ * (Yz c d w * D) * W = if w = 0 then Wᴴ * D * W else 0 := by
    intro w
    obtain ⟨w1, w2⟩ := w
    fin_cases w1 <;> fin_cases w2
    · simp [Yz, pw]
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.zero_eta, if_true, Fin.mk_one, one_ne_zero, if_false,
        Matrix.one_mul]
      rw [if_neg (by decide)]
      exact vanish hbW hWb (anti_mulD hbc hDb)
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.zero_eta, if_true, Fin.mk_one, one_ne_zero, if_false,
        Matrix.mul_one]
      rw [if_neg (by decide)]
      exact vanish haW hWa (anti_mulD had hDa)
    · simp only [Yz, pw]
      simp only [Fin.isValue, Fin.mk_one, one_ne_zero, if_false]
      rw [if_neg (by decide)]
      refine vanish haW hWa (anti_mulD ?_ hDa)
      rw [← Matrix.mul_assoc, had, Matrix.neg_mul, Matrix.mul_assoc, hac, ← Matrix.mul_assoc]
  have hWinj : Function.Injective W.mulVec := by
    intro x y hxy
    have := congrArg (fun v => Wᴴ *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec, hWW] using this
  refine ⟨k, Usᴴ, Wᴴ * D * W, ?_, ?_, hD.conjTranspose_mul_mul_same hWinj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    ext ⟨z, m⟩ ⟨z', m'⟩
    have := hconj 1 z m z' m'
    rw [Matrix.mul_one] at this
    rw [this, Matrix.mul_one, hYM, hYW, Matrix.one_apply]
    by_cases hz : z = z'
    · subst hz
      rw [if_pos ((Q2_add_eq_zero z z).mpr rfl), Matrix.one_apply]
      by_cases hm : m = m' <;> simp [hm]
    · rw [if_neg (fun h => hz ((Q2_add_eq_zero z z').mp h))]
      simp [hz]
  · rw [Matrix.conjTranspose_conjTranspose, hsum]
    have hcbc : c * b * c = -b := by
      rw [show c * b = -(b * c) by rw [hbc, neg_neg], Matrix.neg_mul, Matrix.mul_assoc, hcc,
        Matrix.mul_one]
    have hdad : d * a * d = -a := by
      rw [show d * a = -(a * d) by rw [had, neg_neg], Matrix.neg_mul, Matrix.mul_assoc, hdd,
        Matrix.mul_one]
    have hcpa : c * pa = pa * c := by
      simp only [hpa, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hac]
    have hcpbc : c * pb * c = pb' := by
      simp only [hpb, hpb', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hcc, hcbc, sub_eq_add_neg]
    have hdpad : d * pa * d = pa' := by
      simp only [hpa, hpa', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hdd, hdad, sub_eq_add_neg]
    have hdpb : d * pb * d = pb := by
      simp only [hpb, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hdd, ← hbd, Matrix.mul_assoc]
    have hdpb' : d * pb' * d = pb' := by
      simp only [hpb', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, hdd, ← hbd, Matrix.mul_assoc]
    have hsand : ∀ X Y : Matrix ι ι ℂ, d * (X * Y) * d = (d * X * d) * (d * Y * d) := by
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
    simp only [Yz, pw, Fin.isValue, if_true, one_ne_zero, if_false, Matrix.one_mul,
      Matrix.mul_one]
    rw [t2, t3, t4]
    simp only [hpa, hpb, hpa', hpb', Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, smul_smul]
    module
  · rw [Matrix.conjTranspose_conjTranspose]
    ext ⟨z, m⟩ ⟨z', m'⟩
    rw [hconj, Matrix.mul_assoc (Yz c d z), hσa, Matrix.mul_smul, ← Matrix.mul_assoc, hYM,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    rw [haW, ← Matrix.mul_assoc, hYW]
    rw [Matrix.kroneckerMap_apply, coefZ1]
    by_cases hz : z + z' = 0
    · rw [if_pos hz, if_pos hz]; simp
    · rw [if_neg hz, if_neg hz]; simp
  · rw [Matrix.conjTranspose_conjTranspose]
    ext ⟨z, m⟩ ⟨z', m'⟩
    rw [hconj, Matrix.mul_assoc (Yz c d z), hσb, Matrix.mul_smul, ← Matrix.mul_assoc, hYM,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    rw [hbW, ← Matrix.mul_assoc, hYW]
    rw [Matrix.kroneckerMap_apply, coefZ2]
    by_cases hz : z + z' = 0
    · rw [if_pos hz, if_pos hz]; simp
    · rw [if_neg hz, if_neg hz]; simp
  · rw [Matrix.conjTranspose_conjTranspose]
    ext ⟨z, m⟩ ⟨z', m'⟩
    rw [hconj, Matrix.mul_assoc (Yz c d z), hσc, hYM, hYW]
    rw [Matrix.kroneckerMap_apply, coefX2]
    by_cases hz : z + ((0, 1) + z') = 0
    · rw [if_pos hz, if_pos hz]; simp
    · rw [if_neg hz, if_neg hz]; simp
  · rw [Matrix.conjTranspose_conjTranspose]
    ext ⟨z, m⟩ ⟨z', m'⟩
    rw [hconj, Matrix.mul_assoc (Yz c d z), hσd, hYM, hYW]
    rw [Matrix.kroneckerMap_apply, coefX1]
    by_cases hz : z + ((1, 0) + z') = 0
    · rw [if_pos hz, if_pos hz]; simp
    · rw [if_neg hz, if_neg hz]; simp
  · rw [Matrix.conjTranspose_conjTranspose]
    ext ⟨z, m⟩ ⟨z', m'⟩
    rw [hconj, Matrix.mul_assoc (Yz c d z), hσD, ← Matrix.mul_assoc (Yz c d z), hYM, hYDW]
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hz : z = z'
    · subst hz; rw [if_pos ((Q2_add_eq_zero z z).mpr rfl), if_pos rfl, one_mul]
    · rw [if_neg (fun h => hz ((Q2_add_eq_zero z z').mp h)), if_neg hz, zero_mul]; rfl

end pauli3

section final15
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma half_coef (u v : ℤˣ) : (1/2:ℂ) * (1 + signC u * signC v) = if u = v then 1 else 0 := by
  rcases Int.units_eq_one_or u with h | h <;> rcases Int.units_eq_one_or v with h' | h' <;>
    subst h <;> subst h' <;> norm_num [signC]

lemma factor_eq {α : Type*} [Fintype α] {E : α → Matrix ι ι ℂ} (hE : ∑ a, E a = 1)
    (σ : α → ℤˣ) (u : ℤˣ) :
    (1/2:ℂ) • (1 + signC u • ∑ a', signC (σ a') • E a') =
      ∑ a', (if u = σ a' then (1:ℂ) else 0) • E a' := by
  conv_lhs => rw [← hE]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [smul_smul, ← half_coef]
  module

lemma prod3 {α : Type*} [Fintype α] [DecidableEq α] {E : α → Matrix ι ι ℂ}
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

end final15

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

lemma kron1_mul {k : ℕ} (X Y : Matrix Q2 Q2 ℂ) :
    (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (Y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (X * Y) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

lemma kron1_lin {k : ℕ} (σ : ℂ) (M : Matrix Q2 Q2 ℂ) :
    (1/2:ℂ) • (1 + σ • (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) =
      ((1/2:ℂ) • (1 + σ • M)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  rw [Matrix.smul_kronecker, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]

theorem prop15 {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ) (hD : D.PosDef)
    (A : (i : Fin 3) → RowAns i → Matrix ι ι ℂ) (B : (j : Fin 3) → ColAns j → Matrix ι ι ℂ)
    (hA : ∀ i, IsPOVM (A i)) (hB : ∀ j, IsPOVM (B j))
    (h40 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i → A i s * D * B j t = 0) :
    (∀ i s, A i s * A i s = A i s) ∧ (∀ j t, B j t * B j t = B j t) ∧
      ∃ (k : ℕ) (U : Matrix (Q2 × Fin k) ι ℂ) (DK : Matrix (Fin k) (Fin k) ℂ),
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ DK.PosDef ∧
        (∀ i s, U * A i s * Uᴴ = rowProj i s.1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
        (∀ j t, U * B j t * Uᴴ = colProj j t.1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
        U * D * Uᴴ = (1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK := by
  classical
  have herm : ∀ i j, (OA A i j)ᴴ = OA A i j := by
    intro i j
    unfold OA
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.conjTranspose_smul, signC_star, ((hA i).1 s).1.eq]
  obtain ⟨hbc, had⟩ := ms_rel hD hA hB h40
  have hac : OA A 0 0 * OA A 1 0 = OA A 1 0 * OA A 0 0 := by
    rw [cellO hD hA hB h40 0 0, cellO hD hA hB h40 1 0]; exact OB_comm hD hA hB h40 0 1 0
  have hbd : OA A 0 1 * OA A 1 1 = OA A 1 1 * OA A 0 1 := by
    rw [cellO hD hA hB h40 0 1, cellO hD hA hB h40 1 1]; exact OB_comm hD hA hB h40 0 1 1
  obtain ⟨k, U, DK, hUU, hUU', hDK, hUa, hUb, hUc, hUd, hUD⟩ := pauli_rep (OA A 0 0) (OA A 0 1)
    (OA A 1 0) (OA A 1 1) D (herm 0 0) (herm 0 1) (herm 1 0) (herm 1 1)
    (OA_sq hD hA hB h40 0 0) (OA_sq hD hA hB h40 0 1) (OA_sq hD hA hB h40 1 0)
    (OA_sq hD hA hB h40 1 1) (OA_comm hD hA hB h40 0 0 1) hac hbd (OA_comm hD hA hB h40 1 0 1)
    hbc had (OA_commD hD hA hB h40 0 0).eq (OA_commD hD hA hB h40 0 1).eq
    (OA_commD hD hA hB h40 1 0).eq (OA_commD hD hA hB h40 1 1).eq hD
  have hmul : ∀ X Y : Matrix ι ι ℂ, U * (X * Y) * Uᴴ = (U * X * Uᴴ) * (U * Y * Uᴴ) := by
    intro X Y
    have : (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [this, hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hlin : ∀ (σ : ℂ) (X : Matrix ι ι ℂ),
      U * ((1/2:ℂ) • (1 + σ • X)) * Uᴴ = (1/2:ℂ) • (1 + σ • (U * X * Uᴴ)) := by
    intro σ X
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_mul, hUU, Matrix.smul_mul]
  have hO : ∀ i j, U * OA A i j * Uᴴ = msObs i j ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
    have e02 := OA_2 hD hA hB h40 0
    have e12 := OA_2 hD hA hB h40 1
    have e20 : OA A 2 0 = OA A 0 0 * OA A 1 0 := by
      rw [cellO hD hA hB h40 2 0, OB_2 hD hA hB h40 0, cellO hD hA hB h40 0 0,
        cellO hD hA hB h40 1 0]
      simp [colParity, signC]
    have e21 : OA A 2 1 = OA A 0 1 * OA A 1 1 := by
      rw [cellO hD hA hB h40 2 1, OB_2 hD hA hB h40 1, cellO hD hA hB h40 0 1,
        cellO hD hA hB h40 1 1]
      simp [colParity, signC]
    have e22 := OA_2 hD hA hB h40 2
    intro i j
    fin_cases i <;> fin_cases j
    · exact hUa
    · exact hUb
    · show U * OA A 0 2 * Uᴴ = msObs 0 2 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
      rw [e02, hmul, hUa, hUb, kron1_mul, ← m02]
    · exact hUc
    · exact hUd
    · show U * OA A 1 2 * Uᴴ = msObs 1 2 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
      rw [e12, hmul, hUc, hUd, kron1_mul, ← m12]
    · show U * OA A 2 0 * Uᴴ = msObs 2 0 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
      rw [e20, hmul, hUa, hUc, kron1_mul, ← m20]
    · show U * OA A 2 1 * Uᴴ = msObs 2 1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
      rw [e21, hmul, hUb, hUd, kron1_mul, ← m21]
    · show U * OA A 2 2 * Uᴴ = msObs 2 2 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
      rw [e22, e20, e21, hmul, hmul, hmul, hUa, hUb, hUc, hUd, kron1_mul, kron1_mul, kron1_mul,
        ← m22]
  refine ⟨A_idem hD hA hB h40, B_idem hD hA hB h40, k, U, DK, hUU, hUU', hDK, ?_, ?_, hUD⟩
  · intro i s
    rw [prod3 (hA i).2 (A_ortho hD hA hB h40 i) (A_idem hD hA hB h40 i) Subtype.val
      Subtype.val_injective s]
    rw [hmul, hmul]
    change U * ((1/2:ℂ) • (1 + signC (s.1 0) • OA A i 0)) * Uᴴ *
      (U * ((1/2:ℂ) • (1 + signC (s.1 1) • OA A i 1)) * Uᴴ) *
      (U * ((1/2:ℂ) • (1 + signC (s.1 2) • OA A i 2)) * Uᴴ) = _
    rw [hlin, hlin, hlin, hO, hO, hO, kron1_lin, kron1_lin, kron1_lin, kron1_mul, kron1_mul]
    rfl
  · intro j t
    rw [prod3 (hB j).2 (B_ortho hD hA hB h40 j) (B_idem hD hA hB h40 j) Subtype.val
      Subtype.val_injective t]
    rw [hmul, hmul]
    change U * ((1/2:ℂ) • (1 + signC (t.1 0) • OB B 0 j)) * Uᴴ *
      (U * ((1/2:ℂ) • (1 + signC (t.1 1) • OB B 1 j)) * Uᴴ) *
      (U * ((1/2:ℂ) • (1 + signC (t.1 2) • OB B 2 j)) * Uᴴ) = _
    rw [← cellO hD hA hB h40 0 j, ← cellO hD hA hB h40 1 j, ← cellO hD hA hB h40 2 j]
    rw [hlin, hlin, hlin, hO, hO, hO, kron1_lin, kron1_lin, kron1_lin, kron1_mul, kron1_mul]
    rfl

end W56P
end RightEntanglement

open RightEntanglement

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ) (hD : D.PosDef)
    (A : (i : Fin 3) → RowAns i → Matrix ι ι ℂ) (B : (j : Fin 3) → ColAns j → Matrix ι ι ℂ)
    (hA : ∀ i, IsPOVM (A i)) (hB : ∀ j, IsPOVM (B j))
    (h40 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i → A i s * D * B j t = 0) :
    (∀ i s, A i s * A i s = A i s) ∧ (∀ j t, B j t * B j t = B j t) ∧
      ∃ (k : ℕ) (U : Matrix (Q2 × Fin k) ι ℂ) (DK : Matrix (Fin k) (Fin k) ℂ),
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ DK.PosDef ∧
        (∀ i s, U * A i s * Uᴴ = rowProj i s.1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
        (∀ j t, U * B j t * Uᴴ = colProj j t.1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
        U * D * Uᴴ = (1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK :=
  W56P.prop15 D hD A B hA hB h40
