-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.telescope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:39.925671+00:00
-- url     : https://prove2.me/submissions/addf94c4-4f68-452a-9b6c-498ef67a03b5

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_45.hex_25.Thm_GlobalTheory_EtC_CupSpec_face_sub_le
import Theorems.hex_7a.hex_b8.Thm_GlobalTheory_EtC_CupSpec_face_sub_gt
import Theorems.hex_43.hex_1d.Thm_GlobalTheory_EtC_CupSpec_face_sub_mid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {N : ℕ} (x : Sx E (N + 1) U) {A : Type*} [AddCommGroup A] {p r : ℕ} (hN : p + r = N) (φ : Sx E p U → Sx E r U → A) :
    ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) • φ ((x.face i).sub 0 p (by omega)) ((x.face i).sub p r (by omega)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • φ ((x.sub 0 (p + 1) (by omega)).face i) (x.sub (p + 1) r (by omega)) +
      (-1 : ℤ) ^ p • ∑ j : Fin (r + 2), (-1 : ℤ) ^ (j : ℕ) •
        φ (x.sub 0 p (by omega)) ((x.sub p (r + 1) (by omega)).face j) := by
  have e1 : (x.sub 0 (p + 1) (by omega)).face (Fin.last (p + 1)) = x.sub 0 p (by omega) :=
    (face_sub_mid x ⟨p + 1, by omega⟩ 0 p (by omega) (Fin.last _) (by simp)).symm.trans
      (face_sub_gt x _ 0 p _ (by simp))
  have e2 : (x.sub p (r + 1) (by omega)).face 0 = x.sub (p + 1) r (by omega) :=
    (face_sub_mid x ⟨p, by omega⟩ p r (by omega) 0 (by simp)).symm.trans (face_sub_le x _ p r _ (by simp))
  rw [← Fin.sum_congr' _ (show (p + 1) + (r + 1) = N + 2 by omega), Fin.sum_univ_add,
    Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := r + 1), e1, e2, smul_add, Finset.smul_sum]
  have c : (-1 : ℤ) ^ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ) • φ (x.sub 0 p (by omega)) (x.sub (p + 1) r (by omega)) +
      (-1 : ℤ) ^ p • (-1 : ℤ) ^ ((0 : Fin (r + 2)) : ℕ) • φ (x.sub 0 p (by omega)) (x.sub (p + 1) r (by omega)) = 0 := by
    simp [pow_succ]
  have key : ∀ a b c d e f : A, c + d = 0 → a = e → b = f → a + b = e + c + (d + f) := by
    rintro a b c d _ _ h rfl rfl
    rw [add_assoc, ← add_assoc c, h, zero_add]
  refine key _ _ _ _ _ _ c (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · rw [face_sub_mid x _ 0 p _ i.castSucc (by simp), face_sub_le x _ p r _ (by simpa using Nat.lt_succ_iff.1 i.2)]
    rfl
  · rw [face_sub_mid x _ p r _ j.succ (by simp; omega), face_sub_gt x _ 0 p _ (by simp; omega), smul_smul, ← pow_add]
    congr 2
    simp; omega
end GlobalTheory.EtC.CupSpec
