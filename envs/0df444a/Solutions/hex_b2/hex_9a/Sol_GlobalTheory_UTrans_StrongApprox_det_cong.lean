-- Prove2me | solution 1 for GlobalTheory.UTrans.StrongApprox.det_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:40:56.475701+00:00
-- url     : https://prove2.me/submissions/127cc28d-89ea-437b-a7c1-ea2676e114d2

import Mathlib
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAnisotropicOrthogonalBasisHermitian
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_13.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidAdjustIntegralAwayStatement
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitaryStatement
import Definitions.hex_0a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryEqQuasiReflectionMulTransvectionsStatement
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidNormalDetOneStatement
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UTrans GlobalTheory.AdLat
open scoped TensorProduct
open GlobalTheory GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.UTrans.StrongApprox
theorem _root_.solution (S : Subring R) (t D : ℕ) (B : Matrix (Fin n) (Fin n) R) (hB : ∀ i j, B i j ∈ S) :
    ∃ s ∈ S, ((t : R) • (1 : Matrix (Fin n) (Fin n) R) + (D : R) • B).det = (t : R) ^ n + D * s := by
  let B' : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨B i j, hB i j⟩
  let I : Ideal S := Ideal.span {(D : S)}
  have h1 : ((t : S) • (1 : Matrix (Fin n) (Fin n) S) + (D : S) • B').det - (t : S) ^ n ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, RingHom.map_det]
    have hD : Ideal.Quotient.mk I (D : S) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    have : (Ideal.Quotient.mk I).mapMatrix ((t : S) • (1 : Matrix (Fin n) (Fin n) S) + (D : S) • B') =
        (Ideal.Quotient.mk I t) • (1 : Matrix (Fin n) (Fin n) (S ⧸ I)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, map_add, map_mul, hD, zero_mul, add_zero, Matrix.one_apply]
      split_ifs <;> simp
    rw [this, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, map_pow, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 h1
  refine ⟨s, s.2, ?_⟩
  have h2 : S.subtype.mapMatrix ((t : S) • (1 : Matrix (Fin n) (Fin n) S) + (D : S) • B') =
      (t : R) • (1 : Matrix (Fin n) (Fin n) R) + (D : R) • B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, Matrix.one_apply, map_natCast]
    split_ifs <;> simp [B']
  rw [← h2, ← RingHom.map_det, ← sub_eq_iff_eq_add',
    show (t : R) ^ n = S.subtype ((t : S) ^ n) by simp, ← map_sub, ← hs]
  simp [mul_comm]
end GlobalTheory.UTrans.StrongApprox
