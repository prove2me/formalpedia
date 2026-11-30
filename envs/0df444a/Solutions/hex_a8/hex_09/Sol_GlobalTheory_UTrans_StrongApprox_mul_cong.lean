-- Prove2me | solution 1 for GlobalTheory.UTrans.StrongApprox.mul_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:09.664984+00:00
-- url     : https://prove2.me/submissions/f6868ce9-96dd-44a9-837c-76a66ad5266c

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
import Theorems.hex_23.hex_09.Thm_GlobalTheory_UTrans_StrongApprox_natCast_smul_mem
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UTrans GlobalTheory.AdLat
open scoped TensorProduct
open GlobalTheory GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.UTrans.StrongApprox
theorem _root_.solution {H : AddSubgroup (Fin n → R)} {M t t' : ℕ} {A A' C C' : Matrix (Fin n) (Fin n) R}
    (hC : C ∈ stab H) (hC' : C' ∈ stab H) (h : (t : R) • (A - 1) = (M : R) • C)
    (h' : (t' : R) • (A' - 1) = (M : R) • C') :
    ∃ B ∈ stab H, ((t * t' : ℕ) : R) • (A * A' - 1) = (M : R) • B := by
  refine ⟨(M : R) • (C * C') + (t' : R) • C + (t : R) • C', add_mem (add_mem
    (natCast_smul_mem _ (mul_mem hC hC')) (natCast_smul_mem _ hC)) (natCast_smul_mem _ hC'), ?_⟩
  have e1 : A * A' - 1 = (A - 1) * (A' - 1) + (A - 1) + (A' - 1) := by noncomm_ring
  have e2 : ((t * t' : ℕ) : R) • (A * A' - 1) = ((t : R) • (A - 1)) * ((t' : R) • (A' - 1)) +
      (t' : R) • ((t : R) • (A - 1)) + (t : R) • ((t' : R) • (A' - 1)) := by
    rw [e1, Matrix.smul_mul, Matrix.mul_smul]; push_cast; module
  rw [e2, h, h', Matrix.smul_mul, Matrix.mul_smul]
  module
end GlobalTheory.UTrans.StrongApprox
