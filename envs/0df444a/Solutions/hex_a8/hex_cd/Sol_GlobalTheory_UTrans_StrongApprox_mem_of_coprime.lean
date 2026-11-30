-- Prove2me | solution 1 for GlobalTheory.UTrans.StrongApprox.mem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:14.622491+00:00
-- url     : https://prove2.me/submissions/39a53950-3efa-44bf-8000-03b377696464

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
theorem _root_.solution {H : AddSubgroup (Fin n → R)} {k l : ℕ} (hkl : k.Coprime l)
    {A : Matrix (Fin n) (Fin n) R} (hk : (k : R) • A ∈ stab H) (hl : (l : R) • A ∈ stab H) :
    A ∈ stab H := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hkl
  have e : A = a • ((k : R) • A) + b • ((l : R) • A) := by
    rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul, ← add_smul]
    have := congrArg (Int.cast : ℤ → R) hab
    push_cast at this
    rw [this, one_smul]
  rw [e]
  exact add_mem (zsmul_mem hk a) (zsmul_mem hl b)
end GlobalTheory.UTrans.StrongApprox
