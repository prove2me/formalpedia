-- Prove2me | solution 1 for GlobalTheory.Mem.FieldsEx.value_le_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:38:07.756576+00:00
-- url     : https://prove2.me/submissions/95d0e613-1e99-4471-a7ad-af29531da947

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_62.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRootsStatement
import Definitions.hex_47.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllipticTorsionPointCoordinatesFiniteStatement
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgebraicOfEllipticTorsionCoordinatesFiniteStatement
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipalStatement
import Definitions.hex_f0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdFinrankStatement
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofiniteStatement
import Definitions.hex_f5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobeniusStatement
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTopStatement
import Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormModEqOneOfPrincipalRayClassStatement
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultipleStatement
import Definitions.hex_a1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorPowPrimeOneModModulusStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterValueViaPowerGeneratorStatement
import Definitions.hex_87.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharacterValueMemKummerFieldStatement
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Theorems.hex_b6.hex_cc.Thm_GlobalTheory_Mem_FieldsEx_valueField_le
import Theorems.hex_6a.hex_40.Thm_GlobalTheory_Mem_FieldsEx_host_cplx
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_67.hex_60.Thm_GlobalTheory_Mem_Fld_modulus_ne_zero
import Theorems.hex_d9.hex_88.Thm_GlobalTheory_Mem_Fld_natIdeal_ne_bot
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {P : Pre} (D : FieldDat P) (C : Chars P)
namespace GlobalTheory.Mem.FieldsEx
theorem _root_.solution (χ : HChar P.host.E) (n : P.R.Psi → ℤ) (r : ℤ) (hi : χ.HasInf (embPsi P.host) n)
    (he : ∀ i, Even (n i - r)) (hu : ∀ v, (∀ p, p ∣ modulus P → OverP P.host p v → p = 0) → χ.UnrAt v)
    (ht : ∀ v, χ.TameAt v) : valueField χ ((r : ℝ) / 2) ≤ D.V := by
  have := host_cplx P
  have : IsGalois ℚ P.host.E := P.host.hostE_isGalois
  obtain ⟨c, -, hcm, -⟩ := GlobalTheory.Mem.HostCM.host_cm P.R P.host
  refine valueField_le _ (natIdeal_ne_bot (modulus_ne_zero P)) D.isRay _ hcm.bij χ n r hi he
    (fun v hv => hu v fun p hp ho => absurd ?_ hv) ht
  obtain ⟨k, hk⟩ := hp
  rw [Ideal.dvd_span_singleton, hk, Nat.cast_mul]
  exact v.asIdeal.mul_mem_right _ ho
end GlobalTheory.Mem.FieldsEx
