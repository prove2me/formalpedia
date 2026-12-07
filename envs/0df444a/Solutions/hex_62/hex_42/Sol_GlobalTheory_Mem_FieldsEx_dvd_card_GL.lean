-- Prove2me | solution 1 for GlobalTheory.Mem.FieldsEx.dvd_card_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:22.6842+00:00
-- url     : https://prove2.me/submissions/86dbd69d-8e61-4174-98e6-2261a30f5e51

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
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr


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
theorem _root_.solution {g r : ℕ} (hg : g.Prime) (hr : 2 ≤ r) : g * (g - 1) ∣ Nat.card (GL (Fin r) (ZMod g)) := by
  have := Fact.mk hg
  rw [Matrix.card_GL_field, ZMod.card]
  refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r)))
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  refine ⟨g ^ s, ?_⟩
  show g ^ (s + 2) - g ^ (s + 1) = _
  rw [mul_right_comm, Nat.mul_sub_one]
  congr 1 <;> ring
end GlobalTheory.Mem.FieldsEx
