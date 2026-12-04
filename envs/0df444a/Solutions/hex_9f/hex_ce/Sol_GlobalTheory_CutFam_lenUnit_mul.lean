-- Prove2me | solution 1 for GlobalTheory.CutFam.lenUnit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:50.683156+00:00
-- url     : https://prove2.me/submissions/cf3fc408-db41-44fc-a7f5-ded124bbb070

import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_46.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOfMemCcAt
import Theorems.hex_de.hex_59.Thm_GlobalTheory_CutFam_length_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
noncomputable section
open GlobalTheory GlobalTheory.CutFam
namespace GlobalTheory.CutFam
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (l : ℕ) {a b : O}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    lenUnit (O := O) l (O ⧸ Ideal.span {a * b}) =
      lenUnit (O := O) l (O ⧸ Ideal.span {a}) + lenUnit (O := O) l (O ⧸ Ideal.span {b}) := by
  unfold lenUnit
  rw [length_span _ (mul_ne_zero ha hb), length_span _ ha, length_span _ hb,
    IsDiscreteValuationRing.addVal_mul]
  have h1 : IsDiscreteValuationRing.addVal O a ≠ ⊤ := fun h =>
    ha (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
  have h2 : IsDiscreteValuationRing.addVal O b ≠ ⊤ := fun h =>
    hb (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
  rw [ENat.toNat_add h1 h2]
  push_cast
  rw [add_div]
end GlobalTheory.CutFam
