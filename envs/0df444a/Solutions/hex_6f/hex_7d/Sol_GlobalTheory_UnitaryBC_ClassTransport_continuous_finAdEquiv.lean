-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.ClassTransport.continuous_finAdEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:15:59.299478+00:00
-- url     : https://prove2.me/submissions/87afbe96-3784-48c2-abd1-9df92d9b163c

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Theorems.hex_dd.hex_38.Thm_GlobalTheory_UnitaryBC_ClassTransport_finAdEquiv_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
noncomputable section
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.ClassTransport
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnitaryBC.ClassTransport
theorem _root_.solution : Continuous (GlobalTheory.LFun.finAdEquiv F E) := by
  haveI : IsModuleTopology (FiniteAdeleRing (𝓞 F) F) (FiniteAdeleRing (𝓞 F) F ⊗[F] E) := ⟨rfl⟩
  let φ : (FiniteAdeleRing (𝓞 F) F ⊗[F] E) →ₛₗ[GlobalTheory.AdeleBaseChange.adMap F E] FiniteAdeleRing (𝓞 E) E :=
    { toFun := GlobalTheory.LFun.finAdEquiv F E
      map_add' := map_add _
      map_smul' := fun a y => finAdEquiv_smul a y }
  exact IsModuleTopology.continuous_of_linearMapₛₗ (continuous_adMap F E) φ
end GlobalTheory.UnitaryBC.ClassTransport
