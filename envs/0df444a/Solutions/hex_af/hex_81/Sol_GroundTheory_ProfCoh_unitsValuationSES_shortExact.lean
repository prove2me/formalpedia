-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsValuationSES_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:46.112962+00:00
-- url     : https://prove2.me/submissions/214d3cda-1a52-4caf-b3ec-d00d17c41093

import Mathlib
import Definitions.hex_4b.hex_d1.Def_GroundTheory_ProfiniteCohomology_GaloisModules_CoeGalRootsOfUnityHomApply
import Definitions.hex_76.hex_72.Def_GroundTheory_LocalFields_HerbrandLocalBase
import Definitions.hex_8a.hex_03.Def_GroundTheory_LocalFields_UnitsGalois
import Definitions.hex_a8.hex_51.Def_GroundTheory_TateCohomology_Characters
import Definitions.hex_45.hex_58.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_IntegerUnitsToUnitsHomApply
import Theorems.hex_e1.hex_7f.Thm_GroundTheory_LocalField_exact_unitsIncl_unitsOrd
import Theorems.hex_e7.hex_65.Thm_GroundTheory_LocalField_unitsOrd_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory GroundTheory.LocalField ValuativeRel
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution : (unitsValuationSES K L).ShortExact where
  exact := GroundTheory.GroupCoh.shortComplex_exact_of_forall fun x hx =>
    (exact_unitsIncl_unitsOrd (L := L) x).1 hx
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ h =>
    Additive.toMul.injective (unitsIncl_injective (K := L) (congrArg Additive.toMul h))
  epi_g := (Rep.epi_iff_surjective _).2 (unitsOrd_surjective (L := L))
end GroundTheory.ProfCoh
