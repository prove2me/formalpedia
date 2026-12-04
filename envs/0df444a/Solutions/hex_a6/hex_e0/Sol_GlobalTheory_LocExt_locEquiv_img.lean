-- Prove2me | solution 1 for GlobalTheory.LocExt.locEquiv_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:50:01.801545+00:00
-- url     : https://prove2.me/submissions/af120592-503c-4071-b344-5d31f8814b03

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Theorems.hex_86.hex_9f.Thm_GlobalTheory_LocExt_locEquiv_ext
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocExt
variable {D : D7}
namespace GlobalTheory.LocExt
theorem _root_.solution (Z : LocDat D) (p : PlF D) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) :
    Formalism.MainNotions.S.LocNG.img (M := Z.M p) (locEquiv p γ) (lattice₂ D Z.M p Λ) = lattice₂ D Z.M p (Formalism.HermitianLatticesTheory.gmap γ Λ) := by
  unfold Formalism.MainNotions.S.LocNG.img lattice₂ Formalism.HermitianLatticesTheory.gmap
  rw [Submodule.map_span]
  congr 1
  rw [Submodule.map_coe, Set.image_image, Set.image_image]
  refine Set.image_congr fun x _ => ?_
  exact locEquiv_ext p γ x
end GlobalTheory.LocExt
