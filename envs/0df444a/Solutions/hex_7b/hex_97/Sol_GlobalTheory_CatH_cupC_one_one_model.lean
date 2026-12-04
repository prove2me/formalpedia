-- Prove2me | solution 1 for GlobalTheory.CatH.cupC_one_one_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:08:34.597445+00:00
-- url     : https://prove2.me/submissions/8affb552-1448-4f99-a645-46c52f320f17

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.CatH
namespace GlobalTheory.CatH
theorem _root_.solution {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ ModuleCat.{0} R} (μ : Mult F)
    (f g : Cn F 1) (s : ComposableArrows C 2) :
    cupC μ (show 1 + 1 = 2 from rfl) f g s =
      μ.mul _ ((F.map (s.map' 1 2)).hom (f ((fr_mono 1 2 (by omega)).functor ⋙ s)))
        ((F.map (s.map' 2 2)).hom (g ((bk_mono 1 1 2 (by omega)).functor ⋙ s))) := rfl
end GlobalTheory.CatH
