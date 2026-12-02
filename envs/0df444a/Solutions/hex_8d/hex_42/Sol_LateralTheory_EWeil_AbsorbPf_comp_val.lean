-- Prove2me | solution 1 for LateralTheory.EWeil.AbsorbPf.comp_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:36:35.827012+00:00
-- url     : https://prove2.me/submissions/b1b5cc2b-fc3b-46dc-b74e-b44a2a8222ed

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf
variable {A : CommRingCat.{0}} {Ω : Type} [Field Ω] (ι : A →+* Ω) {N : Type} (M : N → CommRingCat.{0})
  (tM : ∀ n, A ⟶ M n)
variable {ι M tM}
namespace LateralTheory.EWeil.AbsorbPf
theorem _root_.solution {X Y Z : Obj ι M tM} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (show Hm X Z from f ≫ g).1 = (show Hm X Y from f).1 ≫ (show Hm Y Z from g).1 := rfl
end LateralTheory.EWeil.AbsorbPf
