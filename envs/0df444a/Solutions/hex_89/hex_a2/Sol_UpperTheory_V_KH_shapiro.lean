-- Prove2me | solution 1 for UpperTheory.V.KH.shapiro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:52:01.757212+00:00
-- url     : https://prove2.me/submissions/5b2a51c5-4dcb-4258-877e-3edebc8d55d2

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_5f.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_IndPerm
import Definitions.hex_32.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Shapiro
import Theorems.hex_39.hex_ed.Thm_UpperTheory_V_KH_indPerm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH
namespace UpperTheory.V.KH
theorem _root_.solution :
    ∀ (G X : Type) [Group G] [MulAction G X] [MulAction.IsPretransitive G X] (x : X) (n : ℕ),
      Nonempty (groupHomology (permRep G X) n ≃+ HZ (MulAction.stabilizer G x) n) := by
  intro G X _ _ _ x n
  classical
  obtain ⟨e⟩ := indPerm G X x
  let i1 := (groupHomology.functor ℤ G n).mapIso e.symm
  let i2 := groupHomology.indIso (MulAction.stabilizer G x) (Rep.trivial ℤ (MulAction.stabilizer G x) ℤ) n
  exact ⟨(i1 ≪≫ i2).toLinearEquiv.toAddEquiv⟩
end UpperTheory.V.KH
