-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.eeN_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:37:54.048674+00:00
-- url     : https://prove2.me/submissions/db9406b4-a0d8-485a-a6ff-19ba9b48689d

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_TestSideWords_eeN_spec
import Theorems.hex_8e.hex_07.Thm_Formalism_MainNotions_G_Joints_e_mem_Pol
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (i : NIdx Dt) (mu : Fin K → ℤ) (d : TL J Dt.nL r → ℕ) :
    ∀ F ∈ Pol (KK O) K d, eeN D K Dt i mu F ∈ Pol (KK O) K d := by
  intro F hF
  obtain ⟨hiso, hdec⟩ := eeN_spec D K Dt i
  have sys : Formalism.MainNotions.G.Joints.DecSys (fun mu => isoSub (glOps (KK O) K Dt.trueLet (NSet Dt.nL i.1 i.2.val)) mu)
      (eeN D K Dt i) :=
    { id_on := fun mu x hx => (hiso mu).1 x hx
      zero_on := fun mu nu h x hx => (hiso mu).2 nu h x hx
      cover := fun x => (hdec x).elim fun T hT => ⟨T, hT.1⟩
      mem := fun mu x => (hdec x).elim fun T hT => hT.2 mu }
  exact Formalism.MainNotions.G.Joints.e_mem_Pol (sys := sys) (d := d) (mu := mu) (F := F) (hF := hF)
end Formalism.MainNotions.TestSideWords
