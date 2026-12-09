-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.eeN_selfadj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:37:18.44102+00:00
-- url     : https://prove2.me/submissions/269cda8a-0740-4507-a801-fdc732bd4904

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_TestSideWords_eeN_spec
import Theorems.hex_07.hex_19.Thm_Formalism_MainNotions_G_GLWeightTheory_filtered_projector_corollary_field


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
theorem _root_.solution {n' : ℕ} (S : UniformizedDVR p O) (hR : AdmissibleDVR p n' O) (i : NIdx Dt) (mu : Fin K → ℤ)
    (F G : MvPolynomial (TL J Dt.nL r × Fin K) (KK O)) :
    fock (eeN D K Dt i mu F) G = fock F (eeN D K Dt i mu G) := by
  have hc := ((Formalism.MainNotions.G.GLWeightTheory.filtered_projector_corollary_field D) p n' O S hR K (TL J Dt.nL r) Dt.trueLet 1
    (fun _ => NSet (r := r) Dt.nL i.1 i.2.val) monotone_const).2
    (fun _ => eeN D K Dt i) (fun _ lam => (eeN_spec D K Dt i).1 lam)
  exact hc.2.2.2.1 0 mu F G
end Formalism.MainNotions.TestSideWords
