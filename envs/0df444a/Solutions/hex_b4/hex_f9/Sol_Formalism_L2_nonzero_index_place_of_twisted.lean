-- Prove2me | solution 1 for Formalism.L2.nonzero_index_place_of_twisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:02:37.845398+00:00
-- url     : https://prove2.me/submissions/57094910-b03d-4cbf-9d74-56fdd657b81d

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_ac.hex_9e.Thm_Formalism_L2_sidePl_conj
import Theorems.hex_88.hex_ae.Thm_Formalism_L2_nonzeroIndexPlace_of_sidePl_twistedAt
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_8b.hex_aa.Thm_Formalism_MainNotions_twistedAt_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
namespace Formalism.L2
theorem _root_.solution (hT : NChoiceTied D C I Av) (hc : ConjPreservesLL0 D) (w : D.what₂.places.Pl) (hw : TwistedAt D w) :
    D.ntw.NonzeroIndexPlace (C.twI w) := by
  have hs := hT.sd_place w hw
  cases hsd : C.sd w with
  | true =>
    rw [hsd] at hs
    exact nonzeroIndexPlace_of_sidePl_twistedAt D w _ hs hw
  | false =>
    rw [hsd] at hs
    unfold ConjPreservesLL0 at hc
    have hstar : ∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0 := by
      intro x
      obtain ⟨y, hy⟩ := hc x
      rw [← hy]
      exact y.2
    exact nonzeroIndexPlace_of_sidePl_twistedAt D (D.what₂.places.conj w) _ (sidePl_conj D hstar w _ _ hs) ((twistedAt_conj D w).2 hw)
end Formalism.L2
