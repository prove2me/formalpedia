-- Prove2me | solution 1 for GlobalTheory.TwistChoice.val_pos_iff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:15:00.772856+00:00
-- url     : https://prove2.me/submissions/d32ac875-72ce-4cf2-80c6-ae0810c4b1d2

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivMapLattice
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Theorems.hex_1b.hex_8f.Thm_GlobalTheory_TwistChoice_val_pos_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable (D : D7)
namespace GlobalTheory.TwistChoice
theorem _root_.solution (w : D.what₂.places.Pl) (x : 𝓞 ↥D.LL0) :
    0 < D.what₂.places.val w ((x : ↥D.LL0) : D.what₂.LL) ↔
      algebraMap (𝓞 ↥D.LL0) (𝓞 D.what₂.LL) x ∈ (D.plEq w).asIdeal := by
  rw [val_pos_iff, ← (D.plEq w).valuation_lt_one_iff_mem (K := D.what₂.LL)]
  rfl
end GlobalTheory.TwistChoice
