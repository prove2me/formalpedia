-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.mem_dualSet_Lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:58:47.574262+00:00
-- url     : https://prove2.me/submissions/fab16a53-7fe6-41e6-ae1c-25f8e1283baa

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Theorems.hex_05.hex_48.Thm_Formalism_MainNotions_Gaps_LevGap_mem_dualSet_latT
import Theorems.hex_fc.hex_b9.Thm_Formalism_MainNotions_Gaps_LevGap_LbOf_eq_latT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
open Formalism.MainNotions.Gaps.LG
variable {E : Type} [Field E] [NumberField E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {k : ℕ} (hk : 0 < k) (P : Par F E k) (hJ : P.J = 1) {y : Fin k → E} :
    y ∈ dualSet (P.σ : E →+* E) P.J P.Lb ↔
      P.σ (P.pz : E) * y ⟨0, hk⟩ ∈ (algebraMap (𝓞 E) E).range ∧
        ∀ i : Fin k, i ≠ ⟨0, hk⟩ → y i ∈ (algebraMap (𝓞 E) E).range := by
  have hL : P.Lb = latT (⟨0, hk⟩ : Fin k) P.pz := LbOf_eq_latT hk P.pz
  rw [hL, hJ]
  exact mem_dualSet_latT _
end Formalism.MainNotions.Gaps.LevGap
