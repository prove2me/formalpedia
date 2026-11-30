-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.clSum_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:33:11.444673+00:00
-- url     : https://prove2.me/submissions/d7dbd8d4-b666-49d2-bcb7-8636329b78ab

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {aTop : Fin X.s → ℕ} (hfin : {b | Kept X.p X.r (X.S C0 CE1 CE2) aTop b}.Finite)
    (f : SegBlock X.s X.r → ℕ) (dl : DCl X) :
    clSum C0 CE1 CE2 X f aTop dl = ∑ b ∈ hfin.toFinset.filter (fun b => (b.rz, b.ry) = dl), f b := by
  classical
  unfold clSum
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset), Finset.sum_filter]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hk : Kept X.p X.r (X.S C0 CE1 CE2) aTop b := hfin.mem_toFinset.1 hb
    by_cases h : (b.rz, b.ry) = dl
    · rw [if_pos h, if_pos ⟨hk, congrArg Prod.fst h, congrArg Prod.snd h⟩]
    · rw [if_neg h, if_neg]
      rintro ⟨-, h1, h2⟩
      exact h (Prod.ext h1 h2)
  · intro b hb
    rw [Function.mem_support] at hb
    rw [Finset.mem_coe, hfin.mem_toFinset]
    by_contra hk
    exact hb (if_neg fun h => hk h.1)
end Formalism.MainNotions.G.CountingStatementReduction
