-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.bad_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:29.88216+00:00
-- url     : https://prove2.me/submissions/6263c12a-391d-4eb5-b0e5-28c504fc5c19

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
open Classical
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (p : ℕ) : ((Fm.TTn x).filter (fun n => badAt (Fm.Gx x i0) p n)).card = (badTops (Fm.Gx x i0) p).card := by
  have hcast : ∀ t : G.HH (Fm.D x i0), (Fm.D x i0).R.ofNat t.val = t := fun t => (Fm.D x i0).R.toFrame.ofNat_val t
  have himg : (Fm.TTn x).filter (fun n => badAt (Fm.Gx x i0) p n) = (badTops (Fm.Gx x i0) p).image Formalism.HC.Frame.A.val := by
    ext n
    rw [Finset.mem_filter, Finset.mem_image, ← Fm.TT_eq x i0, Finset.mem_image]
    unfold badTops badAt
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hb⟩
      rw [hcast] at hb
      exact ⟨t, Finset.mem_filter.2 ⟨ht, hb⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      rw [hcast]
      exact ⟨⟨t, h1, rfl⟩, h2⟩
  rw [himg, Finset.card_image_of_injective _ (Formalism.HC.Frame.A.val_injective _)]
end Formalism.L2.GlobalTheoryTheory.Loss
