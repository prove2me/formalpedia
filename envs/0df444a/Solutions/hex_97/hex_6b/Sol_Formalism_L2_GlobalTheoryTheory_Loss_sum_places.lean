-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.sum_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:57.888582+00:00
-- url     : https://prove2.me/submissions/a2596da4-f8cc-47ff-bbcd-ae4c18432335

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_98.hex_38.Thm_Formalism_BasicNotions_factEtaMean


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (S : Finset D.what₂.places.Pl) (Q : Finset ℕ) (h : ℕ → ℝ) (hQ : ∀ p ∈ Q, p.Prime)
    (hin : ∀ p ∈ Q, ∀ w, D.what₂.places.resChar w = p → w ∈ S)
    (hout : ∀ w ∈ S, D.what₂.places.resChar w ∉ Q → h (D.what₂.places.resChar w) = 0) :
    ∑ w ∈ S, Lnk.lE w * h (D.what₂.places.resChar w) = ∑ p ∈ Q, Real.log p * h p := by
  classical
  have h1 : ∑ w ∈ S, Lnk.lE w * h (D.what₂.places.resChar w) =
      ∑ w ∈ S.filter (fun w => D.what₂.places.resChar w ∈ Q), Lnk.lE w * h (D.what₂.places.resChar w) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    by_cases hq : D.what₂.places.resChar w ∈ Q
    · rw [if_pos hq]
    · rw [if_neg hq, hout w hw hq, mul_zero]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := D.what₂.places.resChar) (t := Q)
    (fun w hw => (Finset.mem_filter.1 hw).2)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e1 : ∑ w ∈ (S.filter (fun w => D.what₂.places.resChar w ∈ Q)).filter (fun w => D.what₂.places.resChar w = p),
      Lnk.lE w * h (D.what₂.places.resChar w) =
      (∑ w ∈ (S.filter (fun w => D.what₂.places.resChar w ∈ Q)).filter (fun w => D.what₂.places.resChar w = p),
        Lnk.lE w) * h p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [(Finset.mem_filter.1 hw).2]
  rw [e1]
  congr 1
  exact factEtaMean D p (hQ p hp) _ (fun w => ⟨fun hw => (Finset.mem_filter.1 hw).2, fun hw =>
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hin p hp w hw, hw ▸ hp⟩, hw⟩⟩)
end Formalism.L2.GlobalTheoryTheory.Loss
