-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaSelectorAllocation.selector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T22:45:58.97945+00:00
-- url     : https://prove2.me/submissions/f2d456ce-2ecc-4eff-b14c-2434116ebe7c

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_53.hex_3f.Def_Submission_Weighted_Global_TernaryArenaCandidateScoreBounds
import Definitions.hex_81.hex_97.Def_Submission_Weighted_Global_TernaryArenaSelectorAllocation
import Theorems.hex_76.hex_d0.Thm_ThreeSum_WeightedGlobalArenaSelectorAllocation_word_envelope
import Theorems.hex_31.hex_f6.Thm_ThreeSum_WeightedGlobalArenaSelectorAllocation_controls
import Theorems.hex_f4.hex_41.Thm_ThreeSum_LightKaratsuba_ProductAt_bound
import Theorems.hex_4e.hex_7d.Thm_ThreeSum_WeightedFrontendResources_controls
import Theorems.hex_f7.hex_8b.Thm_ThreeSum_WeightedGlobalArenaAllocationResources_ok
import Theorems.hex_36.hex_43.Thm_ThreeSum_WeightedGlobalArenaFrontBounds_capacity
import Theorems.hex_7e.hex_d5.Thm_ThreeSum_WeightedGlobalArenaSourceControls_controls
import Theorems.hex_df.hex_1e.Thm_ThreeSum_WeightedGlobalArenaSourceValues_bound
import Theorems.hex_29.hex_f6.Thm_ThreeSum_WeightedGlobalFrontendResources_controls


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSelectorAllocation
open Light WeightedGlobalArenaPrefixFootprints WeightedGlobalArenaAllocation WeightedGlobalArenaLayout
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters
variable {p m F : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000
namespace ThreeSum.WeightedGlobalArenaSelectorAllocation
theorem _root_.solution {lim : Limits} {depth : ℕ}
    (maps : Fin F→Weight m p) (τ cap M b K H drift scale : ℕ)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (n U j nO free : ℕ) (hj : j≤Nat.clog M (n^2))
    (hO : nO≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim free depth) :
    (LightTernaryRowSelector.word
      ((p^(LightWeightedGlobalDimensions.dim M b p K n U))^2)
      ((numbers maps τ cap M b K H drift scale n U j).candidateScore)
      (p^j) (p^j) ((p^(2*K))^j)
      (9^j*n^2) (9^j*n^2)
      ((drift*scale)^j*LightTernaryInitialBudgets.initial K b n
        (LightWeightedGlobalDimensions.J M b n U) nO) : ℤ)≤lim.word := by
  obtain ⟨hT,hd,hp,ht,hinit,hscore,hmenu⟩ := controls maps τ cap M b K H drift scale n U j nO hO
  have hh := word_envelope hT hmenu hscore hd hd hp ht ht hinit
  have he := Alloc.bound n U j hj
  have hc : LightTernaryRowSelector.word
      ((p^(LightWeightedGlobalDimensions.dim M b p K n U))^2)
      ((numbers maps τ cap M b K H drift scale n U j).candidateScore)
      (p^j) (p^j) ((p^(2*K))^j) (9^j*n^2) (9^j*n^2)
      ((drift*scale)^j*LightTernaryInitialBudgets.initial K b n
        (LightWeightedGlobalDimensions.J M b n U) nO)≤capacity Alloc.D Alloc.E (n+U) :=
    hh.trans he
  exact (Int.ofNat_le.mpr hc).trans (WeightedGlobalArenaAllocationResources.ok Alloc hok).2.1
end ThreeSum.WeightedGlobalArenaSelectorAllocation
