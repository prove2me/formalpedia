-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaMomentResources.weight_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T13:33:47.083867+00:00
-- url     : https://prove2.me/submissions/4d3f949c-e5ad-4261-babf-cbfc8327d747

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_ef.hex_07.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaPairMass
import Definitions.hex_08.hex_78.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaReporterBounds
import Definitions.hex_3d.hex_45.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSourceCertificate
import Definitions.hex_7e.hex_e4.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaQueryModel
import Definitions.hex_0d.hex_30.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaMomentResources
import Theorems.hex_4d.hex_c1.Thm_ThreeSum_LightTernaryMomentChannels_left_bound
import Theorems.hex_03.hex_bc.Thm_ThreeSum_LightTernaryMomentChannels_right_bound
import Theorems.hex_63.hex_6e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalMomentWeightBounds_left_bound
import Theorems.hex_ed.hex_88.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalMomentWeightBounds_right_bound


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaMomentResources
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPairMass
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeMomentBounds
open WeightedGlobalMomentWeightBounds
variable {p m F r : ℕ} [Fact p.Prime]
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaMomentResources
theorem _root_.solution (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (B C : ℕ→ℤ) (U K : ℕ)
    (hB : ∀ i<I.nB, |B i|≤(U : ℤ)) (hC : ∀ i<I.nC, |C i|≤(U : ℤ))
    (hcap : leftBound U K≤I.weightCap) :
    ∀ k<K+1, ∀ j≤k,
      (∀ i<(setup (r := r) maps τ cap Q I).left.NL,
        |LightWeightedGlobalMomentChannelFactory.leftWeights k j B i|≤
          ((setup (r := r) maps τ cap Q I).left.weightU : ℤ)) ∧
      (∀ i<(setup (r := r) maps τ cap Q I).right.NL,
        |LightWeightedGlobalMomentChannelFactory.rightWeights k j C i|≤
          ((setup (r := r) maps τ cap Q I).right.weightU : ℤ)) := by
  intro k hk j hj
  have hright : rightBound U K≤I.weightCap := by
    apply le_trans _ hcap
    unfold leftBound rightBound
    exact Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · intro i hi
    exact (left_bound (B i) (hB i hi) (by omega) hj).trans (Int.ofNat_le.mpr hcap)
  · intro i hi
    exact (right_bound (C i) (hC i hi) (by omega)).trans (Int.ofNat_le.mpr hright)
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaMomentResources
