-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineCech.isLB_pullC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:37:50.119165+00:00
-- url     : https://prove2.me/submissions/719f3e59-75b8-4ea6-aeb2-8dc9e20e8abf

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_IsKumCoc
import Definitions.hex_f3.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubeSymmetricSwapFirst
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi (LB res)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory.ProjSpace (chart O1 O1_isLB ratioUnit)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineCech
namespace GlobalTheory.CompanionTheory.LineCech
theorem _root_.solution {T X : Scheme.{0}} {L : LB X} (hL : L.IsLB) (i : T ⟶ X) : (pullC L i).IsLB where
  cover := by
    refine top_le_iff.1 fun v _ => ?_
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hL.cover.ge (Set.mem_univ (i v)))
    exact Opens.mem_iSup.2 ⟨j, hj⟩
  g_self := by
    intro (j : L.ι)
    change res _ (pl i _ (L.g j j)) = 1
    rw [res_pl, ← pl_res i (fun _ hv => hv) (le_inf le_rfl le_rfl : L.U j ≤ L.U j ⊓ L.U j), hL.g_self, map_one]
  cocycle := by
    intro (j : L.ι) (k : L.ι) (l : L.ι)
    change res _ (pl i _ (L.g j k)) * res _ (pl i _ (L.g k l)) = res _ (pl i _ (L.g j l))
    have e : i ⁻¹ᵁ L.U j ⊓ i ⁻¹ᵁ L.U k ⊓ i ⁻¹ᵁ L.U l ≤ i ⁻¹ᵁ (L.U j ⊓ L.U k ⊓ L.U l) := fun _ hv => hv
    rw [res_pl, res_pl, res_pl, ← pl_res i e (inf_le_left : L.U j ⊓ L.U k ⊓ L.U l ≤ L.U j ⊓ L.U k),
      ← pl_res i e (le_inf (inf_le_left.trans inf_le_right) inf_le_right : L.U j ⊓ L.U k ⊓ L.U l ≤ L.U k ⊓ L.U l),
      ← map_mul, hL.cocycle, pl_res]
end GlobalTheory.CompanionTheory.LineCech
