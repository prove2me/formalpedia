-- Prove2me | solution 1 for SquareStatements.Sing.c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:16:27.052174+00:00
-- url     : https://prove2.me/submissions/48030061-7b36-416f-aee0-fa61687dc626

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_a2.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingRegularPushStatement
import Definitions.hex_e5.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingCoordsReindexedStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_37.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsValueAtValAtOfRegAt
import Theorems.hex_9d.hex_30.Thm_SquareStatements_Sing_isValueAt_valAt_of_regAt
import Theorems.hex_3d.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Chg_mem_abLocus_iff
import Theorems.hex_54.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_PB_BasesOver_refl
import Theorems.hex_07.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_PB_HodgeOver_refl
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_complex_points_iff_centres
import Theorems.hex_53.hex_e1.Thm_GlobalTheory_T_dominating_coords_reindexed
import Theorems.hex_31.hex_66.Thm_GlobalTheory_T_dominating_regular_push
import Theorems.hex_05.hex_8b.Thm_GlobalTheory_T_valAt_iff_value_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SquareStatements SquareStatements.Sing
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree (valAt IsValueAt)
namespace SquareStatements.Sing
theorem _root_.solution : C0 := by
  intro E _ _ _ H D l Xo c Y S K _ ι _ Φ _ y M 𝔐 𝔐' pr j z w hO hw
  obtain ⟨hd, hf, -, -, -⟩ := hO
  obtain ⟨-, -, hval⟩ := GlobalTheory.T.dominating_regular_push 𝔐'.X 𝔐.X Φ M.Ω 𝔐'.ξ 𝔐.ξ pr (algebraMap M.Ω Φ) hd 𝔐'.tie.gen
  have hval' : ∀ (a : M.Ω) (r : ℂ), ValAt 𝔐.ξ (z ≫ pr) a r → ValAt 𝔐'.ξ z (algebraMap M.Ω Φ a) r :=
    fun a r => hval z a r (𝔐'.all _)
  have hco : CoordsAt 𝔐.ξ M.x (z ≫ pr) (basePart M.blk w) :=
    GlobalTheory.T.dominating_coords_reindexed 𝔐'.X 𝔐.X Φ M.Ω 𝔐'.ξ 𝔐.ξ pr (algebraMap M.Ω Φ) (NonPluckerBlocks M.blk) K (baseIdx ι M.blk) ι M.x y
      Subtype.val (fun _ => Equiv.refl _) hd 𝔐.tie 𝔐'.all (fun k a => M.y_base ⟨k, a⟩)
      (fun z' a r h' => hval z' a r (𝔐'.all _) h') z w hw
  refine ⟨hco, GlobalTheory.CompanionTheory.Ar.Chg.mem_abLocus_iff 𝔐 𝔐' pr hf (centre z), hval', fun s hs => hval' _ _ ?_⟩
  have hm : basePart M.blk w ∈ mcPts (mCoordIdeal M.x) :=
    (GlobalTheory.T.complex_points_iff_centres 𝔐.X M.Ω 𝔐.ξ (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.x 𝔐.tie _).2 ⟨z ≫ pr, 𝔐.all _, hco⟩
  exact (GlobalTheory.T.valAt_iff_value_at 𝔐.X M.Ω 𝔐.ξ (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.x 𝔐.tie (z ≫ pr) _ (𝔐.all _) hco s _).2
    (isValueAt_valAt_of_regAt hm hs)
end SquareStatements.Sing
