-- Prove2me | solution 1 for LevelTowerAlt.mu_frame_norm_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:04:47.78814+00:00
-- url     : https://prove2.me/submissions/2d7846ec-afbf-4ea9-b5fc-dd8b4d08a65b

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
import Definitions.hex_c8.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PWedgeTransition
import Definitions.hex_9a.hex_8f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuFrameNormLine
import Theorems.hex_79.hex_b3.Thm_LevelTowerAlt_MuLocal_normIndep
import Theorems.hex_14.hex_db.Thm_LevelTowerAlt_MuLocal_conjOff
import Theorems.hex_ce.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_logHom_log
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_cb.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_WedgeTransition_proof_0877a58c8fcd
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_17.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_GramAtPosDef_proof_bee482b7bbb2
import Theorems.hex_e6.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameExists_proof_2978fc153088
import Theorems.hex_5f.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_datum_norm_pos_cc052bcecdef
import Theorems.hex_56.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_proof_e3c6c5fc6daf
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (Hd : HodgeData D), (∀ z ∈ mcPts (mCoordIdeal D.y), Nonempty (MuFrameAt Hd z)) ∧ (∀ z ∈ D.Xo, ∀ d : MuFrameAt Hd z, 0 < d.norm ∧ (muLine Hd).h z = d.norm) ∧ LogHom D Hd.aMu (phMu Hd) ∧ ConjOff D (phMu Hd) := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D Hd
  exact ⟨GroundTheory.Heights₂.Heights.NineStatements.MuFrameExists.proof D Hd,
    fun z hz d => ⟨GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq.datum_norm_pos D Hd hz d,
      GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq.proof D Hd (LevelTowerAlt.MuLocal.normIndep D Hd) z hz d⟩,
    SncPiece.logHom_log D (muLine Hd), LevelTowerAlt.MuLocal.conjOff D Hd⟩
end LevelTowerAlt
