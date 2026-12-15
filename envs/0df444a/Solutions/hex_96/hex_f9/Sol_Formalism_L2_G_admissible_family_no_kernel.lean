-- Prove2me | solution 1 for Formalism.L2.G.admissible_family_no_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:07.501309+00:00
-- url     : https://prove2.me/submissions/a14f371b-495e-4e8e-9e57-c70f44fec22a

import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_00.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_f7.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Definitions.hex_ee.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrvAndKernelCommutationUpToUnitsOfRests
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_20.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
import Definitions.hex_3c.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
import Definitions.hex_64.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_WittIdentPI
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
import Definitions.hex_bb.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Theorems.hex_4e.hex_0b.Thm_Formalism_L2_G_vKge_zero
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_f6.hex_3a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_stmt6G
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_fd.hex_c6.Thm_Formalism_MainNotions_G_TopChoiceBounds_gluing_statement_holds
import Theorems.hex_f2.hex_33.Thm_Formalism_MainNotions_G_TopChoiceBounds_gluing_statement_of_proof
import Theorems.hex_3a.hex_e4.Thm_Formalism_MainNotions_G_eventually_large_scale_bound
import Theorems.hex_4c.hex_0f.Thm_Formalism_MainNotions_G_eventually_sizes_admitted
import Theorems.hex_27.hex_18.Thm_Formalism_MainNotions_G_saturated_ramified_lattice
import Theorems.hex_19.hex_ac.Thm_Formalism_MainNotions_G_service_statement_of_stability
import Theorems.hex_bd.hex_d4.Thm_Formalism_MainNotions_G_stability_of_trivial_stabilisers
import Theorems.hex_3a.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_TransportedAlt_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h1 : Adm1F Fm) (h2 : Adm2F Fm) (h3 : Adm3F Fm) (h4 : Adm4F Fm) (h5 : Adm5F Fm) (h6 : Adm6F Fm) (h7 : Adm7F Fm)
    (h8 : Adm8F Fm) (h9 : Adm9F Fm)
    (hE : Ev Fm fun x i => TrivialStabiliserFiniteClasses (Fm.D x i)) (hY : Ev Fm fun x i => OperatorsPreserveLattices (Fm.D x i))
    (hLP : Ev Fm fun x i => CornerGLContinuity.OrbitLatticeBounds (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK)
    (hEp : Ev Fm fun x i => CornerGLContinuity.LatticeSandwich (Fm.D x i) (Fm.L x i) (Fm.Gx x i))
    (hd : NPDescF Fm) : AuxBlock8.AdmF Fm Fm.GK Fm.Gx (fun x i => zeroCh (Fm.Gy x i)) ∧
    Ev Fm fun x i => AuxBlock8.unitBoundAtTwistedPlaces (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (zeroCh (Fm.Gy x i)) Fm.GK ∧
      AuxBlock8.admG1 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (zeroCh (Fm.Gy x i)) Fm.GK := by
  have hG1 : Ev Fm fun x i => AuxBlock8.unitBoundAtTwistedPlaces (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (zeroCh (Fm.Gy x i)) Fm.GK ∧
      AuxBlock8.admG1 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (zeroCh (Fm.Gy x i)) Fm.GK := by
    obtain ⟨x0, h⟩ := ((((hE.and hY).and hLP).and hEp).and (eventually_large_scale_bound Fm)).and (Ev.x1 Fm)
    refine ⟨x0, fun x hx i => ?_⟩
    obtain ⟨⟨⟨⟨⟨hE, hY⟩, hLP⟩, hEp⟩, hB⟩, hx1⟩ := h x hx i
    have hU : AuxBlock8.unitBoundAtTwistedPlaces (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (zeroCh (Fm.Gy x i)) Fm.GK := by
      intro _ _ u w hg _ _ _ _ _ _ _
      exact vKge_zero _ hB.1 u w hg _ _
    have hS1 : CornerGLContinuity.ServiceLowerValuation (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (zeroCh (Fm.Gy x i)) Fm.GK := by
      intro _ _ u w hg _ _
      exact vKge_zero _ hB.1 u w hg _ _
    exact ⟨hU, TopChoiceBounds.gluing_statement_of_proof _ _ _ (TopChoiceBounds.gluing_statement_holds Fm.GK (Fm.Gx x i) (zeroCh (Fm.Gy x i))
      ⟨hU, stability_of_trivial_stabilisers hE, service_statement_of_stability _ _ _ (FormalGroupSystem.Pf.stmt6G _ _ _ _ _) hE hY, hLP, hEp,
        saturated_ramified_lattice _ (Fm.ex x hx1 i).cmp (Fm.ex x hx1 i).lat.vram, hB, hS1⟩).1⟩
  have hA : AuxBlock8.AdmF Fm Fm.GK Fm.Gx (fun x i => zeroCh (Fm.Gy x i)) := by
    obtain ⟨C31, hC31, h1⟩ := h1
    obtain ⟨Cm, hCm, h8⟩ := h8
    obtain ⟨Ce, hCe, h9⟩ := h9
    refine ⟨C31, Ce, Cm, hC31, hCe, hCm, fun δ hδ => ?_⟩
    obtain ⟨x0, h⟩ := ((((((((((h1.and h2).and h3).and h4).and (h5 δ hδ)).and h6).and h7).and h8).and h9).and
      hG1).and (eventually_sizes_admitted Fm))
    refine ⟨max x0 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun x hx i => ?_⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, aU, aG⟩, aS⟩ :=
      h x (le_trans (le_max_left _ _) hx) i
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, aU, aG, aS⟩
  exact ⟨hA, hG1⟩
end Formalism.L2.G
