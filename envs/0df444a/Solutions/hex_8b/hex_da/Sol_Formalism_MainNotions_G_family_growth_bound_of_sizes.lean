-- Prove2me | solution 1 for Formalism.MainNotions.G.family_growth_bound_of_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:37:14.621282+00:00
-- url     : https://prove2.me/submissions/0ce7bebf-ca6e-44b3-b835-cf021a30f01f

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_bd.hex_d4.Thm_Formalism_MainNotions_G_stability_of_trivial_stabilisers
import Theorems.hex_19.hex_ac.Thm_Formalism_MainNotions_G_service_statement_of_stability
import Theorems.hex_27.hex_18.Thm_Formalism_MainNotions_G_saturated_ramified_lattice
import Theorems.hex_3a.hex_e4.Thm_Formalism_MainNotions_G_eventually_large_scale_bound
import Theorems.hex_c0.hex_ab.Thm_Formalism_MainNotions_G_family_sixth_bound_of_nonneg
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_fd.hex_c6.Thm_Formalism_MainNotions_G_TopChoiceBounds_gluing_statement_holds
import Theorems.hex_f2.hex_33.Thm_Formalism_MainNotions_G_TopChoiceBounds_gluing_statement_of_proof
import Theorems.hex_f6.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_sandwich_of_exponent_clause


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hCe : 0 ≤ Fm.cX.Ce) (hf : Fam0 Fm) (h6 : Adm6F Fm) (h7 : Adm7F Fm) :
    FamilyFirstGrowthBound Fm := by
  obtain ⟨Ce, _, h9⟩ := family_sixth_bound_of_nonneg Fm hCe hf
  obtain ⟨x0, h⟩ := ((((((((hf.unitBoundAtTwistedPlaces.and hf.gatE).and hf.p6G).and hf.gatY).and (hf.lpVV h6 h7)).and h9).and
    (eventually_large_scale_bound Fm)).and (Ev.x1 Fm)).and hf.svc1)
  refine ⟨x0, fun x hx i => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hU, hE⟩, hS⟩, hY⟩, hLP⟩, h9⟩, hB⟩, hx1⟩, hS1⟩ := h x hx i
  exact TopChoiceBounds.gluing_statement_of_proof _ _ _ (TopChoiceBounds.gluing_statement_holds Fm.GK (Fm.Gx x i) (Fm.Gy x i)
    ⟨hU, stability_of_trivial_stabilisers hE, service_statement_of_stability _ _ _ hS hE hY, hLP, TopChoiceBounds.sandwich_of_exponent_clause _ Ce (Fm.gatT x i) h9,
      saturated_ramified_lattice _ (Fm.ex x hx1 i).cmp (Fm.ex x hx1 i).lat.vram, hB, hS1⟩).1
end Formalism.MainNotions.G
