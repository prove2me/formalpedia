-- Prove2me | solution 1 for Formalism.MainNotions.G.family_sizes_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:01:27.267136+00:00
-- url     : https://prove2.me/submissions/f8bec430-9a76-48db-8342-db51055eb8ce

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
import Theorems.hex_eb.hex_28.Thm_Formalism_MainNotions_G_sc_delta1_pos
import Theorems.hex_3f.hex_35.Thm_Formalism_MainNotions_G_log_cube_le
import Theorems.hex_8b.hex_db.Thm_Formalism_MainNotions_G_sizes_bound_of_log_estimates
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_cd.hex_f1.Thm_Formalism_MainNotions_G_GLWeightTheory_sizes_bound_of_log_estimates
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7e.hex_6d.Thm_Formalism_MainNotions_G_TopChoiceBounds_master_orbit_sizes_hold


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
open Formalism.BasicNotions
namespace Formalism.MainNotions.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hLa : 0 < Fm.GK.La) : Adm5F Fm := by
  intro δ hδ
  obtain ⟨i0⟩ := Fm.Ix_zero
  have heps : 0 < eps := by
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨Ce, hCe, hC⟩ := (TopChoiceBounds.master_orbit_sizes_hold (Fm.D 0 i0)).1 (⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1) (2 + 8 * eps)
    (by omega) (by linarith)
  obtain ⟨x0, hx0⟩ := log_cube_le (2 * Fm.GK.La * Ce ^ 2 + 38 * Ce + 1 / Fm.GK.La) δ hδ
  refine ⟨max (max (Fm.x1 + 1) 3) x0, fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    linarith
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx := Fm.L_x x i hx1
  have hee := Fm.L_eps x i
  have hd0 : 0 < (Fm.L x i).sc.delta1 := sc_delta1_pos _
  have hd1 : (Fm.L x i).sc.delta1 ≤ 1 := by
    unfold Scale.delta1
    apply Real.rpow_le_one_of_one_le_of_nonpos (Fm.L x i).sc.one_lt_alt.le
    have := (Fm.L x i).sc.eps_pos
    linarith
  have hr : rG (Fm.L x i).sc = ⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1 := by
    unfold rG KG hG
    rw [hee]
  have hh : hG (Fm.L x i).sc = 2 + 8 * eps := by
    unfold hG
    rw [hee]
  obtain ⟨hGb, hNb, _⟩ := hC (Fm.L x i).sc.delta1 (Fm.L x i).sc.x hd0 hd1 (by rw [hxx]; exact hx3)
  rw [← hr, ← hh] at hGb hNb
  refine sizes_bound_of_log_estimates Fm.GK δ Ce hLa hCe (by rw [hxx]; exact hx3) hGb hNb ?_ (by rw [hxx]; exact hx0 x (le_trans (le_max_right _ _) hx))
  have hk := (Fm.sizes x hx1 i).2.2.1.2
  refine le_trans hk (Real.rpow_le_rpow_of_exponent_le (Fm.L x i).sc.one_lt_alt.le ?_)
  have := (Fm.L x i).sc.eps_lt
  have h0 := (Fm.L x i).sc.eps_pos
  unfold szTh
  linarith
end Formalism.MainNotions.G
