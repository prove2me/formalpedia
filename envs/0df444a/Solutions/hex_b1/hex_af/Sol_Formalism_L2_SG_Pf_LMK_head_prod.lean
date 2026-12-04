-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.head_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:54:52.960945+00:00
-- url     : https://prove2.me/submissions/b5994948-3938-4b09-9100-eef99dfe891c

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_1b.hex_1d.Thm_Formalism_L2_SG_Pf_LMK_etaW_of
import Theorems.hex_92.hex_08.Thm_Formalism_L2_SG_Pf_LMK_gd_place
import Theorems.hex_df.hex_5c.Thm_Formalism_L2_SG_Pf_LMK_modPt_low
import Theorems.hex_2c.hex_4c.Thm_Formalism_L2_SG_Pf_LMK_det_modPt
import Theorems.hex_7a.hex_46.Thm_Formalism_L2_SG_Pf_LMK_pf_det
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_e9.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_modK_unitR
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_6f.hex_40.Thm_Formalism_L2_SG_Pf_LocModel_det_mem_of
import Theorems.hex_47.hex_0b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_det_eq
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution (hMN : ModNorm D) {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p) (T T' : ℕ) {m : ℕ}
    (hm : m ≤ D.R.rS) (w : Point D.host.E m) (P0 : Finset (PlF D)) {X : Finset D.host.E} (hX : scal w ⊆ X)
    (hP0 : ∀ p, p ∉ P0 → Gd δ M p X) :
    ∏ p ∈ P0, A5.cSize (M p).R (etaW δ T T' p w) = blkNr D 1 w.1 := by
  obtain ⟨-, -, hp⟩ := pf_det hMN hA T T' 1 w.1 (by rw [w.2.2]; omega) w.2.1
  have key : ∀ p, A5.cSize (M p).R (etaW δ T T' p w) =
      (A5.modK (M p).R (PI.SupportDatumW.blkDet (mapBlocks (blkTop δ T T' p) 1 w.1)))⁻¹ := by
    intro p
    obtain ⟨a, ha⟩ := modPt_low T T' p (hA p).2.1 hm w
    rw [etaW_of ha, A5.cSize, ← Formalism.MainNotions.LocalModelPeriodLattices.det_eq, det_modPt w a ha]
  have hsub : (Function.mulSupport fun p =>
      (A5.modK (M p).R (PI.SupportDatumW.blkDet (mapBlocks (blkTop δ T T' p) 1 w.1)))⁻¹) ⊆ (P0 : Set (PlF D)) := by
    intro p hp
    by_contra hpP
    apply hp
    have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK (M p) (hA p).1
    obtain ⟨-, a, ha, hG⟩ := gd_place hA T T' (hP0 p hpP) w hX
    show (A5.modK _ _)⁻¹ = 1
    rw [← det_modPt w a ha]
    obtain ⟨hent, v, hv, hdv⟩ := hG
    rw [Formalism.FourierDecayAlt.P.OrbitalIntegralReduction.modK_unitR (LocModel.det_mem_of _ _ hent) hv hdv, inv_one]
  rw [Finset.prod_congr rfl (fun p _ => key p), ← finprod_eq_prod_of_mulSupport_subset _ hsub,
    finprod_inv_distrib, hp, inv_inv]
end Formalism.L2.SG.Pf.LMK
