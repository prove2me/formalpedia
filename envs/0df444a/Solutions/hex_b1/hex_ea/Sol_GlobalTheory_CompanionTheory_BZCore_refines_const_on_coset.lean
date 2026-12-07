-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZCore.refines_const_on_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:58.565758+00:00
-- url     : https://prove2.me/submissions/7e4cd5e2-0dcf-46c5-999b-281098d3d2f8

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_00.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeScalingLawsStatement
import Definitions.hex_df.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingLatticeRefinementCardStatement
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenStandardLatticeStabilizerStatement
import Definitions.hex_4c.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrbitGLNearOneStatement
import Definitions.hex_48.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaximumPrincipleLatticeFunctionsStatement
import Definitions.hex_cc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionLatticeIndicatorSumStatement
import Definitions.hex_43.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingTwistedModulus
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_5a.hex_2f.Thm_GlobalTheory_CompanionTheory_BZCore_exists_reps
import Theorems.hex_34.hex_97.Thm_GlobalTheory_CompanionTheory_BZCore_latZ_basis
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.BZCore
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore
namespace GlobalTheory.CompanionTheory.BZCore
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {d : ℕ} (z : GL (Fin d) k) (ϖ : k) (hz : (z : Matrix (Fin d) (Fin d) k) = ϖ • (1 : Matrix (Fin d) (Fin d) k))
    (hϖ : ValuativeRel.valuation k ϖ < 1) (hϖ0 : ϖ ≠ 0) (F : COSub k d → (Fin d → k) → ℂ) (hF : Refines F)
    (s₀ : ℕ) (x : Fin d → k)
    (H : ∀ (r : ℕ) (y : Fin d → k), y - x ∈ (latZ z (s₀ : ℤ)).sub → F (latZ z (r : ℤ)) y = F (latZ z (r : ℤ)) x)
    (y : Fin d → k) (hy : y - x ∈ (latZ z (s₀ : ℤ)).sub) (L : COSub k d) (hL : L.sub ≤ (latZ z (s₀ : ℤ)).sub) :
    F L y = F (latZ z (s₀ : ℤ)) x := by
  classical
  obtain ⟨r, hr⟩ := latZ_basis z ϖ hz hϖ hϖ0 L
  have key : ∀ (M : COSub k d), (latZ z (r : ℤ)).sub ≤ M.sub → M.sub ≤ (latZ z (s₀ : ℤ)).sub →
      ∀ w : Fin d → k, w - x ∈ (latZ z (s₀ : ℤ)).sub → F M w = F (latZ z (r : ℤ)) x := by
    intro M hM hM' w hw
    obtain ⟨S, hS⟩ := exists_reps _ M hM
    have hcard : (S.card : ℂ) ≠ 0 := by
      obtain ⟨s, hs, -⟩ := hS.2 0 M.sub.zero_mem
      exact_mod_cast (Finset.card_pos.2 ⟨s, hs.1⟩).ne'
    have h1 := hF _ M S hM hS w
    have h2 : ∑ s ∈ S, F (latZ z (r : ℤ)) (w + s) = ∑ _s ∈ S, F (latZ z (r : ℤ)) x := by
      refine Finset.sum_congr rfl fun s hs => H r (w + s) ?_
      have e : w + s - x = (w - x) + s := by abel
      rw [e]
      exact AddSubgroup.add_mem _ hw (hM' (hS.1 s hs))
    rw [h2, Finset.sum_const, nsmul_eq_mul] at h1
    exact mul_left_cancel₀ hcard h1
  rw [key L hr hL y hy, key _ (hr.trans hL) le_rfl x (by rw [sub_self]; exact AddSubgroup.zero_mem _)]
end GlobalTheory.CompanionTheory.BZCore
