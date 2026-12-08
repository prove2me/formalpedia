-- Prove2me | solution 1 for GlobalTheory.SeeSaw.SepProd.prod_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:59:11.357045+00:00
-- url     : https://prove2.me/submissions/6f190a19-8c6e-49f8-b89e-ff4f48cb7bb4

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_fa.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrderedProdLocalPartsSeparatesPlace
import Theorems.hex_61.hex_fa.Thm_GlobalTheory_SeeSaw_SepProd_list_ofFn_prod_eq
import Theorems.hex_46.hex_65.Thm_GlobalTheory_SeeSaw_SepProd_mem_grpOff_of_suppAt
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.SeeSaw.SepProd
namespace GlobalTheory.SeeSaw.SepProd
theorem _root_.solution : ∀ {D : D7} {c : Comm D} {v : VCom c} {n : ℕ} (G : Fin n → GLoc v), GPin G → ∀ (j' : ℕ) (xs : Fin n → GA D (c.V j')), (∀ i, SuppAt (G i).q.e (c.V j') (xs i)) → ∀ (i : Fin n), ∃ y ∈ grpOff (c.V j') (· = (G i).q.v), (List.ofFn xs).prod = xs i * y := by
  intro D c v n G hG j' xs hxs i
  refine ⟨(xs i)⁻¹ * (List.ofFn xs).prod, ?_, by rw [mul_inv_cancel_left]⟩
  have hoff : ∀ i', i' ≠ i → xs i' ∈ grpOff (c.V j') (· = (G i).q.v) := fun i' hi' =>
    mem_grpOff_of_suppAt (G i').q (hxs i') fun e => hi' (hG.inj e)
  rw [grpOff, congGrp, MonoidHom.mem_ker, map_mul, map_inv, map_list_prod, List.map_ofFn,
    list_ofFn_prod_eq (_ ∘ xs) i fun j hj => MonoidHom.mem_ker.1 (hoff j hj), Function.comp_apply, inv_mul_cancel]
end GlobalTheory.SeeSaw.SepProd
