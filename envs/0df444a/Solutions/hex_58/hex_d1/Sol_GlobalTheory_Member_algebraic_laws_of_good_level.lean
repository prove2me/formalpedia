-- Prove2me | solution 1 for GlobalTheory.Member.algebraic_laws_of_good_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:34:42.01313+00:00
-- url     : https://prove2.me/submissions/c12a8e31-1969-460e-89b7-a50ba9c968c8

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_9c.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridgeU
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_74.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFormsDominantWeightFiniteDimensional
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_1d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntAll
import Definitions.hex_ca.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralAlgebraicFramedPointExists
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SChartsAndTransferOfGoodLevel
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemHolSubIff
import Definitions.hex_11.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SupNormDefiniteOnCuspFormsGoodEmbedding
import Definitions.hex_2c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOneStatement
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
import Definitions.hex_08.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AlgebraicLawsModuliSchemeGoodLevel
import Theorems.hex_2e.hex_a4.Thm_Formalism_L2_PjFree_cuspFD_ofPj
import Theorems.hex_4d.hex_9d.Thm_Formalism_L2_PjFree_cuspMul_ofPj
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_0a.hex_b6.Thm_Formalism_L2_PjFree_intAll_iff
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_cc.hex_07.Thm_Formalism_L2_PjFree_regP_ofPj
import Theorems.hex_86.hex_19.Thm_Formalism_L2_PjFree_supDef_ofPj
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_69.hex_be.Thm_GlobalTheory_CuspProduct_cuspMul_holds
import Theorems.hex_4f.hex_c7.Thm_GlobalTheory_Frames_algebraic_laws
import Theorems.hex_84.hex_94.Thm_GlobalTheory_Frames_allTest_of_secBaseChange
import Theorems.hex_86.hex_48.Thm_GlobalTheory_IntegralFrames_intAll
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_45.hex_01.Thm_GlobalTheory_Reg_sCharts_and_transfer_of_good_level
import Theorems.hex_3e.hex_ca.Thm_GlobalTheory_T_compactifiedModuli_partOne
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bf.hex_63.Thm_GlobalTheory_closing_of_abelianSchemeLaws
import Theorems.hex_e5.hex_e0.Thm_GlobalTheory_cuspForms_finiteDimensional_of_isUnf
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_da.hex_51.Thm_GlobalTheory_integralAlgebraicFramedPoint_exists
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_supNorm_definite_on_cusp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member
namespace GlobalTheory.Member
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), 1 ≤ Dw.p + Dw.q → (∀ p : ℕ, p.Prime → l.GoodAt p) → EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) ∧ UnitIndep Xo c ∧ IntFrNe Xo c (algCls Xo c) ∧ IntAll Xo c ∧ AllTest Xo c ∧ ∀ (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r), regular₂ Xo c U ∧ CuspMul Xo c U ∧ ((∀ σ, GoodEmb c σ → IsUnf (U σ)) → CuspFD Xo c U ∧ SupDef Xo c U) := by
  intro E _ _ _ H Dw l Xo c hpq hg
  have hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeSt := GlobalTheory.firstFiveLaws.1.secBaseChange
  have hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt := GlobalTheory.firstFiveLaws.2.1.secTwist
  have hP : PartI := GlobalTheory.T.compactifiedModuli_partOne
  have hA : N1ab := GlobalTheory.Moduli.moduli_scheme_exists
  have hC : N1c := GlobalTheory.closing_of_abelianSchemeLaws
  have h3 := GlobalTheory.Frames.algebraic_laws hS E H Dw l Xo c
  have hR := GlobalTheory.Reg.sCharts_and_transfer_of_good_level hP hA E H Dw l Xo c hpq hg
  refine ⟨h3.2.2.1, h3.2.2.2.2.2.1,
    GlobalTheory.integralAlgebraicFramedPoint_exists hP hA hC hS hT E H Dw l Xo c hpq hg,
    (Formalism.L2.PjFree.intAll_iff Xo c).1 (GlobalTheory.IntegralFrames.intAll hP hA hS hT E H Dw l Xo c hpq hg),
    GlobalTheory.Frames.allTest_of_secBaseChange hS E H Dw l Xo c, fun r U => ⟨?_, ?_, fun hU => ⟨?_, ?_⟩⟩⟩
  · exact (Formalism.L2.PjFree.regP_ofPj U).1 (hR.2.1 r _)
  · exact (Formalism.L2.PjFree.cuspMul_ofPj U).1 (GlobalTheory.CuspProduct.cuspMul_holds E H Dw l Xo c r _)
  · have h0 : GoodEmb c (goodOf c c.F.val.toRingHom) := goodEmb_goodOf c _
    exact (Formalism.L2.PjFree.cuspFD_ofPj U).1
      (GlobalTheory.cuspForms_finiteDimensional_of_isUnf hS E H Dw l Xo c r (fun σ => Formalism.L2.PjFree.Unf.ofPj (U σ)) _ h0
        ((Formalism.L2.PjFree.isUnf_ofPj (U _)).2 (hU _ h0)))
  · exact (Formalism.L2.PjFree.supDef_ofPj U).1
      (GlobalTheory.supNorm_definite_on_cusp E H Dw l Xo c r _ fun σ hσ => (Formalism.L2.PjFree.isUnf_ofPj (U σ)).2 (hU σ hσ))
end GlobalTheory.Member
