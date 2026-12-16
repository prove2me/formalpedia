-- Prove2me | solution 1 for GlobalTheory.CovTop.cutAt_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:45:25.709251+00:00
-- url     : https://prove2.me/submissions/c0a257c7-b93b-43b0-9752-bfce695a9960

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_09.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedProjectorIdempotentOfGroupAlgebraIdemStatement
import Definitions.hex_e2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedProjectorOrthogonalOfUnitaryActionStatement
import Definitions.hex_6b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSmulTwistedProjectorMemIntegralFormsStatement
import Definitions.hex_41.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupIdempotentCoefficientsStatement
import Definitions.hex_9b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowRepresentationPreservesLatticeStatement
import Definitions.hex_51.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowInnerProductInvariantStatement
import Definitions.hex_01.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGroupOrderBoundStatement
import Definitions.hex_8f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffBoundStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_f7.hex_84.Thm_GlobalTheory_T_card_smul_twistedProjector_mem_integralForms
import Theorems.hex_4d.hex_80.Thm_GlobalTheory_T_group_idempotent_coefficients
import Theorems.hex_97.hex_1a.Thm_GlobalTheory_T_log_group_order_bound
import Theorems.hex_e6.hex_a3.Thm_GlobalTheory_T_row_inner_product_invariant
import Theorems.hex_73.hex_9e.Thm_GlobalTheory_T_row_representation_preserves_lattice
import Theorems.hex_89.hex_da.Thm_GlobalTheory_T_twistedProjector_idempotent_of_groupAlgebra_idem
import Theorems.hex_21.hex_2e.Thm_GlobalTheory_T_twistedProjector_orthogonal_of_unitary_action
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop
open GlobalTheory GlobalTheory.CovTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CovTop
theorem _root_.solution {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D}
    {Kc : Formalism.MainNotions.G.Consts} {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz)
    (hp : p.Rows) (ht : RecTied D L) (i : Fin D.R.m) (PP A : ℝ) (hN : HostNum D L PP A 3) : CutAt p i := by
  obtain ⟨h1, h2, h3, h4⟩ := GlobalTheory.T.group_idempotent_coefficients p hp ht
  have hI := GlobalTheory.T.twistedProjector_idempotent_of_groupAlgebra_idem (p.R.toRealDat.FW i) (fun g => (idemOf p.P.A3.A.X).coeff g) h1
  refine ⟨hI, fun σ x y => ?_, fun x hx => ?_, GlobalTheory.T.log_group_order_bound p hp ht PP A hN⟩
  · exact GlobalTheory.T.twistedProjector_orthogonal_of_unitary_action (p.R.toRealDat.FW i) (fun g => (idemOf p.P.A3.A.X).coeff g) _ hI (GlobalTheory.T.row_inner_product_invariant p hp ht i σ)
      (fun g => h4 _ g) x y
  · exact GlobalTheory.T.card_smul_twistedProjector_mem_integralForms (p.R.toRealDat.FW i) (fun g => (idemOf p.P.A3.A.X).coeff g) h2 h3 (GlobalTheory.T.row_representation_preserves_lattice p hp ht i) _ _ x hx
end GlobalTheory.CovTop
