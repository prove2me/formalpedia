-- Prove2me | solution 1 for GlobalTheory.SWLink.trA_inner_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:15.698069+00:00
-- url     : https://prove2.me/submissions/27ab1d1a-8196-44e9-8f30-70ce6abeb846

import Mathlib
import Definitions.hex_55.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicStd_5290b2009c8cdb6e
import Definitions.hex_22.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicWitt_981ed1485b636a38
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Theorems.hex_ce.hex_45.Thm_GlobalTheory_SWLink_trA_cA
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_3b.hex_31.Thm_GlobalTheory_BadShare_Basic_adj_adj
import Theorems.hex_bb.hex_d6.Thm_GlobalTheory_CartanTrace_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_8e.hex_30.Thm_GlobalTheory_Ker_ONBasis_adj_mul
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_fd.hex_79.Thm_GlobalTheory_MixModel_trace_adj
import Theorems.hex_69.hex_97.Thm_GlobalTheory_RatEqui_adj_mul
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_RatRow_adj_adj
import Theorems.hex_4d.hex_e1.Thm_GlobalTheory_SplitOnto_adj_adj
import Theorems.hex_d6.hex_5c.Thm_GlobalTheory_SplitOnto_adj_mul
import Theorems.hex_8e.hex_c8.Thm_GlobalTheory_UnitarySplit_adj_adj
import Theorems.hex_29.hex_e6.Thm_GlobalTheory_UnitarySplit_adj_mul
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_mul



set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWLink
variable {D : D7} {m n : ℕ}
variable {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E} {T : GL (Fin (n + n)) D.host.E} {κ : UD D J₂ ≃* StdUnn.G D n}
variable {J : Matrix (Fin n) (Fin n) D.host.E}
namespace GlobalTheory.SWLink
theorem _root_.solution (V : HSp D) (x y : Mx D V.rank n) :
    StdUnn.trA (Matrix.trace (StdUnn.inner V x y)) = StdUnn.trA (Matrix.trace (StdUnn.inner V y x)) := by
  rw [← trA_cA, ← trace_adj, StdUnn.inner, StdUnn.inner, adj_mul, adj_mul, adj_adj, adj_gA, Matrix.mul_assoc]
end GlobalTheory.SWLink
