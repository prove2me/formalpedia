-- Prove2me | solution 1 for GlobalTheory.InvTransposeProd.mem_parab_of_revPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:48.114479+00:00
-- url     : https://prove2.me/submissions/43915992-c9ac-4b14-968e-1f63da7c7fba

import Definitions.hex_45.hex_c7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsDataDualGL_f447bb131475bfa6
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_c8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquivStatement
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Theorems.hex_91.hex_97.Thm_GlobalTheory_InvTransposeProd_blk_revPlace
import Theorems.hex_88.hex_9d.Thm_GlobalTheory_TypeTame_invTranspose_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.InvTransposeProd
open Matrix GlobalTheory.TypeTame
open scoped TensorProduct
variable {k : Type} [Field k] {h n : ℕ} {d : Fin h → ℕ}
namespace GlobalTheory.InvTransposeProd
theorem _root_.solution (e : (Σ a, Fin (d a)) ≃ Fin n) {p : GL (Fin n) k}
    (hp : p ∈ parab k (revPlace e)) : invTranspose n p ∈ parab k e := by
  refine mem_parab.2 fun i j hij => ?_
  rw [invTranspose_val, Matrix.transpose_apply]
  refine mem_parab.1 (inv_mem hp) j i ?_
  rw [blk_revPlace e i, blk_revPlace e j] at hij
  exact Fin.rev_lt_rev.1 hij
end GlobalTheory.InvTransposeProd
