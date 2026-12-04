-- Prove2me | solution 1 for Formalism.L2.Col.mtWt_hw_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:59.29291+00:00
-- url     : https://prove2.me/submissions/1a48eb71-69c3-403e-9b12-4d0f3b019f01

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_0f.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_IncludeInjective
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_da.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtDualUniq
import Definitions.hex_47.hex_41.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtHwUnq
import Definitions.hex_18.hex_d1.Def_Formalism_LocalToGlobal_Columns_MtAdWt
import Theorems.hex_e7.hex_96.Thm_Formalism_L2_Col_tenWt_hwAt
import Theorems.hex_30.hex_a5.Thm_Formalism_L2_Col_mtw_hwAt_of_iso
import Theorems.hex_2e.hex_d6.Thm_Formalism_L2_Col_mtWt_isDual
import Theorems.hex_9a.hex_33.Thm_algebraic_weight_dual_unique
import Theorems.hex_4d.hex_c4.Thm_algebraic_weight_highest_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
    (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ')) (lam : ι → DomWeight n) (h : TenIrr emb lam)
    (h' : TenIrr (mtwConj emb) lam) (τ : ι) (a : NG.AlgWt L n) (lam0 : Fin n → ℤ)
    (hd : (mtWt emb lam h).IsDual a) (hw : a.HWAt (emb τ) lam0) : lam0 = (lam τ).w := by
  have hiso : a.Iso (tenWt emb lam h') := algebraic_weight_dual_unique L n _ a _ hd (mtWt_isDual emb lam h h')
  exact algebraic_weight_highest_unique L n _ (emb τ) lam0 (lam τ).w (mtw_hwAt_of_iso hiso hw) (tenWt_hwAt emb hinj hcm lam h' τ)
end Formalism.L2.Col
