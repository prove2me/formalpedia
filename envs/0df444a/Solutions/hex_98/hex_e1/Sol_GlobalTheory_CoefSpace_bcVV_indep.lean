-- Prove2me | solution 1 for GlobalTheory.CoefSpace.bcVV_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:24:08.934188+00:00
-- url     : https://prove2.me/submissions/18781f2e-282d-4f12-8b44-f2f97bd51578

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Theorems.hex_a4.hex_d9.Thm_GlobalTheory_CoefSpace_bcVV_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open scoped ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.CoefSpace
theorem _root_.solution {K : Type} [Field K] (φ : K →+* ℂ) (lam : ι → DomWeight n) :
    LinearIndependent ℂ fun i => bcVV φ lam (bVV K lam i) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (bcVV_span φ lam).ge
    (Module.finrank_eq_card_basis (bVV ℂ lam)).symm
end GlobalTheory.CoefSpace
