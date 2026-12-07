-- Prove2me | solution 1 for GlobalTheory.GoodPlaceUnr.isUnramAt_of_unrAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:18.34413+00:00
-- url     : https://prove2.me/submissions/740dedb9-3c95-41f3-aba6-32c08c40ce60

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_64.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalCharactersGood
import Theorems.hex_6d.hex_a0.Thm_GlobalTheory_GoodPlaceUnr_valuation_eq_one_iff
import Theorems.hex_f4.hex_57.Thm_GlobalTheory_LocGL_valuation_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodPlaceUnr
namespace GlobalTheory.GoodPlaceUnr
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {χ : (AF F ⊗[F] E)ˣ →* Circle} {w : HeightOneSpectrum (𝓞 E)} (h : GlobalTheory.LFun.UnrAt χ w) :
    IsUnramAt w (GlobalTheory.LFun.locChar χ w) := by
  intro x hx
  exact h x ((valuation_eq_one_iff w (x : w.adicCompletion E)).1 hx)
end GlobalTheory.GoodPlaceUnr
