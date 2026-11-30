-- Prove2me | solution 1 for GlobalTheory.EigenSplit.finrank_eigenSub_toModuleEnd_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:53.484862+00:00
-- url     : https://prove2.me/submissions/1dab47fe-bed9-4080-87b1-3a35d001c2d4

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
import Theorems.hex_24.hex_d5.Thm_GlobalTheory_EigenSplit_finrank_eigenSub_toModuleEnd_eq_one_of_isSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
open GlobalTheory
open GlobalTheory.EigenSplit
namespace GlobalTheory.EigenSplit
theorem _root_.solution {E V : Type} [Field E] [NumberField E] [CommRing V]
    [IsDomain V] [ValuationRing V] [CharZero V]
    {ι : Type} [Fintype ι] (σ : ι → 𝓞 E →+* V) (hσ : Function.Injective σ)
    (hc : Fintype.card ι = Module.finrank ℚ E) (i₀ : ι) :
    Module.finrank V (eigenSub (baseChangeAction V
      (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E))) (σ i₀)) = 1 := by
  classical
  exact finrank_eigenSub_toModuleEnd_eq_one_of_isSplitting σ (FractionRing V)
    (isSplitting_fractionRing hσ hc) i₀
end GlobalTheory.EigenSplit
