-- Prove2me | solution 1 for GlobalTheory.SplitCoord.GramAt.x_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:45.9037+00:00
-- url     : https://prove2.me/submissions/5cef2310-c714-440e-a4a3-76414cd973a7

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisGramLocalForm
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_SplitCoord_GramAt_form_swap
import Theorems.hex_bc.hex_da.Thm_GlobalTheory_SplitCoord_GramAt_gram_middle_x_eq_zero
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GramAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {n m : ℕ} {W : Spc F E n} {W₁ : Spc F E m}
  {H : Plane E n m} {i₀ i₁ : ℕ} (hH : H.IsAdapted σ B W W₁ i₀ i₁) (hJ : ∀ i j, σ (W.J j i) = -W.J i j)
include hH
include hσ hJ
namespace GlobalTheory.SplitCoord.GramAt
theorem _root_.solution (j : Fin m) : form σ W.J H.x (fun r => H.ι r j) = 0 := by
  rw [form_swap σ hσ W.J hJ, gram_middle_x_eq_zero hH j, map_zero, neg_zero]
end GlobalTheory.SplitCoord.GramAt
