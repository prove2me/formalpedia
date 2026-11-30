-- Prove2me | solution 1 for P2M_GlobalTheory_ColFilt__Term_ne_1dd560f21f78
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:39.435162+00:00
-- url     : https://prove2.me/submissions/1a8627ff-38bf-4047-aaac-f4b0ef447e78

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}
variable [HasZeroObject C]
namespace GlobalTheory.ColFilt
theorem _root_.solution (L : CochainComplex C ℤ) (p k t : ℤ) (h : p + k = t) (hk : k ≠ 0) : ιTerm L p k t h = 0 :=
  dif_neg hk
end GlobalTheory.ColFilt
