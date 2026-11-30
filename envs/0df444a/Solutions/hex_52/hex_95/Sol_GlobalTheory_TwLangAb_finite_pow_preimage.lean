-- Prove2me | solution 1 for GlobalTheory.TwLangAb.finite_pow_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:48:29.500013+00:00
-- url     : https://prove2.me/submissions/aa155b00-713f-4650-b98c-3ce490429702

import Mathlib
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition
import Theorems.hex_63.hex_9a.Thm_GlobalTheory_TwLangAb_finite_nsmul_preimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwLangAb
namespace GlobalTheory.TwLangAb
theorem _root_.solution {Q : Type*} [CommGroup Q] [Group.FG Q] (r : ℕ) (hr : 0 < r)
    (T : Set Q) (hT : T.Finite) : {x : Q | x ^ r ∈ T}.Finite := by
  haveI : AddGroup.FG (Additive Q) := inferInstance
  haveI : Module.Finite ℤ (Additive Q) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have h := finite_nsmul_preimage (A := Additive Q) r hr (Additive.toMul ⁻¹' T)
    (hT.preimage Additive.toMul.injective.injOn)
  refine (h.preimage (f := Additive.ofMul) Additive.ofMul.injective.injOn).subset ?_
  intro x hx
  simpa using hx
end GlobalTheory.TwLangAb
