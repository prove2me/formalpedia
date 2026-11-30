-- Prove2me | solution 1 for GlobalTheory.EtC.TensUniv.eq_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:55.045247+00:00
-- url     : https://prove2.me/submissions/f3ce8f4e-bd0d-40a9-accc-13408c9e35b0

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_EtC_sec_ext_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.TensUniv
theorem _root_.solution {I J K : Cx R} {τ : Pair I J K} (hτ : τ.IsTensor) {w : ℤ} {M : Shv R}
    (c c' : ∀ U : Scheme.{0}, Sec (K.X w) U → Sec M U)
    (hc : ∀ (V U : Scheme.{0}) (g : V ⟶ U) y, Sec.res g (c U y) = c V (Sec.res g y))
    (hc' : ∀ (V U : Scheme.{0}) (g : V ⟶ U) y, Sec.res g (c' U y) = c' V (Sec.res g y))
    (h : ∀ V x, c V (τ.lift V w x) = c' V (τ.lift V w x)) (U : Scheme.{0}) (y : Sec (K.X w) U) :
    c U y = c' U y := by
  refine (sec_ext_glue R M U).1 _ _ (loc_mono U _ _ (hτ.1 U w y) ?_)
  rintro V g ⟨x, hx⟩
  rw [hc, hc', ← hx, h]
end GlobalTheory.EtC.TensUniv
