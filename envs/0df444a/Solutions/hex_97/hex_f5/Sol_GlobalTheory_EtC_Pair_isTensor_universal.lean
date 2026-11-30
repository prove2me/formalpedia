-- Prove2me | solution 1 for GlobalTheory.EtC.Pair.isTensor_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:13:35.270705+00:00
-- url     : https://prove2.me/submissions/8aa8ea17-6b4e-49aa-8ee3-caa855ea75ee

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_EtC_TensUniv_part1
import Theorems.hex_e0.hex_b3.Thm_GlobalTheory_EtC_TensUniv_part3
import Theorems.hex_89.hex_b5.Thm_GlobalTheory_EtC_TensUniv_part2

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
namespace GlobalTheory.EtC.Pair
theorem _root_.solution : ∀ (R : Type) [CommRing R] {I J K : Cx R} (τ : Pair I J K), τ.IsTensor →
    (∀ {I' J' K' : Cx R} (ν : Pair I' J' K') (f : I ⟶ I') (g : J ⟶ J'), ∃! u : K ⟶ K', τ.Compat ν f g u) ∧
    (I.IsStrictlyGE 0 → J.IsStrictlyGE 0 → K.IsStrictlyGE 0) ∧
    ∀ {K' : Cx R} (u : K ⟶ K'), ∃ ν : Pair I J K', τ.Compat ν (𝟙 I) (𝟙 J) u := by
  intro R _ I J K τ hτ
  exact ⟨fun ν f g => GlobalTheory.EtC.TensUniv.part1 τ hτ ν f g, fun hI hJ => GlobalTheory.EtC.TensUniv.part2 τ hτ hI hJ,
    fun u => GlobalTheory.EtC.TensUniv.part3 τ u⟩
end GlobalTheory.EtC.Pair
