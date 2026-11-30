-- Prove2me | solution 1 for GlobalTheory.DefPt.Model.mem_locLat_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:03:37.802192+00:00
-- url     : https://prove2.me/submissions/b52dc569-87dd-4fbc-83b6-695f6981b761

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.DefPt.Model
theorem _root_.solution (g : Matrix ι ι K) (x : ι → K) :
    x ∈ locLat (fun _ : HeightOneSpectrum (𝓞 K) => g) ↔ ∀ i, (g *ᵥ x) i ∈ (algebraMap (𝓞 K) K).range :=
  ⟨fun h i => HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun w => h w i,
   fun h w i => by obtain ⟨a, ha⟩ := h i; rw [← ha]; exact w.valuation_le_one a⟩
end GlobalTheory.DefPt.Model
