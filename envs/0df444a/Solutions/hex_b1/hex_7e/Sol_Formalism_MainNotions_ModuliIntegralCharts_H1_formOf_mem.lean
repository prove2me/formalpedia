-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.formOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:26:50.546355+00:00
-- url     : https://prove2.me/submissions/8f2b524e-6ac6-4b58-832a-256b062e43c3

import Mathlib
import Definitions.hex_c5.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSt
import Definitions.hex_d4.hex_75.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCTie
import Theorems.hex_18.hex_6f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_evB_coordT
import Theorems.hex_6d.hex_f3.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_mem_annS
import Theorems.hex_cc.hex_6e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_formOf_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField Formalism.MainNotions.ModuliIntegralCharts
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ Y)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (cj : E → E) (f : ((ι × ι → ℤ) ⧸ annS b cj) →ₗ[ℤ] ℤ) :
    formOf b (f ∘ₗ (annS b cj).mkQ) ∈ SymB cj Y := by
  have key : ∀ x y x' y' : Y, (∀ β : SymB cj Y, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) x y =
      (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) x' y') →
      formOf b (f ∘ₗ (annS b cj).mkQ) x y = formOf b (f ∘ₗ (annS b cj).mkQ) x' y' := by
    intro x y x' y' h
    rw [formOf_apply, formOf_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    congr 2
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_annS]
    intro β
    rw [map_sub, evB_coordT, evB_coordT, h β, sub_self]
  have mem : ∀ β : SymB cj Y, (∀ a d : Y, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a d = (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) d a) ∧
      ∀ (c c' : 𝓞 E), (c' : E) = cj c → ∀ (a d : Y),
        (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (c • a) d = (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a (c' • d) := fun β => β.2
  refine ⟨fun a d => key a d d a fun β => (mem β).1 a d,
    fun c c' hc a d => key _ _ _ _ fun β => (mem β).2 c c' hc a d⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1
