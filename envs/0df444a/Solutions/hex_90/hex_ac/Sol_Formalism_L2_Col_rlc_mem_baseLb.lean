-- Prove2me | solution 1 for Formalism.L2.Col.rlc_mem_baseLb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:21:21.113386+00:00
-- url     : https://prove2.me/submissions/9befa8d1-08e8-4aa8-9aac-d1d27f04f481

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (x : Fin n → E) :
    x ∈ baseLb E n ST ↔ ∃ r : Fin n → 𝓞 E, (∀ i, algebraMap (𝓞 E) E (r i) = x i) ∧ ∀ P ∈ ST, r (lastIdx n) ∈ P.asIdeal := by
  classical
  have hok := Deco.base_ok (E := E) (n := n) (ST := ST) (SG := ∅)
  have hf : ∀ (r : Fin n → 𝓞 E), (∀ i, algebraMap (𝓞 E) E (r i) = x i) → ∀ P : ST,
      (Deco.base E n ST (∅ : Finset (Pl E))).f P x = Ideal.Quotient.mk P.1.asIdeal (r (lastIdx n)) := by
    intro r hr P
    have hx : x ∈ stdLat E n := (mem_stdLat x).2 fun i => ⟨r i, hr i⟩
    show (if x ∈ Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal (stdLat E n) then redP P.1 (x (lastIdx n)) else 0) = _
    rw [if_pos (le_locP _ _ hx), ← hr, reduction_coe]
  unfold baseLb
  rw [hok.mem_L]
  constructor
  · rintro ⟨hx, h0⟩
    choose r hr using (mem_stdLat x).1 hx
    refine ⟨r, hr, fun P hP => ?_⟩
    have := h0 ⟨P, hP⟩
    rw [hf r hr] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · rintro ⟨r, hr, h0⟩
    refine ⟨(mem_stdLat x).2 fun i => ⟨r i, hr i⟩, fun P => ?_⟩
    rw [hf r hr]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h0 P.1 P.2)
end Formalism.L2.Col
