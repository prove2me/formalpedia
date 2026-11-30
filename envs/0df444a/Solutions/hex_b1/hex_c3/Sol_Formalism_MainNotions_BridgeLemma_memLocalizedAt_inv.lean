-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.memLocalizedAt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:47:36.509058+00:00
-- url     : https://prove2.me/submissions/bd5371e4-493a-4b81-a0b6-6b9adf89c156

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_87.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_exists_common
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
omit H
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p : HeightOneSpectrum (𝓞 F)) (I : FractionalIdeal (𝓞 E)⁰ E) (hI : I ≠ 0) (c : E)
    (h : ∀ x ∈ I, atP p (1 : FractionalIdeal (𝓞 E)⁰ E) (x * c)) : atP p I⁻¹ c := by
  have hN : IsNoetherian (𝓞 E) (I : Submodule (𝓞 E) E) := FractionalIdeal.isNoetherian I
  obtain ⟨S, hS⟩ : (I : Submodule (𝓞 E) E).FG := (Submodule.fg_top _).1 (hN.noetherian ⊤)
  obtain ⟨a, ha, haS⟩ := exists_common p S c (fun x hx => h x (by
    have : x ∈ (I : Submodule (𝓞 E) E) := by rw [← hS]; exact Submodule.subset_span hx
    exact this))
  refine ⟨a, ha, ?_⟩
  rw [FractionalIdeal.mem_inv_iff hI]
  intro y hy
  have hy' : y ∈ Submodule.span (𝓞 E) (S : Set E) := by rw [hS]; exact hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hyS =>
    have := haS y hyS
    have e : algebraMap F E (a : F) * c * y = algebraMap F E (a : F) * (y * c) := by ring
    rw [e]; exact this
  | zero => rw [mul_zero]; exact ((1 : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).zero_mem
  | add y y' hy1 hy2 ih1 ih2 =>
    rw [mul_add]
    exact ((1 : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).add_mem ih1 ih2
  | smul r y hy1 ih1 =>
    rw [mul_smul_comm]
    exact ((1 : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).smul_mem r ih1
end Formalism.MainNotions.BridgeLemma
