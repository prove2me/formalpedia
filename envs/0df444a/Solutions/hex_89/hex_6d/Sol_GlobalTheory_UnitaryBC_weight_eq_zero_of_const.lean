-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.weight_eq_zero_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:32:07.634729+00:00
-- url     : https://prove2.me/submissions/50a3120e-2c73-4d75-8c45-c4c63e5e3e78

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_9b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotHasParamOfSubsingleton
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Theorems.hex_47.hex_6f.Thm_GlobalTheory_UnitaryBC_exists_embU_one
import Theorems.hex_a8.hex_60.Thm_GlobalTheory_Branching_RankTwo_small_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.UnitaryBC
theorem _root_.solution (τ : E →+* ℂ) (lam : DomWeight 1)
    (h : HasWeightAt (Submodule.span ℂ {(fun _ => 1 : UA E 1 → ℂ)}) τ lam) : lam.w 0 = 0 := by
  obtain ⟨-, f, h0, h1, h2⟩ := h
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h0
  by_contra hl
  have hl' : (lam.w 0 : ℂ) ≠ 0 := by exact_mod_cast hl
  obtain ⟨x, hx, e⟩ := exists_embU_one τ _ (Complex.norm_exp_ofReal_mul_I (Real.pi / lam.w 0))
  have h3 := h2 ⟨x, hx⟩ v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h1 v)
  have h4 : RU E 1 x (f v) = f v := by rw [← hc]; rfl
  rw [GlobalTheory.Branching.RankTwo.small_act, map_smul] at h3
  change (cEmb τ x 0 0) ^ lam.w 0 • f v = RU E 1 x (f v) at h3
  rw [e, h4, ← Complex.exp_int_mul, show (lam.w 0 : ℂ) * (((Real.pi / lam.w 0 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by
    push_cast; field_simp, Complex.exp_pi_mul_I] at h3
  have h5 : (2 : ℂ) • f v = 0 := by linear_combination (norm := module) -h3
  exact hv ((smul_eq_zero.1 h5).resolve_left two_ne_zero)
end GlobalTheory.UnitaryBC
