-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LFlatten.Flatten.dominant_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:16:20.48195+00:00
-- url     : https://prove2.me/submissions/c90f0104-5963-4b28-be89-5516a960639d

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten
import Theorems.hex_18.hex_9b.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_det_smul_cols
import Theorems.hex_93.hex_1d.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_span_val_eq_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ac.hex_96.Thm_PositivityTheory_HtPt_Mc_frame_plucker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace PositivityTheory.HtPt.Mb.LFlatten.Flatten
theorem _root_.solution (A : Subring Ω) [IsLocalRing A] (V : Submodule Ω E) {r r' n : ℕ}
    (b₀ : Module.Basis (Fin r) Ω V) (z : Fin n → V) {t : Ω} (ht : t ≠ 0) (b : Fin r' → E)
    (hb : LinearIndependent Ω b) (hV : Submodule.span Ω (Set.range b) = V)
    (hsp : Submodule.span A (Set.range fun k => t • (z k : E)) = Submodule.span A (Set.range b)) :
    ∃ l : Fin r → Fin n, b₀.det (z ∘ l) ≠ 0 ∧ ∀ c : Fin r → Fin n, b₀.det (z ∘ c) / b₀.det (z ∘ l) ∈ A := by
  have hbV : ∀ k, b k ∈ V := fun k => by
    rw [← hV]
    exact Submodule.subset_span ⟨k, rfl⟩
  let bV : Fin r' → V := fun k => ⟨b k, hbV k⟩
  have hliV : LinearIndependent Ω bV := LinearIndependent.of_comp V.subtype hb
  have hspV : Submodule.span Ω (Set.range bV) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    exact hV
  have hrr : r' = r := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hliV hspV.ge)
    have h2 := Module.finrank_eq_card_basis b₀
    rw [h1] at h2
    simpa using h2
  subst hrr
  have hsp' : Submodule.span A (Set.range fun k => t • z k) = Submodule.span A (Set.range bV) :=
    (span_val_eq_iff A V (fun k => t • z k) bV).1 hsp
  obtain ⟨l, hl, hl2⟩ := PositivityTheory.HtPt.Mc.frame_plucker Ω V A r' b₀ (Fin n) (fun k => t • z k) bV hliV hsp'
  have hdet : ∀ c : Fin r' → Fin n, b₀.det ((fun k => t • z k) ∘ c) = t ^ r' * b₀.det (z ∘ c) :=
    fun c => det_smul_cols b₀ t (z ∘ c)
  have htr : t ^ r' ≠ 0 := pow_ne_zero _ ht
  refine ⟨l, ?_, fun c => ?_⟩
  · intro h0
    apply hl
    rw [hdet, h0, mul_zero]
  · have h3 := hl2 c
    rwa [hdet, hdet, mul_div_mul_left _ _ htr] at h3
end PositivityTheory.HtPt.Mb.LFlatten.Flatten
