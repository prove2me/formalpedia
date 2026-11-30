-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.DegFormula.deg_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:41.772476+00:00
-- url     : https://prove2.me/submissions/6838a726-0ada-49ff-9d71-209ed9a27192

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
import Theorems.hex_6b.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Crv_DegFormula_finite_det
import Theorems.hex_6d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_deg_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegFormula
namespace GlobalTheory.CompanionTheory.Ar.Crv.DegFormula
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (L : C.I → AddSubgroup V) (n : ℕ)
    (b₀ : Module.Basis (Fin n) K V) (b : C.I → Module.Basis (Fin n) K V), IsBun C L →
    (∀ i, IsLatOf C i (b i) (L i)) → {i | C.v i (b₀.det (b i)) ≠ 1}.Finite ∧
      deg C L = ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i (b₀.det (b i))) := by
  intro K _ C V _ _ _ L n b₀ b hL h
  have hn : n = Module.finrank K V := by
    simpa using (Module.finrank_eq_card_basis b₀).symm
  subst hn
  have hf := finite_det C b₀ b hL h
  refine ⟨hf, ?_⟩
  rw [Inhab.deg_eq C b h]
  have hx : (Module.finBasis K V).det b₀ ≠ 0 := ((Module.finBasis K V).isUnit_det b₀).ne_zero
  have key : ∀ i, (C.w i : ℤ) * WithZero.log (C.v i ((Module.finBasis K V).det (b i))) =
      (C.w i : ℤ) * WithZero.log (C.v i ((Module.finBasis K V).det b₀)) +
        (C.w i : ℤ) * WithZero.log (C.v i (b₀.det (b i))) := by
    intro i
    rw [← Module.Basis.det_mul_det _ b₀, map_mul,
      WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx)
        ((Valuation.ne_zero_iff _).2 (b₀.isUnit_det (b i)).ne_zero), mul_add]
  simp only [key]
  rw [finsum_add_distrib ((C.fin _ hx).subset fun i hi h1 => hi (by simp [h1]))
    (hf.subset fun i hi h1 => hi (by simp [h1])), C.prod _ hx, zero_add]
end GlobalTheory.CompanionTheory.Ar.Crv.DegFormula
