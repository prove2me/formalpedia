-- Prove2me | solution 1 for Auto.positiveTerms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:32.410138+00:00
-- url     : https://prove2.me/submissions/dc38a1fd-37a1-4a46-9f54-64dfa0a39f27

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_f1.hex_a3.Thm_Auto_aux_positiveTermsOutside_memW0
public import Theorems.hex_b9.hex_88.Thm_Auto_aux_positiveTermsOutside_nonneg
public import Theorems.hex_b7.hex_9c.Thm_Auto_aux_sandwichKernel_eq_tensorSquareExtension
public import Theorems.hex_02.hex_d8.Thm_Auto_positivityM_nonnegative


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (X : DoubleSequence γ.k) (_hX : MemDoubleSequence γ.k X)
    (hfactor : ∀ i j, ∃ f : ℝ → ℝ, MemW0 f ∧
      ∀ u v, X i j (u, v) = f u * f v)
    (i : Fin γ.k) (j : ℤ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    0 ≤ prismForm n γ.k γ.one_le_k γ.k_le_n (sandwichKernel γ X i j)
      (fun a z => F a z) := by
  rcases hfactor i j with ⟨f, hf, hfactor⟩
  have hfactor' : X i j = tensorSquare f := by
    funext v
    simpa [tensorSquare] using hfactor v.1 v.2
  rw [aux_sandwichKernel_eq_tensorSquareExtension γ X i j f hfactor']
  exact positivityM_nonnegative n γ.k γ.one_le_k γ.k_le_n i
    (aux_positiveTermsOutside γ i j) (aux_positiveTermsOutside_memW0 γ i j)
    (aux_positiveTermsOutside_nonneg γ i j) f hf F hF
end Auto
