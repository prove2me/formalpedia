-- Prove2me | solution 1 for KKPSpectral.BN.dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:50:57.185732+00:00
-- url     : https://prove2.me/submissions/587d3d3a-a10f-4e0f-98b4-1e82bc373c63

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_74.hex_15.Thm_KKPSpectral_BN_adjMatrix_eq_zero_on_nonedge_pair
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace BN
theorem _root_.solution
    {i j : V} (hij : i ≠ j) (hna : ¬ G.Adj i j) {x : V → ℝ}
    (hx : ∀ v, v ∉ ({i, j} : Finset V) → x v = 0) :
    x ⬝ᵥ G.adjMatrix ℝ *ᵥ x = 0 := by
  rw [dot_mulVec_eq_sum_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : a ∈ ({i, j} : Finset V)
  · by_cases hb : b ∈ ({i, j} : Finset V)
    · rw [adjMatrix_eq_zero_on_nonedge_pair G hij hna hb ha]
      simp
    · simp [hx b hb]
  · simp [hx a ha]
end BN
