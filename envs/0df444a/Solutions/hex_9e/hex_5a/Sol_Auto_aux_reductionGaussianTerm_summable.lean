-- Prove2me | solution 1 for Auto.aux_reductionGaussianTerm_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:55:06.887147+00:00
-- url     : https://prove2.me/submissions/8071e1c5-4eac-4846-9b29-8f0ba281bf58

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (j : ℤ) (x : RealVector 1 × RealVector 1) :
    Summable (fun N => aux_reductionGaussianTerm D h w N j x) := by
  let c : ℝ := C_increaseDataGaussianExpansion * Real.rpow 2 (-((h : ℝ) / 3))
  let f : (Fin 2 → ℕ) → ℝ := fun m => gaussianExpansionWeight m *
    ∑ b ∈ w.bracket.B,
      twoDimensionalGaussian
        (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
        (w.bracket.orientation b) (x.1 0, x.2 0)
  have hf : Summable f := by
    simpa only [f] using w.series_summable j (x.1 0, x.2 0)
  have hGaussianSum (m : Fin 2 → ℕ) :
      aux_reductionGaussianSum D h w m j x =
        ∑ b ∈ w.bracket.B,
          twoDimensionalGaussian
            (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
            (w.bracket.orientation b) (x.1 0, x.2 0) := rfl
  have henum : Summable (f ∘ aux_reductionFinTwoNatEnum) :=
    aux_reductionFinTwoNatEnum.summable_iff.mpr hf
  have hscaled : Summable (fun N => c * (f ∘ aux_reductionFinTwoNatEnum) N) :=
    henum.mul_left c
  refine hscaled.congr ?_
  intro N
  dsimp only [Function.comp_apply, c, f]
  unfold aux_reductionGaussianTerm
  rw [hGaussianSum]
  ring
end Auto
