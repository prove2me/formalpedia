-- Prove2me | solution 1 for Auto.aux_reductionGamma_scales_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:56:46.83025+00:00
-- url     : https://prove2.me/submissions/31340f51-ce62-4842-9129-faebec09a5a0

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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    (aux_reductionGamma hn D h w b hb m).scales (Fin.last 1) =
      aux_reductionSigmaScalePair D h := by
  unfold aux_reductionGamma
  change Fin.lastCases (n := 1) (motive := fun _ : Fin 2 => SequencePair)
    (aux_reductionSigmaScalePair D h)
    (fun _ : Fin 1 => gaussianExpansionPair (w.bracket.scales b) m) (Fin.last 1) = _
  rw [Fin.lastCases_last]
end Auto
