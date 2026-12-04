-- Prove2me | solution 1 for PositivityTheory.RgJS.RankinSelbergUnitary.val_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:33:56.454942+00:00
-- url     : https://prove2.me/submissions/cdf04e5d-5667-4e0f-8b41-b4f283505940

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_a2.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_ConjugateAnalyticity_RankinSelbergUnitaryOfPole

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RankinSelbergUnitary
namespace PositivityTheory.RgJS.RankinSelbergUnitary
theorem _root_.solution {E : Type} [Field E] [NumberField E] {S : Finset (HeightOneSpectrum (𝓞 E))} (χ : HChar E) (τ : ℝ)
    (h : ∀ w, ((χ.val w : ℂˣ) : ℂ) = (Ideal.absNorm w.asIdeal : ℂ) ^ (-((τ : ℂ) * Complex.I))) (w : Off E S) :
    (((χ⁻¹).val w.1 : ℂˣ) : ℂ) = (nq w : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  rw [HChar.val_inv, Units.val_inv_eq_inv_val, h, Complex.cpow_neg, inv_inv]
  rfl
end PositivityTheory.RgJS.RankinSelbergUnitary
