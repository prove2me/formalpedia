-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.chi_borel_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:58:10.229191+00:00
-- url     : https://prove2.me/submissions/60f3a148-bf19-4882-9d33-9d0ac3f3a1a4

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Theorems.hex_77.hex_4b.Thm_Formalism_UG_P_fIwasawa_chi_mul
import Theorems.hex_61.hex_d8.Thm_Formalism_UG_P_spherical_upper_iff
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.CompanionTheory.SwapRoot
theorem _root_.solution (hq : (q : ℂ) ≠ 0) (χ : Fin (n / 2) → ℂˣ) (b c : GU σ n) (hb : IsBorelU b) (hc : IsBorelU c) :
    chiDeltaU q (fun k => (χ k : ℂ)) (b * c) = chiDeltaU q (fun k => (χ k : ℂ)) b * chiDeltaU q (fun k => (χ k : ℂ)) c :=
  P.fIwasawa_chi_mul σ q _ (fun i => (χ i).ne_zero) hq b c ((P.spherical_upper_iff _).1 hb) ((P.spherical_upper_iff _).1 hc)
end GlobalTheory.CompanionTheory.SwapRoot
