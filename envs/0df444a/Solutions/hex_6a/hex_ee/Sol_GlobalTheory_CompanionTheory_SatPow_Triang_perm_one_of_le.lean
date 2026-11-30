-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.Triang.perm_one_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:01:33.97379+00:00
-- url     : https://prove2.me/submissions/ffcdd4dd-a41e-48be-9a2c-e9a57f891a71

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_9a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IwahoriEntryBound
import Definitions.hex_3c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
import Theorems.hex_61.hex_fd.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_perm_sum_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.Triang
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SatPow.Triang
theorem _root_.solution (ξ : Equiv.Perm (Fin n)) (h : ∀ a, a ≤ ξ a) : ξ = 1 := by
  refine Equiv.ext fun a => Fin.ext ?_
  have h2 : -(((ξ a).val : ℕ) : ℤ) = -((a.val : ℕ) : ℤ) :=
    perm_sum_eq ξ (fun x : Fin n => -((x.val : ℕ) : ℤ)) (fun x => by
      have : x.val ≤ (ξ x).val := h x
      show -(((ξ x).val : ℕ) : ℤ) ≤ -((x.val : ℕ) : ℤ)
      omega) a
  show (ξ a).val = a.val
  omega
end GlobalTheory.CompanionTheory.SatPow.Triang
