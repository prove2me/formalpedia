-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.dimDeg_eq_of_cutBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:26.203619+00:00
-- url     : https://prove2.me/submissions/bebdf649-c316-4b96-a453-43039fc917a4

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution {K : Type} [Field K] {I : Ideal (MvPolynomial σ K)} {Q : Polynomial ℚ} {d : ℕ}
    {p : Hh → σ → K} (h : CutBy I Q d p) {e : ℕ} (he : e ≥ d) :
    (dimDeg (vanIdeal d p) e : ℚ) = Q.eval (e : ℚ) := by
  have : homogeneousSubmodule σ K e ⊓ (vanIdeal d p).restrictScalars K =
      homogeneousSubmodule σ K e ⊓ I.restrictScalars K := by
    ext F
    exact and_congr_right fun hF => ((h e he).2 F hF).symm
  rw [← (h e he).1, dimDeg, dimDeg, this]
end GlobalTheory.ZM.FormsFamily
