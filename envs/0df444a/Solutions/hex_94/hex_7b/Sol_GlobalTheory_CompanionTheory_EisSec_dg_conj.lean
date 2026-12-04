-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.dg_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:38.075747+00:00
-- url     : https://prove2.me/submissions/8443348c-0ac1-45f8-a8a3-5e8a0e38add7

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EisSec
theorem _root_.solution (v : Kˣ) (g : GL (ι ⊕ ι) K) (a b : ι ⊕ ι) :
    (((dg ι v)⁻¹ * g * dg ι v : GL (ι ⊕ ι) K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b =
      Sum.elim (fun _ => 1) (fun _ => ((v⁻¹ : Kˣ) : K)) a * (g : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b *
        Sum.elim (fun _ => 1) (fun _ => (v : K)) b := by
  rw [Units.val_mul, Units.val_mul]
  show (Matrix.diagonal (Sum.elim (fun _ => (1 : K)) fun _ => ((v⁻¹ : Kˣ) : K)) *
    (g : Matrix (ι ⊕ ι) (ι ⊕ ι) K) * Matrix.diagonal (Sum.elim (fun _ => (1 : K)) fun _ => (v : K)) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
end GlobalTheory.CompanionTheory.EisSec
