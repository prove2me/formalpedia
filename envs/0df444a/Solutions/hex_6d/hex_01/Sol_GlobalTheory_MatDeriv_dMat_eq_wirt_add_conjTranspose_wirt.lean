-- Prove2me | solution 1 for GlobalTheory.MatDeriv.dMat_eq_wirt_add_conjTranspose_wirt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:19:02.133473+00:00
-- url     : https://prove2.me/submissions/ec49a336-7d95-4528-9ddb-67311335591a

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_5c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecomposition
import Theorems.hex_ce.hex_4d.Thm_GlobalTheory_MatDeriv_fderiv_entry_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.MatDeriv
namespace GlobalTheory.MatDeriv
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (H : E → Matrix (Fin m) (Fin m) ℂ) (w : E), (∀ᶠ w' in 𝓝 w, (H w').IsHermitian) → (∀ a b, DifferentiableAt ℝ (fun w' => H w' a b) w) → ∀ ξ : E, dMat H w ξ = wirt H w ξ + (wirt H w ξ)ᴴ := by
  intro E _ _ m H w hH hd ξ
  ext a b
  have h1 := fderiv_entry_conj H w hH b a (hd a b) ξ
  have h2 := fderiv_entry_conj H w hH b a (hd a b) (Complex.I • ξ)
  simp only [wirt, dMat, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, smul_eq_mul, star_mul', star_sub]
  rw [h1, h2]
  simp only [Complex.star_def, map_mul, map_sub, Complex.conj_conj, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring
end GlobalTheory.MatDeriv
