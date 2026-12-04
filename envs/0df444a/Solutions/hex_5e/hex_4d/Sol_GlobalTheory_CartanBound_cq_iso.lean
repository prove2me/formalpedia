-- Prove2me | solution 1 for GlobalTheory.CartanBound.cq_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:45:54.840621+00:00
-- url     : https://prove2.me/submissions/d1f203b0-ee37-4dc0-a1d5-522b7e262200

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
import Theorems.hex_65.hex_f9.Thm_GlobalTheory_CartanBound_star_mulVec_eq
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.CartanBound
open Matrix
namespace GlobalTheory.CartanBound
theorem _root_.solution {n : ℕ} (M θ A : Matrix (Fin n) (Fin n) ℂ) (hA : A.transpose * M * A.map star = M)
    (hθ : A * θ = θ * A) (x : Fin n → ℂ) : cq M θ (A *ᵥ x) = cq M θ x := by
  unfold cq
  congr 1
  have h1 : θ *ᵥ (A *ᵥ x) = A *ᵥ (θ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hθ, ← Matrix.mulVec_mulVec]
  have h2 : ∀ y w : Fin n → ℂ, (A *ᵥ y) ⬝ᵥ M *ᵥ (A.map star *ᵥ w) = y ⬝ᵥ M *ᵥ w := by
    intro y w
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA]
  rw [h1, star_mulVec_eq, h2]
end GlobalTheory.CartanBound
