-- Prove2me | solution 1 for GlobalTheory.WholeFlag.Glue.Lattice.inv_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:56:06.979952+00:00
-- url     : https://prove2.me/submissions/2b5e43b8-adb3-4a43-8021-9f3df7d0cf3e

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_e9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompareFrames
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.Glue.Lattice
variable {K : Type} [Field K]
namespace GlobalTheory.WholeFlag.Glue.Lattice
theorem _root_.solution (w : AbsoluteValue K ℝ) (O : ValuationSubring K) (hO : ∀ x, x ∈ O ↔ w x ≤ 1) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ r c, w (M r c) ≤ 1) (hd : w M.det = 1) (r c : Fin n) :
    w (M⁻¹ r c) ≤ 1 := by
  let M' : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨M i j, (hO _).2 (hM i j)⟩
  have hM' : O.subtype.mapMatrix M' = M := by
    ext i j
    rfl
  have hadj : M.adjugate r c = (M'.adjugate r c : K) := by
    rw [← hM', ← RingHom.map_adjugate]
    rfl
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀, hd, inv_one, one_mul,
    hadj]
  exact (hO _).1 (M'.adjugate r c).2
end GlobalTheory.WholeFlag.Glue.Lattice
