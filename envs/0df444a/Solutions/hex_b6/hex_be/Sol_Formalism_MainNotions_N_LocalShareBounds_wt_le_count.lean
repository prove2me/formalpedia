-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.wt_le_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:55.549852+00:00
-- url     : https://prove2.me/submissions/d867db72-4e22-40b4-a353-231179d85136

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution {eV : VecAt D} {CL : ℝ} (hCL : 0 ≤ CL) (hL : lawL D eV CL) (k : Fin 2) (v : D.nd.PlG k)
    (T : Finset (ZMod (D.host.g k))[X]) (hT : ∀ f ∈ T, IsLab D k f ∧ Squarefree f) (B : ℝ)
    (hB : (T.card : ℝ) ≤ B * (D.host.g k : ℝ) ^ D.R.r) :
    ∑ f ∈ T, wtOf D k (eV k v) f ≤ (1 + CL * D.R.r / D.host.g k) * B := by
  have hg : (0 : ℝ) < D.host.g k := by exact_mod_cast (D.host.g_prime k).pos
  have hgr : (0 : ℝ) < (D.host.g k : ℝ) ^ D.R.r := pow_pos hg _
  set U : ℝ := (1 + CL * D.R.r / D.host.g k) / (D.host.g k : ℝ) ^ D.R.r with hU
  have hU0 : 0 ≤ U := by positivity
  have h1 : ∀ f ∈ T, wtOf D k (eV k v) f ≤ U := fun f hf =>
    ((hL k v).2.1 f (hT f hf).1 (hT f hf).2).2
  calc ∑ f ∈ T, wtOf D k (eV k v) f ≤ T.card • U := Finset.sum_le_card_nsmul _ _ _ h1
    _ = (T.card : ℝ) * U := nsmul_eq_mul _ _
    _ ≤ (B * (D.host.g k : ℝ) ^ D.R.r) * U := mul_le_mul_of_nonneg_right hB hU0
    _ = (1 + CL * D.R.r / D.host.g k) * B := by rw [hU]; field_simp
end Formalism.MainNotions.N.LocalShareBounds
