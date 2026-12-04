-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.tri_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:50:25.264731+00:00
-- url     : https://prove2.me/submissions/3cc2852f-b331-439c-91c9-fbdcc5d6e48e

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {r k : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (F Δ : Matrix (Fin r) (Fin r) ℂ) (hF : ∀ d a, d < a → F d a = 0) (hF1 : ∀ a, F a a = 1)
    (b a : Fin r) (hΔ : ∀ c d : Fin r, b ≤ c → a ≤ d → (c, d) ≠ (b, a) → Δ c d = 0) :
    (Fᴴ * Δ * F) b a = Δ b a := by
  have hFz : ∀ c, c < b → star (F c b) = 0 := fun c hc => by rw [hF c b hc, star_zero]
  have hrow : ∀ d, a ≤ d → (Fᴴ * Δ) b d = if d = a then Δ b a else 0 := by
    intro d hd
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [conjTranspose_apply, hF1, star_one, one_mul]
      split_ifs with hda
      · rw [hda]
      · exact hΔ b d le_rfl hd (fun h => hda (Prod.ext_iff.1 h).2)
    · intro c _ hcb
      rw [conjTranspose_apply]
      rcases lt_or_gt_of_ne hcb with hlt | hgt
      · rw [hFz c hlt, zero_mul]
      · rw [hΔ c d hgt.le hd (fun h => hcb (Prod.ext_iff.1 h).1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [hrow a le_rfl, if_pos rfl, hF1, mul_one]
  · intro d _ hda
    rcases lt_or_gt_of_ne hda with hlt | hgt
    · rw [hF d a hlt, mul_zero]
    · rw [hrow d hgt.le, if_neg hda, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h
end Formalism.L2.SG.Pf.NcReal.JX
