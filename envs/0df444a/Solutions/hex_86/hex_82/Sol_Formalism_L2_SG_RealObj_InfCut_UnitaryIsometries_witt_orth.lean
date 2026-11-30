-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.witt_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:07:59.058526+00:00
-- url     : https://prove2.me/submissions/9b9bcf08-c46e-4689-b917-cf5235b36e8a

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Theorems.hex_62.hex_52.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_isIsom_one
import Theorems.hex_51.hex_f7.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_isIsom_mul
import Theorems.hex_b5.hex_5a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_step_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution {m : ℕ} (d d' : Fin m → Fin n → ℂ) (hG : ∀ i j, hJ ε (d i) (d j) = hJ ε (d' i) (d' j))
    (horth : ∀ i j, i ≠ j → hJ ε (d i) (d j) = 0) (hnz : ∀ i, hJ ε (d i) (d i) ≠ 0) :
    ∃ g, IsIsom ε g ∧ ∀ i, g *ᵥ d i = d' i := by
  induction m with
  | zero => exact ⟨1, isIsom_one ε, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨g0, hg0, hg0d⟩ := ih (fun i => d (Fin.castSucc i)) (fun i => d' (Fin.castSucc i))
      (fun i j => hG _ _) (fun i j hij => horth _ _ (fun h => hij (Fin.castSucc_injective _ h))) (fun i => hnz _)
    have hxx : hJ ε (g0 *ᵥ d (Fin.last m)) (g0 *ᵥ d (Fin.last m)) =
        hJ ε (d' (Fin.last m)) (d' (Fin.last m)) := by
      rw [hg0 (d (Fin.last m)) (d (Fin.last m)), hG]
    have hx0 : hJ ε (g0 *ᵥ d (Fin.last m)) (g0 *ᵥ d (Fin.last m)) ≠ 0 := by
      rw [hg0 (d (Fin.last m)) (d (Fin.last m))]
      exact hnz _
    obtain ⟨g1, hg1, hg1x, hg1p⟩ := step_exists ε _ _ hxx hx0
    refine ⟨g1 * g0, isIsom_mul ε hg1 hg0, fun i => ?_⟩
    rw [← Matrix.mulVec_mulVec]
    induction i using Fin.lastCases with
    | last => exact hg1x
    | cast i =>
      rw [hg0d i]
      apply hg1p
      · rw [← hg0d i, hg0 (d (Fin.last m)) (d (Fin.castSucc i))]
        exact horth _ _ (Fin.castSucc_lt_last i).ne'
      · rw [← hG (Fin.last m) (Fin.castSucc i)]
        exact horth _ _ (Fin.castSucc_lt_last i).ne'
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
