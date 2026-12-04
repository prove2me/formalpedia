-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.stabilizer_fixes_tail_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:48:51.117593+00:00
-- url     : https://prove2.me/submissions/e69cff7e-3d8d-421b-a330-44cd29da3d79

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Theorems.hex_17.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_hcol
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_2e.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hcol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : Formalism.QuantumDeterminants.inWb k r z) {s : PI.Mx k r}
    (hs : s ∈ Formalism.QuantumDeterminants.Sset k r z) (i : Fin (2 * r + k + 1)) (hi : r ≤ i.val) : (s *ᵥ z) i = z i := by
  obtain ⟨h, hh, m, hm, rfl⟩ := hs
  rw [← Matrix.mulVec_mulVec]
  have hv : ∀ l : Fin (2 * r + k + 1), r ≤ l.val → (m *ᵥ z) l = z l := by
    intro l hl
    change (∑ x, m l x * z x) = z l
    rw [Finset.sum_eq_single l]
    · by_cases hlW : l.val ≤ r + k
      · rw [hm.2.2 l l hl hlW hl, if_pos rfl, one_mul]
      · rw [hz l (Or.inr (by omega)), mul_zero]
    · intro x _ hx
      by_cases hxW : r ≤ x.val ∧ x.val ≤ r + k
      · rw [hm.2.2 l x hxW.1 hxW.2 hl, if_neg (fun e => hx e.symm), zero_mul]
      · rw [hz x (by omega), mul_zero]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hz' : (∑ l, h i l * z l) = z i := congrFun hh.2.2 i
  change (∑ l, h i l * (m *ᵥ z) l) = z i
  rw [← hz']
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : r ≤ l.val
  · rw [hv l hl]
  · rw [hcol hh i l (by omega), if_neg (by intro e; rw [e] at hi; omega), zero_mul, zero_mul]
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
