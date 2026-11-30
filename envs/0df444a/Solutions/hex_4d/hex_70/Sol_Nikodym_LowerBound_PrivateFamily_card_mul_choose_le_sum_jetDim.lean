-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.card_mul_choose_le_sum_jetDim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:00:51.055581+00:00
-- url     : https://prove2.me/submissions/bf6983e7-347f-4a9f-82be-21ba20e81688

import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Theorems.hex_c0.hex_2c.Thm_Nikodym_LowerBound_PrivateFamily_card_anchors
import Theorems.hex_c8.hex_12.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_le_pointIdeal_b
import Theorems.hex_fe.hex_c7.Thm_Nikodym_LowerBound_PrivateFamily_mem_anchors


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable {E : Type*} [Fintype E]
open Nikodym.LowerBound.PrivateFamily
omit [Fintype F]
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (H : AlgebraInterface K d) (P : PrivateFamily F d E)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card E * (r + quotDim I - 1).choose (quotDim I) ≤
      ∑ b ∈ P.anchors, jetDim I (liftPt b) r := by
  rw [← P.card_anchors, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun x hx ↦ ?_
  obtain ⟨e, rfl⟩ := P.mem_anchors.mp hx
  exact H.choose_le_jetDim I hI _ ((hIP e).trans (P.lineIdeal_le_pointIdeal_b e)) r hr
end Nikodym.LowerBound.PrivateFamily
