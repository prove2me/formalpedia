-- Prove2me | solution 1 for UnitaryProducts.PaperProof.jump_increment_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:17.734917+00:00
-- url     : https://prove2.me/submissions/c6944165-2ba4-4c79-9947-ac81e2b8900c

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd : ℝ → E}
    (hd : ∀ s ∈ J, HasDerivWithinAt H (Hd s) J s)
    (hc : ContinuousOn Hd J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    H b - H a = ∫ s in a..b, Hd s := by
  have hsub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((HasDerivWithinAt.continuousOn hd).mono hsub) _ ((hc.mono hsub).intervalIntegrable_of_Icc hab)
  intro s hs
  exact (hd s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
    (Icc_mem_nhds (ha.1.trans_lt hs.1) (hs.2.trans_le hb.2))
end UnitaryProducts.PaperProof
