-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_continuous_ratio_baef0ffa15d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:47:53.953841+00:00
-- url     : https://prove2.me/submissions/474c0c11-51f4-4648-bbd2-5bef7a58ddd9

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_1c.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionImageSup
import Theorems.hex_9d.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_isOpen_blockNonzero_994756b783b3
import Theorems.hex_3c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_lift_blockNonzero_cc647d61fd41
import Theorems.hex_d3.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_ratio_blockPt_eq_7867140b741f
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) {n : ℕ} {f : MRingOver ℂ ι}
    (hf : IsMultiHomog f (blockDeg d.k₀ n)) :
    Continuous fun y => ‖eval (blockPt d y) f‖ / d.A.h (blockPt d y) ^ n := by
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨j, hj⟩ := d.R.A.cover y₀
  set e := d.R.A.chart j with he
  have hL : ContinuousAt (d.R.lift y₀) y₀ := by
    rw [continuousAt_pi]
    intro p
    have ha : AnalyticAt ℂ ((fun y => d.R.lift y₀ y p) ∘ e.symm) (e y₀) :=
      d.R.holo y₀ p j (e y₀) ⟨e.map_source hj, by rw [mem_preimage, e.left_inv hj]; exact d.R.mem_U y₀⟩
    refine (ha.continuousAt.comp (e.continuousAt hj)).congr ?_
    filter_upwards [e.open_source.mem_nhds hj] with y hy
    simp only [Function.comp_apply, e.left_inv hy]
  have hne := lift_blockNonzero d (d.R.mem_U y₀)
  have hh : ContinuousAt d.A.h (d.R.lift y₀ y₀) :=
    d.semipos.1.continuousOn.continuousAt (isOpen_blockNonzero.mem_nhds hne)
  have hcont : ContinuousAt (fun y => ‖eval (d.R.lift y₀ y) f‖ / d.A.h (d.R.lift y₀ y) ^ n) y₀ :=
    (((MvPolynomial.continuous_eval f).continuousAt.comp hL).norm).div ((hh.comp hL).pow n)
      (pow_pos (d.A.pos _ hne) n).ne'
  refine hcont.congr ?_
  filter_upwards [(d.R.isOpen_U y₀).mem_nhds (d.R.mem_U y₀)] with y hy
  exact (ratio_blockPt_eq d hf hy).symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup
