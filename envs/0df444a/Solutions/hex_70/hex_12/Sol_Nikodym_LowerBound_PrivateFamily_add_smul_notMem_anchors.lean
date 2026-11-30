-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.add_smul_notMem_anchors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:55:15.536295+00:00
-- url     : https://prove2.me/submissions/4c5b2772-56a7-4ec2-9193-0568950d1b09

import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Theorems.hex_7d.hex_e0.Thm_Nikodym_LowerBound_PrivateFamily_comap_b
import Theorems.hex_55.hex_2c.Thm_Nikodym_LowerBound_PrivateFamily_comap_v
import Theorems.hex_fe.hex_c7.Thm_Nikodym_LowerBound_PrivateFamily_mem_anchors
import Theorems.hex_39.hex_f7.Thm_Nikodym_LowerBound_PrivateFamily_restrict_b
import Theorems.hex_24.hex_b7.Thm_Nikodym_LowerBound_PrivateFamily_restrict_v
import Theorems.hex_c4.hex_6c.Thm_Nikodym_LowerBound_gridJetsLinearMap_mk
import Theorems.hex_08.hex_2d.Thm_Nikodym_LowerBound_jetsLinearMap_apply
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_84.hex_0e.Thm_Nikodym_LowerBound_omittedJetsLinearMap_apply
attribute [local simp] Nikodym.LowerBound.PrivateFamily.comap_b
attribute [local simp] Nikodym.LowerBound.PrivateFamily.comap_v
attribute [local simp] Nikodym.LowerBound.PrivateFamily.restrict_b
attribute [local simp] Nikodym.LowerBound.PrivateFamily.restrict_v
attribute [local simp] Nikodym.LowerBound.gridJetsLinearMap_mk
attribute [local simp] Nikodym.LowerBound.jetsLinearMap_apply
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.omittedJetsLinearMap_apply



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable {E : Type*} [Fintype E]
open Nikodym.LowerBound.PrivateFamily
omit [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (P : PrivateFamily F d E) (e : E) {a : F} (ha : a ≠ 0) :
    P.b e + a • P.v e ∉ P.anchors := by
  intro h
  obtain ⟨f, hf⟩ := P.mem_anchors.mp h
  obtain rfl : f = e := P.anchor_private e f a hf
  have hv : P.v f = 0 := by simpa [ha] using hf
  exact P.v_ne_zero f hv
end Nikodym.LowerBound.PrivateFamily
