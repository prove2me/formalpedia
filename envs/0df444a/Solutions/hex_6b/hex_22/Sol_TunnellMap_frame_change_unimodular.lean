-- Prove2me | solution 1 for TunnellMap.frame_change_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:15:40.780517+00:00
-- url     : https://prove2.me/submissions/fa39cc1e-ba38-41aa-96e0-92314aac74a1

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Theorems.hex_99.hex_b8.Thm_TunnellMap_cross_span2
import Theorems.hex_ca.hex_34.Thm_P2M_TunnellMap_orthogonalFrameExec_e__63bfe0839bbf
import Theorems.hex_47.hex_29.Thm_P2M_TunnellMap_orthogonalFrameExec_e__5f3ec14b19af
import Theorems.hex_44.hex_a9.Thm_TunnellMap_orthogonalFrameExec_z
import Theorems.hex_a6.hex_d3.Thm_TunnellMap_frame_span_iff
import Theorems.hex_ca.hex_2c.Thm_P2M_TunnellMap_OrthogonalFrame_e__orthogonal_6c82c70f8b3a
import Theorems.hex_3c.hex_85.Thm_P2M_TunnellMap_OrthogonalFrame_e__orthogonal_756a68c1a1d3
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
attribute [local simp] TunnellMap.qForm_aLift
attribute [local simp] TunnellMap.qForm_bLift
attribute [local simp] TunnellMap.qForm_tau


attribute [local simp] TunnellMap.orthogonalFrameExec_e₁
attribute [local simp] TunnellMap.orthogonalFrameExec_e₂
attribute [local simp] TunnellMap.orthogonalFrameExec_z

set_option autoImplicit true
open TunnellMap
variable {p : Triple} (F G : OrthogonalFrame p)
namespace TunnellMap
theorem _root_.solution (hp : p ≠ ⟨0, 0, 0⟩) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧
      G.e₁ = span2 a b F.e₁ F.e₂ ∧ G.e₂ = span2 c d F.e₁ F.e₂ := by
  obtain ⟨a, b, h₁⟩ := (frame_span_iff F G.e₁).mpr G.e₁_orthogonal
  obtain ⟨c, d, h₂⟩ := (frame_span_iff F G.e₂).mpr G.e₂_orthogonal
  refine ⟨a, b, c, d, ?_, h₁, h₂⟩
  have hcross : cross G.e₁ G.e₂ = vsmul (a * d - b * c) (cross F.e₁ F.e₂) := by
    rw [h₁, h₂, cross_span2]
  rw [G.cross_eq, F.cross_eq] at hcross
  by_contra hne
  apply hp
  have hx : (a * d - b * c - 1) * p.x = 0 := by
    have := congrArg Triple.x hcross
    simp only [vsmul] at this
    linarith [this]
  have hy : (a * d - b * c - 1) * p.y = 0 := by
    have := congrArg Triple.y hcross
    simp only [vsmul] at this
    linarith [this]
  have hz : (a * d - b * c - 1) * p.z = 0 := by
    have := congrArg Triple.z hcross
    simp only [vsmul] at this
    linarith [this]
  have hk : a * d - b * c - 1 ≠ 0 := by omega
  exact Triple.ext ((mul_eq_zero.mp hx).resolve_left hk)
    ((mul_eq_zero.mp hy).resolve_left hk) ((mul_eq_zero.mp hz).resolve_left hk)
end TunnellMap
