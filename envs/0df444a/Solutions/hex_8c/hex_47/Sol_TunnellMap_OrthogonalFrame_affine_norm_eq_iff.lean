-- Prove2me | solution 1 for TunnellMap.OrthogonalFrame.affine_norm_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:53:33.388236+00:00
-- url     : https://prove2.me/submissions/3a054bcd-a052-4b2c-a038-89c807d33326

import Definitions.hex_a8.hex_9b.Def_TunnellMap_ShortInterval
import Definitions.hex_9d.hex_57.Def_TunnellMap_QuadraticRoots
import Theorems.hex_b7.hex_43.Thm_TunnellMap_OrthogonalFrame_affine_norm_expansion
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



set_option autoImplicit true
open TunnellMap
open TunnellMap.OrthogonalFrame
variable {p : Triple} (F : OrthogonalFrame p)
namespace TunnellMap.OrthogonalFrame
theorem _root_.solution (A q a b : ℤ) :
    dot (linComb3 a b (q * A) F.e₁ F.e₂ F.z)
        (linComb3 a b (q * A) F.e₁ F.e₂ F.z) = A ↔
      F.affineQuadratic A q a b = 0 := by
  rw [F.affine_norm_expansion]
  simp [affineQuadratic]
  constructor <;> intro h <;> linarith
end TunnellMap.OrthogonalFrame
