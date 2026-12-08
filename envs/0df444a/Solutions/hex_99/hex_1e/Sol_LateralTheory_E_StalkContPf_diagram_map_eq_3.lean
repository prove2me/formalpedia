-- Prove2me | solution 3 for LateralTheory.E.StalkContPf.diagram_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:59.570317+00:00
-- url     : https://prove2.me/submissions/8a22a3af-7ed8-45e6-a674-6fec7c0e3c6a

import Definitions.hex_df.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_StalkGermPf
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_cb.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_StalkContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.StalkGermPf GlobalTheory.StalkLimit
open LateralTheory LateralTheory.E LateralTheory.E.StalkContPf
set_option backward.isDefEq.respectTransparency false
variable {X S : Scheme.{0}}
theorem solution (p : X ⟶ S) (s : S) {V W : AffNhd s} (i : V ⟶ W) :
    (diagram s p).map i = resO p i.le := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold diagram; try unfold map; try unfold resO; first | rfl | ring | abel | norm_num | simp_all | grind)
