-- Prove2me | solution 3 for Formalism.L2.G.Cmp.gramN_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:46.406948+00:00
-- url     : https://prove2.me/submissions/10353b65-bd0f-4cc0-a37d-c9ebc8a36980

import Definitions.hex_43.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_LatticeComparisonCompatible
import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (D : D7) (x y : Fin (D.R.N 0)) :
    gramN D 0 (Nat.zero_le _) x y = D.sp.gram0 (Fin.cast (rank_eq_first_level D.R).symm x) (Fin.cast (rank_eq_first_level D.R).symm y) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold gramN; try unfold Nat.zero_le; try unfold D.sp.gram0; first | rfl | simp_all | ring | omega | grind | aesop)
