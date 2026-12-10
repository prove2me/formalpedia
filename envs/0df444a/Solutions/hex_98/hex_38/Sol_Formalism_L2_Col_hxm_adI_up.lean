-- Prove2me | solution 1 for Formalism.L2.Col.hxm_adI_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:48:37.348382+00:00
-- url     : https://prove2.me/submissions/a4e2da00-ca43-4a12-ad33-4ea20d596033

import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_ab.hex_80.Def_Formalism_LocalToGlobal_Columns_TiedMvC
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_dc.hex_42.Thm_Formalism_L2_Col_hxG_toGLb
import Theorems.hex_4a.hex_86.Thm_Formalism_L2_Col_hxPr_eq
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec} {u : D.what₂.Word} {A : CF.AtTTied u} {P : ∀ i hi, CF.LvTied u A i hi} (H : CH.HermCols D) (M : AtTMovesC A P)
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (y : ↥(CH.Ld D u i c))
    (h : Formalism.L2.Herm.AdStep D.sp.cm.sig (D.sp.X i).gram (H.lev u i h1 hm).U ((H.cls u i h1 hm).y c)
      ((H.cls u i h1 hm).y ((D.fm u).up i v c ((P i hm).pr v c (hxLd i hm c y))))
      (Formalism.L2.Forms.reGL (CF.rankN D i hm).symm _ (M.upG i hm v c (hxLd i hm c y)).1) (H.vT u v).1) :
    CH.AdI D H u i h1 hm c ((D.fm u).up i v c (hxPr A P i v c y)) (M.toMoves.upG i v c y) v := by
  rw [hxPr_eq A P i hm]
  show Formalism.L2.Herm.AdStep _ _ _ _ _ (Formalism.L2.Herm.toGLb (D.sp.X i).frame (M.upS i v c y).1) _
  rw [M.upS_eq i hm, hxG_toGLb]
  exact h
end Formalism.L2.Col
