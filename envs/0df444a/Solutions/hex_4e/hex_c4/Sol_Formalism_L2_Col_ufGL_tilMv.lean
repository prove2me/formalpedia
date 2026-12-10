-- Prove2me | solution 1 for Formalism.L2.Col.ufGL_tilMv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:18:12.259478+00:00
-- url     : https://prove2.me/submissions/1e97e8f9-fee1-4e8a-abb8-d62896aa55fb

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
import Theorems.hex_c1.hex_51.Thm_Formalism_L2_Col_vfi_ufGL_ratHom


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)
namespace Formalism.L2.Col
theorem _root_.solution (u : d.what₂.Word) (c : PCl d) :
    ufGL d.X.E (d.R.N d.R.m) (d.tilMv u c).1 = (d.tilGa u c).1 := by
  have h := vfi_ufGL_ratHom d.sp.cm (d.R.N d.R.m) (d.tilGa u c)
  have e : ratHom d.sp.cm (d.R.N d.R.m) (d.tilGa u c) = (d.tilMv u c).1 :=
    (ratEquiv d.sp.cm (d.R.N d.R.m)).apply_symm_apply _
  rw [e] at h
  exact h
end Formalism.L2.Col
