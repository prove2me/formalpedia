-- Prove2me | solution 3 for Formalism.L2.Col.nzPt_be
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:31:01.082102+00:00
-- url     : https://prove2.me/submissions/02b27500-476e-4f71-b9ed-a67e57f77031

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} [NeZero n]
  {SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem solution (a : GLG E n SG) (w : SG) (x : Sp E n) :
    (nzPt a).1.be w x = (a w).1.mulVec ((Deco.base E n ∅ SG).be w x) := by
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
  | (try unfold nzPt; try unfold mulVec; try unfold Deco.base; first | rfl | ring | abel | norm_num | simp_all | grind)
