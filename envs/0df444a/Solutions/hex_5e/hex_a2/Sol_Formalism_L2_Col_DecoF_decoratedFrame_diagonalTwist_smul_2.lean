-- Prove2me | solution 2 for Formalism.L2.Col.DecoF.decoratedFrame_diagonalTwist_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:32:30.134572+00:00
-- url     : https://prove2.me/submissions/3798496e-8065-4acf-b2f6-1c8040c7dfed

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
theorem solution (P : ST) (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) (g : UF E n × GLG E n SG × GLQ E n Q) (p : DecoF E n ST SG Q) :
    (g • p).dia1 P a = g • p.dia1 P a := by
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
  | (try unfold dia1; try unfold p.dia1; first | rfl | ring | abel | norm_num | simp_all | grind)
