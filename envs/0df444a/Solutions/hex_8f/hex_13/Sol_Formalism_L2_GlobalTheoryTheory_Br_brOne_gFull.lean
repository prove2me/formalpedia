-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.brOne_gFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:46:05.454162+00:00
-- url     : https://prove2.me/submissions/01bed83c-716c-4259-9d09-dcb817c5e58b

import Definitions.hex_92.hex_19.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlockActEqBlkRow
import Definitions.hex_d1.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrOneGFull
import Theorems.hex_74.hex_95.Thm_Formalism_BasicNotions_factSqActMul
import Theorems.hex_08.hex_c6.Thm_Formalism_L2_Forms_sg_interlace
import Theorems.hex_4e.hex_39.Thm_Formalism_L2_Ker_brOne_last
import Theorems.hex_c3.hex_6c.Thm_Formalism_L2_Ker_brOne_sqAct
import Theorems.hex_db.hex_0e.Thm_Formalism_L2_Ker_interlace_iff
import Theorems.hex_9d.hex_7f.Thm_Formalism_L2_Ker_sameShiftTr
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_40.hex_a6.Thm_Formalism_MainNotions_product_first_zeroth_parts_deg_eq_degZ
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_product_first_zeroth_parts_interlaceTr
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (τ : D.what₂.Tau) (g : GL (Fin (D.R.N D.R.m - 1)) ℂ)
    (f : MvPolynomial (Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ) :
    Formalism.L2.Ker.brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) (sqAct ℂ _ (lamTr D u τ) (gFull D u g) f) =
      (((sqrtT D u) ^ ((D.fm u).deg τ) : ℂˣ) : ℂ) •
        sqAct ℂ _ (sgTr D u τ) g (Formalism.L2.Ker.brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) f) := by
  have hI0 := interlaceTr D u (sg_interlace Tf.valP) τ
  have hS := Formalism.L2.Ker.sameShiftTr D u τ hI0
  have hI := (Formalism.L2.Ker.interlace_iff _ _ (Nm_succ D.R)).1 hI0
  unfold gFull
  rw [(factSqActMul ℂ _ _ _ _ f).1, Formalism.L2.Ker.brOne_sqAct _ _ _ hS g _, Formalism.L2.Ker.brOne_last _ _ _ hI _ f, deg_eq_degZ]
  unfold sqAct
  rw [map_smul, smul_comm]
end Formalism.L2.GlobalTheoryTheory.Br
