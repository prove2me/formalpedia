-- Prove2me | solution 1 for Formalism.L2.Col.fockF_blockAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:25.191661+00:00
-- url     : https://prove2.me/submissions/68f4a930-184b-4560-8163-c67a61d9a8cb

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_c3.hex_98.Thm_Formalism_L2_Col_blockAct_eq_sub
import Theorems.hex_df.hex_c7.Thm_Formalism_L2_Col_bigM_conjTranspose
import Theorems.hex_1a.hex_b9.Thm_Formalism_GradedWeylDivisibility_fockSubAdj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (g : ι → Matrix (Fin n) (Fin n) ℂ) (f h : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    fockF (blockAct ℂ g f) h = fockF f (blockAct ℂ (fun τ => (g τ)ᴴ) h) := by
  classical
  rw [blockAct_eq_sub, blockAct_eq_sub, ← bigM_conjTranspose]
  exact Formalism.GradedWeylDivisibility.fockSubAdj _ _ _ _
end Formalism.L2.Col
