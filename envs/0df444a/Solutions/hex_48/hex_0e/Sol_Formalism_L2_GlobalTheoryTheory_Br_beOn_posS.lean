-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.beOn_posS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:31:23.73591+00:00
-- url     : https://prove2.me/submissions/5fa9eb39-f4f0-44ea-b3f5-d6adcfb3f19a

import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Theorems.hex_78.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_Br_beOn_closedS
import Theorems.hex_08.hex_c6.Thm_Formalism_L2_Forms_sg_interlace
import Theorems.hex_b7.hex_d5.Thm_Formalism_L2_Ker_cBr_ne_zero
import Theorems.hex_db.hex_0e.Thm_Formalism_L2_Ker_interlace_iff
import Theorems.hex_df.hex_b8.Thm_Formalism_L2_Ker_nm_kapR_pos
import Theorems.hex_9d.hex_7f.Thm_Formalism_L2_Ker_sameShiftTr
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix MvPolynomial NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (h : Formalism.L2.Ker.BeOnTie D u) (τ : D.what₂.Tau) :
    0 < (D.fm u).beOn τ := by
  rw [beOn_closedS Tf h τ]
  have hI0 := interlaceTr D u (sg_interlace Tf.valP) τ
  have hI := (Formalism.L2.Ker.interlace_iff _ _ (Nm_succ D.R)).1 hI0
  unfold Formalism.L2.Ker.beOnVal
  apply mul_pos
  · exact abs_pos.mpr (by exact_mod_cast Formalism.L2.Ker.cBr_ne_zero (Nm_succ D.R).symm _ _ hI)
  · exact Real.sqrt_pos.mpr (Formalism.L2.Ker.nm_kapR_pos _ _ _ hI (Formalism.L2.Ker.sameShiftTr D u τ hI0))
end Formalism.L2.GlobalTheoryTheory.Br
