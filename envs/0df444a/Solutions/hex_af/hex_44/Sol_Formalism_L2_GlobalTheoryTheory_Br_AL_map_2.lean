-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.Br.AL_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:35:00.417499+00:00
-- url     : https://prove2.me/submissions/952ba4d3-5ee3-47bd-9fba-7367f0ddc97c

import Definitions.hex_77.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormalFormAgree
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitALMap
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
theorem solution (Tf : FormsTiedSym D u Ch chOf) (c : (D.fm u).clsP) (j : D.what₂.LL →+* ℂ) (τ : D.what₂.Tau) :
    (AL Tf c τ).map j = (((((Tf.til.ga c).1)⁻¹ : GL (Fin (D.R.N D.R.m)) D.host.E) : Matrix _ _ D.host.E) *
      bZ u Tf.til.z0).map (embS D j τ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
