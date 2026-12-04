-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.rep_uniqueS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:13:16.392746+00:00
-- url     : https://prove2.me/submissions/d0b90e1a-4df6-42f8-9c72-9ccd58e08e07

import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Theorems.hex_8b.hex_ed.Thm_Formalism_L2_Forms_fnOf_injective
import Theorems.hex_f7.hex_9f.Thm_Formalism_L2_Forms_mZ_isUnit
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix MvPolynomial NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (hB : IsUnit (bZ u Tf.til.z0).det)
    (P P' : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ)
    (h : ∀ s, fnOf (gramC (gramN D D.R.m le_rfl) (embT D)) (shiftOf (lamT u D.R.m)) (mZ u Tf.til.z0) P ((Tf.val D.R.m le_rfl (Or.inr rfl)).eY s) =
      fnOf (gramC (gramN D D.R.m le_rfl) (embT D)) (shiftOf (lamT u D.R.m)) (mZ u Tf.til.z0) P' ((Tf.val D.R.m le_rfl (Or.inr rfl)).eY s)) :
    P = P' := by
  apply fnOf_injective _ _ _ (mZ_isUnit hB)
  funext y
  obtain ⟨s, rfl⟩ := (Tf.val D.R.m le_rfl (Or.inr rfl)).eY.surjective y
  exact h s
end Formalism.L2.GlobalTheoryTheory.Br
