-- Prove2me | solution 1 for Formalism.L2.Forms.LowerMapTie.pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:39:29.43395+00:00
-- url     : https://prove2.me/submissions/320b8a08-ddd8-4703-ab3c-5ed14d70f650

import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_99.hex_f7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrInj
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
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
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts NumberField
variable {D : D7}
namespace Formalism.L2.Forms
namespace LowerMapTie
theorem _root_.solution {u : D.what₂.Word} {Tf : FormsTied D u} (h : LowerMapTie Tf) (hB : IsUnit (bZ u Tf.til.z0).det) (φ : Fn D u D.R.m) (c : (D.fm u).clsP)
    (P : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ) (hP : P ∈ CSpan ((D.fm u).lam D.R.m))
    (hv : ∀ s, Tf.eWz ((D.mem u).P.evz φ) c s =
      fnOf _ (shiftOf (lamT u D.R.m)) (mZ u Tf.til.z0) P ((Tf.val D.R.m le_rfl).eY s)) :
    Tf.valP.eW (Pt D u φ) c = fnOf _ (shiftOf (sgT u)) 1 (Formalism.L2.Ker.brTen D u P) :=
  h hB ((D.mem u).P.evz φ) c P hP hv
end LowerMapTie
end Formalism.L2.Forms
