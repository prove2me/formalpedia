-- Prove2me | solution 1 for UpperTheory.V.Cm.finAt_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:21:26.375031+00:00
-- url     : https://prove2.me/submissions/5803e69f-9028-481a-af8f-189109b81931

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Theorems.hex_51.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_infEmb
import Theorems.hex_96.hex_b0.Thm_UpperTheory_V_Cm_infEmb_grpEq
import Theorems.hex_9d.hex_dc.Thm_UpperTheory_V_Fb_infEmb_grpEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.Cm
theorem _root_.solution (y : GL (Fin a) (Cinf E)) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    Reduction.finAt v (infGL E a y) = 1 := by
  rw [← infEmb_grpEq]
  show (AdelicGLn.finiteRestrictedEquiv E a (AdelicGLn.prodEquiv E a (infEmb E a (grpEq E a y))).2) v = 1
  rw [prodEquiv_infEmb, map_one]
  rfl
end UpperTheory.V.Cm
