-- Prove2me | solution 1 for GlobalTheory.T.charOnNormOneIdeles_mul_unramified_classValue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:54:57.770705+00:00
-- url     : https://prove2.me/submissions/6446d608-7689-46b7-b54b-6dc32b00c7b0

import Mathlib
import Definitions.hex_d8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharOnNormOneIdelesMulUnramifiedClassValue
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_3c.hex_a3.Thm_GlobalTheory_TwV_Xc_chiI_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => (∀ x ∈ U1 (sigD D), ∀ y ∈ U1 (sigD D), chiI J (x * y) = chiI J x * chiI J y) ∧ (∀ x ∈ U1 (sigD D), x ∈ intU D.host.F D.host.E → chiI J x = 1) ∧ (∀ y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm, chiI J (Matrix.GeneralLinearGroup.det y.1) = ((D.chiD (J.dtU y) : ℂˣ) : ℂ)) ∧ ∀ x ∈ U1 (sigD D), ∃ 𝔞, TaylorLogMetric.N1 D 𝔞 ∧ chiI J x = t.χ 𝔞) := by
  first | exact @GlobalTheory.TwV.Xc.chiI_hom | exact GlobalTheory.TwV.Xc.chiI_hom | (intros; apply GlobalTheory.TwV.Xc.chiI_hom <;> assumption)
end _root_.GlobalTheory.T
