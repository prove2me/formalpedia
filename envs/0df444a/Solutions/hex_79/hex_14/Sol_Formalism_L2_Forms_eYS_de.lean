-- Prove2me | solution 1 for Formalism.L2.Forms.eYS_de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:29:12.638743+00:00
-- url     : https://prove2.me/submissions/d493282d-35f5-413d-a098-5660c77957d4

import Definitions.hex_57.hex_15.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSame
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Theorems.hex_b6.hex_b4.Thm_Formalism_L2_Forms_eYS_end
import Theorems.hex_9b.hex_03.Thm_Formalism_L2_Forms_eYS_mid
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Forms
theorem _root_.solution {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} (F : FormsTiedSym D u Ch chOf) (i : ℕ)
    (hi : i ≤ D.R.m) :
    ∃ C : GL (Fin (D.R.N i)) D.host.E,
      cT (sigD D : D.host.E →+* D.host.E) C.1 * C.1 = gramN D i hi ∧
      (∀ x : Fin (D.R.N i) → D.host.E, x ∈ selfDualLatticeCoords D i hi ↔ ∀ a, (C.1 *ᵥ x) a ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) ∧
      ∀ τ z, (D.mem u).C.de i z τ = embT D τ C.1.det * ((eYS F i hi z).1 τ).det := by
  by_cases h : i = 0 ∨ i = D.R.m
  · rw [eYS_end F i hi h]
    exact (F.val i hi h).de
  · have h1 : 1 ≤ i := by omega
    have h2 : i + 1 ≤ D.R.m := by omega
    have e : eYS F i hi = F.eYC i h1 h2 := eYS_mid F i h1 h2
    rw [e]
    exact F.deC i h1 h2
end Formalism.L2.Forms
