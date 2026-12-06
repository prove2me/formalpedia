-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.class_injective_of_self_dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:27:10.088112+00:00
-- url     : https://prove2.me/submissions/1df6a7ac-28ff-4687-97fc-54d839ca87fe

import Definitions.hex_3d.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfDegree
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_ae.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfSelfDual
import Theorems.hex_01.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_Br_finrank_host_lt_T_sub_one
import Theorems.hex_c6.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_Br_til_injective
import Theorems.hex_52.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_Br_vT_nonempty
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
theorem class_injective_of_degree
    (hSD : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i) (Tf : FormsTiedSym D u Ch chOf),
      ∀ c, dualSet (sigD D : D.host.E →+* D.host.E) (gramP D) (Tf.clsP.lat c) = (Tf.clsP.lat c : Set (Fin (D.R.N D.R.m - 1) → D.host.E)))
    (hdeg : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i), FormsTiedSym D u Ch chOf →
      Module.finrank ℚ D.host.E < (D.mem u).A.T - 1)
    (hv : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i), FormsTiedSym D u Ch chOf →
      Nonempty (D.mem u).A.vT) :
    ClassMapInjective := fun D u Ch chOf Tf =>
  til_injective Tf (hSD D u Ch chOf Tf) (hdeg D u Ch chOf Tf) (hv D u Ch chOf Tf).some
end Formalism.L2.GlobalTheoryTheory.Br
end
end
section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
theorem classMapInjective_of_finrank_lt
    (hSD : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i) (Tf : FormsTiedSym D u Ch chOf),
      ∀ c, dualSet (sigD D : D.host.E →+* D.host.E) (gramP D) (Tf.clsP.lat c) = (Tf.clsP.lat c : Set (Fin (D.R.N D.R.m - 1) → D.host.E)))
    (hdeg : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i), FormsTiedSym D u Ch chOf →
      Module.finrank ℚ D.host.E < (D.mem u).A.T - 1) :
    ClassMapInjective :=
  class_injective_of_degree hSD hdeg (fun D u _ _ _ => vT_nonempty D u)
end Formalism.L2.GlobalTheoryTheory.Br
end
end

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
open Formalism.BasicNotions NumberField
theorem solution
    (hSD : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i) (Tf : Formalism.L2.Forms.FormsTiedSym D u Ch chOf),
      ∀ c, dualSet (Formalism.L2.Forms.sigD D : D.host.E →+* D.host.E) (Formalism.L2.Forms.gramP D) (Tf.clsP.lat c) =
        (Tf.clsP.lat c : Set (Fin (D.R.N D.R.m - 1) → D.host.E))) :
    ClassMapInjective := by
  exact classMapInjective_of_finrank_lt hSD (fun D u _ _ _ => finrank_host_lt_T_sub_one D u)
