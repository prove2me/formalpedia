-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoSub_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:58.617968+00:00
-- url     : https://prove2.me/submissions/b7f17202-dac7-4575-b2c0-f43191cbe97f

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_e3.hex_a8.Thm_Formalism_MainNotions_G_Joints_exists_hwv
import Theorems.hex_07.hex_61.Thm_Formalism_MainNotions_G_Joints_isoSub_stab
import Theorems.hex_c0.hex_e2.Thm_Formalism_MainNotions_G_Joints_Stab_iSup
import Theorems.hex_a4.hex_79.Thm_Formalism_MainNotions_G_Joints_Stab_inf
import Theorems.hex_29.hex_3b.Thm_Formalism_MainNotions_G_Joints_isoSub_le_span
import Theorems.hex_62.hex_63.Thm_Formalism_MainNotions_G_Joints_hwv_wt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (hE : IsGLRep E) : iSupIndep (isoSub E) := by
  intro mu
  rw [disjoint_iff]
  by_contra hne
  have hMst : Stab E (isoSub E mu ⊓ ⨆ (nu : Fin n → ℤ) (_ : nu ≠ mu), isoSub E nu) :=
    Stab_inf E _ _ (isoSub_stab E mu) (Stab_iSup E _ fun nu => Stab_iSup E _ fun _ => isoSub_stab E nu)
  obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨P, hfd, hxP, hP⟩ := hE.2.1 x
  have := hfd
  have : FiniteDimensional K ↥((isoSub E mu ⊓ ⨆ (nu : Fin n → ℤ) (_ : nu ≠ mu), isoSub E nu) ⊓ P) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hne2 : (isoSub E mu ⊓ ⨆ (nu : Fin n → ℤ) (_ : nu ≠ mu), isoSub E nu) ⊓ P ≠ ⊥ := by
    intro h
    have h8 : x ∈ (isoSub E mu ⊓ ⨆ (nu : Fin n → ℤ) (_ : nu ≠ mu), isoSub E nu) ⊓ P := ⟨hxM, hxP⟩
    rw [h] at h8
    exact hx0 ((Submodule.mem_bot K).1 h8)
  obtain ⟨lam, w, hwMP, hw⟩ := exists_hwv E hE.1 hE.2.2 _ (Stab_inf E _ _ hMst hP) hne2
  have h1 : lam ∈ ({mu} : Set (Fin n → ℤ)) :=
    hwv_wt_mem E D h2 hE {mu} lam w hw (isoSub_le_span E mu {mu} rfl hwMP.1.1)
  have hle : (⨆ (nu : Fin n → ℤ) (_ : nu ≠ mu), isoSub E nu) ≤ Submodule.span K (isoSet E {nu | nu ≠ mu} ⊤) :=
    iSup_le fun nu => iSup_le fun h => isoSub_le_span E nu _ h
  have h2' : lam ∈ {nu : Fin n → ℤ | nu ≠ mu} := hwv_wt_mem E D h2 hE _ lam w hw (hle hwMP.1.2)
  exact h2' h1
end Formalism.MainNotions.G.Joints
