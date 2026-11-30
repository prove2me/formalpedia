-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.hwv_wt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:44.616711+00:00
-- url     : https://prove2.me/submissions/c9f38509-e885-41f4-a1db-9b2a1d45c043

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_30.hex_47.Thm_Formalism_MainNotions_G_Joints_genSub_stab
import Theorems.hex_bf.hex_c5.Thm_Formalism_MainNotions_G_Joints_mem_genSub_self
import Theorems.hex_1f.hex_ab.Thm_Formalism_MainNotions_G_Joints_genSub_le
import Theorems.hex_82.hex_0e.Thm_Formalism_MainNotions_G_Joints_genSub_le_top
import Theorems.hex_eb.hex_dc.Thm_Formalism_MainNotions_G_Joints_split_hwv
import Theorems.hex_62.hex_a1.Thm_Formalism_MainNotions_G_Joints_wt_in_top
import Theorems.hex_64.hex_a5.Thm_Formalism_MainNotions_G_Joints_cr_of
import Theorems.hex_ef.hex_be.Thm_Formalism_MainNotions_G_Joints_isoSet_env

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (hE : IsGLRep E) (Om : Set (Fin n → ℤ))
    (lam : Fin n → ℤ) (w : V) (hw : IsHWV E lam w) (hmem : w ∈ Submodule.span K (isoSet E Om ⊤)) : lam ∈ Om := by
  by_contra hlam
  obtain ⟨P, hfd, hP, hwN⟩ := isoSet_env E hE Om w hmem
  have := hfd
  have hgen : ∀ C : Submodule K V, Stab E C → (∀ nu ∈ Om, ∀ v ∈ P, IsHWV E nu v → v ∈ C) →
      Submodule.span K (isoSet E Om P) ≤ C := by
    intro C hC hall
    rw [Submodule.span_le]
    rintro x ⟨nu, hnu, v, hvP, hv, u, hu, rfl⟩
    exact genSub_le E v C hC (hall nu hnu v hvP hv) (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hwP : w ∈ P := hgen P hP (fun _ _ v hv _ => hv) hwN
  have hUwP : genSub E w ≤ P := genSub_le E w P hP hwP
  obtain ⟨C, hCP, hC, hdis, hsup⟩ := cr_of E D h2 hE P hP (genSub E w) hUwP (genSub_stab E w)
  have step2 : ∃ nu ∈ Om, ∃ a ∈ genSub E w, IsHWV E nu a := by
    by_contra hno
    push Not at hno
    have hall : ∀ nu ∈ Om, ∀ v ∈ P, IsHWV E nu v → v ∈ C := by
      intro nu hnu v hvP hv
      rw [← hsup] at hvP
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hvP
      have hs := split_hwv E _ C (genSub_stab E w) hC hdis nu a c ha hc hv
      have ha0 : a = 0 := by
        by_contra h0
        exact hno nu hnu a ha ⟨h0, hs.1, hs.2⟩
      rw [ha0, zero_add]
      exact hc
    have h5 : w ∈ genSub E w ⊓ C := ⟨mem_genSub_self E w, hgen C hC hall hwN⟩
    rw [hdis] at h5
    exact hw.1 ((Submodule.mem_bot K).1 h5)
  obtain ⟨nu, hnu, a, haU, ha⟩ := step2
  have hne : nu ≠ lam := fun h => hlam (h ▸ hnu)
  have h3 : htW nu < htW lam :=
    wt_in_top E lam nu w a hw.2.1 ha.2.1 ha.1 hne (genSub_le_top E hE.1 lam w hw haU)
  have hUaP : genSub E a ≤ P := (genSub_le E a _ (genSub_stab E w) haU).trans hUwP
  obtain ⟨C', hCP', hC', hdis', hsup'⟩ := cr_of E D h2 hE P hP (genSub E a) hUaP (genSub_stab E a)
  have hwP' := hwP
  rw [← hsup'] at hwP'
  obtain ⟨a', ha', c', hc', hsum⟩ := Submodule.mem_sup.1 hwP'
  have hs := split_hwv E _ C' (genSub_stab E a) hC' hdis' lam a' c' ha' hc' (by rw [hsum]; exact hw)
  have ha0 : a' = 0 := by
    by_contra h0
    have h6 := wt_in_top E nu lam a a' ha.2.1 hs.1 h0 (Ne.symm hne) (genSub_le_top E hE.1 nu a ha ha')
    omega
  have hwC : w ∈ C' := by
    rw [← hsum, ha0, zero_add]
    exact hc'
  have h7 : a ∈ genSub E a ⊓ C' := ⟨mem_genSub_self E a, genSub_le E w C' hC' hwC haU⟩
  rw [hdis'] at h7
  exact ha.1 ((Submodule.mem_bot K).1 h7)
end Formalism.MainNotions.G.Joints
