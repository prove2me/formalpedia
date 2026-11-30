-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenF.avg_mono_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:21:16.532134+00:00
-- url     : https://prove2.me/submissions/0ba1803c-a06d-4c44-a607-7bcc4dcb516e

import Definitions.hex_f8.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_MulMemBall
import Definitions.hex_75.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsBallMem
import Theorems.hex_4d.hex_0c.Thm_DiscreteGroups_sglob_LConvGenF_card_ne_zero
import Theorems.hex_0c.hex_2c.Thm_DiscreteGroups_sglob_LConvGenF_avg_of_eigen
import Theorems.hex_bf.hex_06.Thm_DiscreteGroups_sglob_LConvGenF_avg_comm_avg
import Theorems.hex_67.hex_d6.Thm_DiscreteGroups_sglob_LConvGenF_avg_eigen
import Theorems.hex_c5.hex_cb.Thm_DiscreteGroups_sglob_LConvGenF_avg_mem
import Theorems.hex_50.hex_f5.Thm_DiscreteGroups_sglob_LConvGenF_ball_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.SplitWeil ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ψ : AddChar k Circle) (σ : k → V →ₗ[ℂ] V) (hadd : ∀ a b, σ (a + b) = σ a * σ b)
include hadd
namespace DiscreteGroups.sglob.LConvGenF
theorem _root_.solution (W : Submodule ℂ V) (hW : ∀ a, ∀ w ∈ W, σ a w ∈ W) {s t t' : kˣ}
    (htt' : valuation k (t : k) ≤ valuation k (t' : k)) {ξ : k} (hξ : ∀ h ∈ ball s, ψ (ξ * h) = 1)
    {x : V} (hx : ∀ h ∈ ball s, σ h x = x) (h : avg ψ σ s t ξ x ∈ W) : avg ψ σ s t' ξ x ∈ W := by
  have e : avg ψ σ s t ξ (avg ψ σ s t' ξ x) = ((Fintype.card (Q s t) : ℕ) : ℂ) • avg ψ σ s t' ξ x :=
    avg_of_eigen ψ σ (fun b hb => avg_eigen ψ σ hadd hξ hx (ball_mono htt' hb))
  have hm : avg ψ σ s t ξ (avg ψ σ s t' ξ x) ∈ W := by
    rw [← Module.End.mul_apply, avg_comm_avg ψ σ hadd, Module.End.mul_apply]
    exact avg_mem ψ σ W hW _ _ _ h
  rw [e] at hm
  exact (W.smul_mem_iff (card_ne_zero s t)).1 hm
end DiscreteGroups.sglob.LConvGenF
