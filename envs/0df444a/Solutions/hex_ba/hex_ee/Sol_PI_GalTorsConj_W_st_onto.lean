-- Prove2me | solution 1 for PI.GalTorsConj.W.st_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:06:36.049165+00:00
-- url     : https://prove2.me/submissions/6fc88c1b-76eb-468d-a1dc-212f601fefeb

import Mathlib
import Definitions.hex_be.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_WpBridge
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_d1.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_StAddRight
import Theorems.hex_57.hex_3a.Thm_PI_GalTorsConj_W_st_mem_iff
import Theorems.hex_69.hex_c2.Thm_PI_GalTorsConj_W_st_add_right
import Theorems.hex_69.hex_2e.Thm_PI_GalTorsConj_W_st_inj
import Theorems.hex_bc.hex_21.Thm_PI_GalTorsConj_W_st_nsmul
import Theorems.hex_59.hex_06.Thm_PI_GalTorsConj_W_st_exists
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_8b.hex_3c.Thm_Formalism_L2_Th1_F_kerRepsCard
import Theorems.hex_42.hex_2f.Thm_Formalism_L2_Th1_F_kerRepsExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GalTorsConj PI.GalTorsConj.W
open Formalism.L2.Th1.F
variable {L L' : PeriodPair} {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
namespace PI.GalTorsConj.W
theorem _root_.solution (hA : AddLaw) (hD : DblLaw) (hO : POnto) (hg2 : L.g₂ ∈ M) (hg3 : L.g₃ ∈ M)
    (hg2' : L'.g₂ = ρ ⟨_, hg2⟩) (hg3' : L'.g₃ = ρ ⟨_, hg3⟩) (n : ℕ) (hn : 0 < n)
    (hM : ∀ t, (n : ℂ) * t ∈ L.lattice → t ∉ L.lattice →
      L.weierstrassP t ∈ M ∧ L.derivWeierstrassP t ∈ M)
    (t' : ℂ) (ht' : (n : ℂ) * t' ∈ L'.lattice) :
    ∃ t, (n : ℂ) * t ∈ L.lattice ∧ St L L' M ρ t t' := by
  by_cases h0 : t' ∈ L'.lattice
  · exact ⟨0, by simpa using L.lattice.zero_mem, Or.inl ⟨L.lattice.zero_mem, h0⟩⟩
  have hα : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hst : ∀ K : PeriodPair, MulStable K (n : ℂ) := by
    intro K ω hω
    have : (n : ℂ) * ω = (n : ℤ) • ω := by simp
    rw [this]
    exact K.lattice.smul_mem _ hω
  obtain ⟨S, hS⟩ := kerRepsExist L (n : ℂ) hα (hst L)
  obtain ⟨S', hS'⟩ := kerRepsExist L' (n : ℂ) hα (hst L')
  have c1 := kerRepsCard L (n : ℂ) S hα (hst L) hS
  have c2 := kerRepsCard L' (n : ℂ) S' hα (hst L') hS'
  have hcard : S'.card = S.card := by
    have : (S'.card : ℝ) = S.card := by linarith
    exact_mod_cast this
  have key : ∀ P ∈ S, ∃ Q ∈ S', ∃ P', St L L' M ρ P P' ∧ P' - Q ∈ L'.lattice := by
    intro P hP
    obtain ⟨hnP, hPn⟩ := hS.1 P hP
    obtain ⟨P', hP'⟩ := st_exists hO hg2 hg3 hg2' hg3' P (Or.inr (hM P hnP hPn))
    have m1 : (n : ℂ) * P' ∈ L'.lattice :=
      (st_mem_iff (st_nsmul hA hD hg2 hg2' hP' n)).1 hnP
    have m2 : P' ∉ L'.lattice := fun h => hPn ((st_mem_iff hP').2 h)
    obtain ⟨Q, hQ, hQ'⟩ := hS'.2.2 P' m1 m2
    exact ⟨Q, hQ, P', hP', hQ'⟩
  choose! g hgS f hf hfg using key
  have hinj : Set.InjOn g S := by
    intro P hP P₁ hP₁ he
    have d : f P - f P₁ ∈ L'.lattice := by
      have := L'.lattice.sub_mem (hfg P hP) (hfg P₁ hP₁)
      rwa [he, sub_sub_sub_cancel_right] at this
    have h1 : St L L' M ρ P₁ (f P) := by
      have := st_add_right (hf P₁ hP₁) d
      rwa [show f P₁ + (f P - f P₁) = f P by ring] at this
    exact hS.2.1 P hP P₁ hP₁ (st_inj (hf P hP) h1)
  have hsub : S.image g ⊆ S' := by
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
    exact hgS P hP
  have heq : S.image g = S' :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hcard])
  obtain ⟨Q, hQ, hQ'⟩ := hS'.2.2 t' ht' h0
  rw [← heq] at hQ
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
  refine ⟨P, (hS.1 P hP).1, ?_⟩
  have d : t' - f P ∈ L'.lattice := by
    have := L'.lattice.sub_mem hQ' (hfg P hP)
    rwa [sub_sub_sub_cancel_right] at this
  have := st_add_right (hf P hP) d
  rwa [show f P + (t' - f P) = t' by ring] at this
end PI.GalTorsConj.W
