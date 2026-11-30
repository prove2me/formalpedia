-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Vac.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:12:35.50645+00:00
-- url     : https://prove2.me/submissions/50db7a9e-5401-495b-8a49-b2b73280e2a4

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
import Theorems.hex_eb.hex_71.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_zero__8fb2043f9aa2
import Theorems.hex_27.hex_ff.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_limit
import Theorems.hex_fe.hex_2d.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_vanish
import Theorems.hex_f0.hex_0c.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_step
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)
include hB hs
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
theorem _root_.solution (hDS : DslopeFam) (hcz : Continuous cz) (hcz0 : cz 0 ≠ 0) (hd1 : ContinuousAt d1 s₀)
    (hΛlin : ∀ l ∈ Λ, ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      (∀ γ ∈ Γ, ∀ g, F' (γ * g) = F' g) → l (a • F + F') = a * l F + l F')
    (hΛcont : ∀ l ∈ Λ, ∀ F : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => F y.1 y.2) (B ×ˢ univ) →
      (∀ g, DifferentiableOn ℂ (F · g) B) → (∀ z ∈ B, ∀ γ ∈ Γ, ∀ g, F z (γ * g) = F z g) → ContinuousAt (fun z => l (F z)) s₀)
    (hΛloc : ∀ l ∈ Λ, ∃ H : ℂ → ℂ, ContinuousAt H s₀ ∧ H s₀ = l I1 ∧
      ∀ᶠ z in 𝓝[≠] s₀, l (E z) = (z - s₀) ^ k₀ * d1 z * H z)
    (hTsing : ∀ F, Continuous F → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) → (∀ l ∈ Λ, l F = 0) → ∀ g, T F g = 0)
    (hTlin : ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → ∀ g, T (fun x => a * F x + F' x) g = a * T F g + T F' g)
    (hI1c : Continuous I1) (hI1i : ∀ γ ∈ Γ, ∀ g, I1 (γ * g) = I1 g) (hTI : ∀ g, T I1 g = cz 0 * I1 g)
    (hTcont : ∀ F : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => F y.1 y.2) (B ×ˢ univ) → (∀ g, DifferentiableOn ℂ (F · g) B) →
      ∀ g, ContinuousOn (fun z => T (F z) g) B)
    (hEc : ContinuousOn (fun y : ℂ × G => E y.1 y.2) (B ×ˢ univ)) (hEh : ∀ g, DifferentiableOn ℂ (E · g) B)
    (hEi : ∀ z ∈ B, ∀ γ ∈ Γ, ∀ g, E z (γ * g) = E z g)
    (hTE : ∀ z ∈ B, ∀ g, T (E z) g = cz (z - s₀) * E z g) :
    ∃ Ek : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => Ek y.1 y.2) (B ×ˢ univ) ∧ (∀ g, DifferentiableOn ℂ (Ek · g) B) ∧
      (∀ z ∈ B, ∀ g, E z g = (z - s₀) ^ k₀ * Ek z g) ∧ ∀ g, Ek s₀ g = d1 s₀ * I1 g := by
  have hT0 : ∀ g, T (fun _ => 0) g = 0 :=
    hTsing (fun _ => 0) continuous_const (fun _ _ _ => rfl) (fun l hl => lam_zero' Γ (hΛlin l hl))
  have hP0 : PJ Γ T s₀ B E cz 0 :=
    ⟨hEc, hEh, fun z _ g => by rw [pow_zero, one_mul]; rfl, hEi, hTE⟩
  have hall : ∀ j, j ≤ k₀ → PJ Γ T s₀ B E cz j := by
    intro j
    induction j with
    | zero => intro _; exact hP0
    | succ i ih =>
      intro hi
      have hPi := ih (Nat.le_of_succ_le hi)
      have hv := vanish Γ Λ T I1 s₀ B hB hs E cz k₀ d1 hi hPi hd1 hcz0 hΛlin hΛcont hΛloc hTsing
      exact step Γ T s₀ B hB hs E cz hDS hPi hv hcz hTlin hT0 hTcont
  have hPk := hall k₀ le_rfl
  refine ⟨ehat E s₀ k₀, hPk.1, hPk.2.1, hPk.2.2.1, ?_⟩
  have hFc : Continuous (ehat E s₀ k₀ s₀) :=
    hPk.1.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hs, trivial⟩)
  have hFi := hPk.2.2.2.1 s₀ hs
  have hl : ∀ l ∈ Λ, l (fun x => (-d1 s₀) * I1 x + ehat E s₀ k₀ s₀ x) = 0 := by
    intro l hl
    have h1 := lam_limit Γ T I1 s₀ B hB hs E cz k₀ d1 le_rfl hPk l (hΛlin l hl)
      (hΛcont l hl _ hPk.1 hPk.2.1 hPk.2.2.2.1) hd1 (hΛloc l hl)
    have h2 := hΛlin l hl (-d1 s₀) I1 (ehat E s₀ k₀ s₀) hI1c hFc hI1i hFi
    rw [Nat.sub_self, pow_zero, one_mul] at h1
    calc l (fun x => (-d1 s₀) * I1 x + ehat E s₀ k₀ s₀ x) = l ((-d1 s₀) • I1 + ehat E s₀ k₀ s₀) := rfl
      _ = 0 := by rw [h2, h1]; ring
  have hz := hTsing (fun x => (-d1 s₀) * I1 x + ehat E s₀ k₀ s₀ x)
    (show Continuous (fun x => (-d1 s₀) * I1 x + ehat E s₀ k₀ s₀ x) from (continuous_const.mul hI1c).add hFc)
    (fun γ hγ g => by
      show -d1 s₀ * I1 (γ * g) + ehat E s₀ k₀ s₀ (γ * g) = -d1 s₀ * I1 g + ehat E s₀ k₀ s₀ g
      rw [hI1i γ hγ g, hFi γ hγ g]) hl
  intro g
  have h3 := hTlin (-d1 s₀) I1 (ehat E s₀ k₀ s₀) hI1c hFc g
  rw [hz g, hTI g, hPk.2.2.2.2 s₀ hs g, sub_self] at h3
  have h4 : cz 0 * (ehat E s₀ k₀ s₀ g - d1 s₀ * I1 g) = 0 := by linear_combination -h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hcz0
  · exact sub_eq_zero.mp h
end PositivityTheory.Rg.Sw.AbsSt.Vac
