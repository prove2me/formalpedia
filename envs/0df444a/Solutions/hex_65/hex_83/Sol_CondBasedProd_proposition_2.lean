-- Prove2me | solution 1 for CondBasedProd.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T06:06:52.561874+00:00
-- url     : https://prove2.me/submissions/fd561506-0a26-4fe0-9dd4-5b401c6626b3

import Mathlib
import Definitions.hex_ca.hex_a8.Def_CondBasedProd_Policy
import Theorems.hex_bf.hex_8c.Thm_CondBasedProd_lemma_1
import Theorems.hex_17.hex_c1.Thm_CondBasedProd_proposition_1

open Set Filter

namespace CondBasedProdProp2

open CondBasedProd

private noncomputable def ham (M : Model) (y : ℝ) : ℝ :=
  sSup ((fun s => M.r s - M.f s * y) '' Icc 0 M.sbar)

private lemma f_nonneg {M : Model} {s : ℝ} (hs : s ∈ Icc 0 M.sbar) : 0 ≤ M.f s := by
  rw [← M.f_zero]; exact M.f_mono ⟨le_rfl, M.sbar_pos.le⟩ hs hs.1

private lemma isGreatest_ham (M : Model) (lam d : ℝ) :
    IsGreatest ((fun s => M.r s - lam * M.f s * d) '' Icc 0 M.sbar) (ham M (lam * d)) := by
  have hne : (Icc 0 M.sbar).Nonempty := ⟨0, le_rfl, M.sbar_pos.le⟩
  have hcont : ContinuousOn (fun s => M.r s - M.f s * (lam * d)) (Icc 0 M.sbar) :=
    M.r_cont.sub (M.f_cont.mul continuousOn_const)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hgr : IsGreatest ((fun s => M.r s - M.f s * (lam * d)) '' Icc 0 M.sbar)
      (M.r s₀ - M.f s₀ * (lam * d)) :=
    ⟨⟨s₀, hs₀, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩
  have heq : ham M (lam * d) = M.r s₀ - M.f s₀ * (lam * d) := hgr.csSup_eq
  have himg : (fun s => M.r s - lam * M.f s * d) '' Icc 0 M.sbar =
      (fun s => M.r s - M.f s * (lam * d)) '' Icc 0 M.sbar := by
    congr 1; ext s; ring
  rw [himg, heq]; exact hgr

private lemma ham_antitone (M : Model) : Antitone (ham M) := by
  intro y₁ y₂ hy
  have hgr₁ := isGreatest_ham M 1 y₁
  have hgr₂ := isGreatest_ham M 1 y₂
  simp only [one_mul] at hgr₁ hgr₂
  obtain ⟨s, hs, hs₂⟩ := hgr₂.1
  have hs₁ : M.r s - M.f s * y₁ ≤ ham M y₁ := hgr₁.2 ⟨s, hs, rfl⟩
  have hmul : M.f s * y₁ ≤ M.f s * y₂ := mul_le_mul_of_nonneg_left hy (f_nonneg hs)
  linarith

private lemma r_zero_le_ham (M : Model) (y : ℝ) : M.r 0 ≤ ham M y := by
  have hgr := isGreatest_ham M 1 y
  simp only [one_mul] at hgr
  have h0 := hgr.2 ⟨0, ⟨le_rfl, M.sbar_pos.le⟩, rfl⟩
  simpa [M.f_zero] using h0

end CondBasedProdProp2

open CondBasedProd

theorem solution (M : Model) (lam : ℝ) (hlam : 0 ≤ lam) (x : ℕ) (hx : x < M.ξ) :
    MonotoneOn (delta M lam x) (Ici 0) := by
  have hHJB := (lemma_1 M lam hlam).1
  have hder_opt : ∀ y < M.ξ, ∀ τ, 0 ≤ τ →
      HasDerivWithinAt (optValue M lam y)
        (CondBasedProdProp2.ham M (lam * delta M lam y τ)) (Ici 0) τ := fun y hy τ hτ => by
    obtain ⟨v, hv_gr, hv_der⟩ := hHJB.2.1 y hy τ hτ
    have heq : v = CondBasedProdProp2.ham M (lam * delta M lam y τ) :=
      hv_gr.unique (CondBasedProdProp2.isGreatest_ham M lam (delta M lam y τ))
    rwa [← heq]
  by_cases hlast : x + 1 = M.ξ
  · have hder : ∀ τ, 0 ≤ τ → HasDerivWithinAt (delta M lam x)
        (CondBasedProdProp2.ham M (lam * delta M lam x τ) - M.r 0) (Ici 0) τ := fun τ hτ => by
      have hξ : HasDerivWithinAt (optValue M lam (x + 1)) (M.r 0) (Ici 0) τ := by
        rw [hlast]; exact hHJB.2.2 τ hτ
      exact (hder_opt x hx τ hτ).sub hξ
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun τ hτ => (hder τ hτ).continuousWithinAt)
      (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset)
      (fun τ _ => sub_nonneg.mpr (CondBasedProdProp2.r_zero_le_ham M _))
  · have hx2 : x + 2 ≤ M.ξ := by omega
    have hder : ∀ τ, 0 ≤ τ → HasDerivWithinAt (delta M lam x)
        (CondBasedProdProp2.ham M (lam * delta M lam x τ) -
          CondBasedProdProp2.ham M (lam * delta M lam (x + 1) τ)) (Ici 0) τ := fun τ hτ =>
      (hder_opt x hx τ hτ).sub (hder_opt (x + 1) (by omega) τ hτ)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun τ hτ => (hder τ hτ).continuousWithinAt)
      (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ => sub_nonneg.mpr (CondBasedProdProp2.ham_antitone M
        (mul_le_mul_of_nonneg_left (proposition_1 M lam hlam x hx2 τ (interior_subset hτ)) hlam)))
