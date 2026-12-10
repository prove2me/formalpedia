-- Prove2me | solution 1 for CondBasedProd.lambda_delta_increasing
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T06:06:57.426572+00:00
-- url     : https://prove2.me/submissions/97bdccb8-5152-4c13-a93f-0d7b3afd4677

import Mathlib
import Definitions.hex_ca.hex_a8.Def_CondBasedProd_Policy
import Theorems.hex_bf.hex_8c.Thm_CondBasedProd_lemma_1
import Theorems.hex_17.hex_c1.Thm_CondBasedProd_proposition_1

open Set Filter

namespace CondBasedProdLamDelta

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

private lemma nonpos_of_deriv_nonpos_when_nonneg {w w' : ℝ → ℝ}
    (hw0 : w 0 ≤ 0)
    (hder : ∀ t, 0 ≤ t → HasDerivWithinAt w (w' t) (Ici 0) t)
    (hcond : ∀ t, 0 ≤ t → 0 ≤ w t → w' t ≤ 0) :
    ∀ t, 0 ≤ t → w t ≤ 0 := by
  intro t₁ ht₁
  by_contra hpos; push Not at hpos
  let S : Set ℝ := {t ∈ Icc 0 t₁ | w t ≤ 0}
  have hcont : ContinuousOn w (Ici 0) := fun t ht => (hder t ht).continuousWithinAt
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, hw0⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ ht => ht.1.2⟩
  have hS_cl : IsClosed S :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 (fun h => by linarith [h ▸ ht₀_mem.2])
  have hpos_on : ∀ t ∈ Ioc t₀ t₁, 0 < w t := fun t ht => by
    by_contra hle; push Not at hle
    have htS : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd htS) ht.1
  have hanti : AntitoneOn w (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := w') (convex_Icc t₀ t₁)
      (hcont.mono fun t ht => ht₀_mem.1.1.trans ht.1)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hder t (ht₀_mem.1.1.trans ht.1.le)).mono (fun s hs => ht₀_mem.1.1.trans (interior_subset hs).1)
    · rw [interior_Icc] at ht
      exact hcond t (ht₀_mem.1.1.trans ht.1.le) (hpos_on t ⟨ht.1, ht.2.le⟩).le
  have hle := hanti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
  linarith [ht₀_mem.2]

end CondBasedProdLamDelta

open CondBasedProd

theorem solution (M : Model) (lam lam' : ℝ) (hlam : 0 ≤ lam) (hle : lam ≤ lam')
    (x : ℕ) (hx : x < M.ξ) (t : ℝ) (ht : 0 ≤ t) :
    lam * delta M lam x t ≤ lam' * delta M lam' x t := by
  have hlam' : 0 ≤ lam' := hlam.trans hle
  have hHJB := (lemma_1 M lam hlam).1
  have hHJB' := (lemma_1 M lam' hlam').1
  have hder_opt : ∀ l, 0 ≤ l → ∀ y < M.ξ, ∀ τ, 0 ≤ τ →
      HasDerivWithinAt (optValue M l y)
        (CondBasedProdLamDelta.ham M (l * delta M l y τ)) (Ici 0) τ := fun l hl y hy τ hτ => by
    obtain ⟨v, hv_gr, hv_der⟩ := (lemma_1 M l hl).1.2.1 y hy τ hτ
    have heq : v = CondBasedProdLamDelta.ham M (l * delta M l y τ) :=
      hv_gr.unique (CondBasedProdLamDelta.isGreatest_ham M l (delta M l y τ))
    rwa [← heq]
  suffices h : ∀ d : ℕ, d + 1 ≤ M.ξ → ∀ τ, 0 ≤ τ →
      lam * delta M lam (M.ξ - (d + 1)) τ ≤ lam' * delta M lam' (M.ξ - (d + 1)) τ by
    have h1 := h (M.ξ - (x + 1)) (by omega) t ht
    have h2 : M.ξ - (M.ξ - (x + 1) + 1) = x := by omega
    rwa [h2] at h1
  intro d; induction d with
  | zero =>
    intro h1 τ hτ
    set y : ℕ := M.ξ - 1
    let w : ℝ → ℝ := fun s => lam * delta M lam y s - lam' * delta M lam' y s
    let w' : ℝ → ℝ := fun s =>
      lam * (CondBasedProdLamDelta.ham M (lam * delta M lam y s) - M.r 0) -
      lam' * (CondBasedProdLamDelta.ham M (lam' * delta M lam' y s) - M.r 0)
    have hw0 : w 0 ≤ 0 := by
      dsimp only [w, delta]
      rw [hHJB.1 y (by omega), hHJB.1 (y + 1) (by omega), hHJB'.1 y (by omega), hHJB'.1 (y + 1) (by omega)]
      have hcm : 0 ≤ M.cm (y + 1) - M.cm y := sub_nonneg.mpr (M.cm_mono y (by omega))
      nlinarith
    have hw_der : ∀ s, 0 ≤ s → HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs => by
      have hξ1 : HasDerivWithinAt (optValue M lam (y + 1)) (M.r 0) (Ici 0) s := by
        rw [show y + 1 = M.ξ by omega]; exact hHJB.2.2 s hs
      have hξ2 : HasDerivWithinAt (optValue M lam' (y + 1)) (M.r 0) (Ici 0) s := by
        rw [show y + 1 = M.ξ by omega]; exact hHJB'.2.2 s hs
      exact ((hder_opt lam hlam y (by omega) s hs).sub hξ1).const_mul lam |>.sub
        (((hder_opt lam' hlam' y (by omega) s hs).sub hξ2).const_mul lam')
    have hw_cond : ∀ s, 0 ≤ s → 0 ≤ w s → w' s ≤ 0 := fun s _ hws => by
      have hge : lam' * delta M lam' y s ≤ lam * delta M lam y s := by dsimp only [w] at hws; linarith
      have hH_le := CondBasedProdLamDelta.ham_antitone M hge
      have hH_nn : 0 ≤ CondBasedProdLamDelta.ham M (lam' * delta M lam' y s) - M.r 0 :=
        sub_nonneg.mpr (CondBasedProdLamDelta.r_zero_le_ham M _)
      dsimp only [w']; nlinarith
    have hres := CondBasedProdLamDelta.nonpos_of_deriv_nonpos_when_nonneg hw0 hw_der hw_cond τ hτ
    dsimp only [w] at hres; linarith
  | succ d ih =>
    intro h2 τ hτ
    set y : ℕ := M.ξ - (d + 2)
    have hy_ih : ∀ s, 0 ≤ s → lam * delta M lam (y + 1) s ≤ lam' * delta M lam' (y + 1) s := fun s hs => by
      have h1 := ih (by omega) s hs
      have hEq : M.ξ - (d + 1) = y + 1 := by omega
      rwa [hEq] at h1
    let w : ℝ → ℝ := fun s => lam * delta M lam y s - lam' * delta M lam' y s
    let w' : ℝ → ℝ := fun s =>
      lam * (CondBasedProdLamDelta.ham M (lam * delta M lam y s) -
        CondBasedProdLamDelta.ham M (lam * delta M lam (y + 1) s)) -
      lam' * (CondBasedProdLamDelta.ham M (lam' * delta M lam' y s) -
        CondBasedProdLamDelta.ham M (lam' * delta M lam' (y + 1) s))
    have hw0 : w 0 ≤ 0 := by
      dsimp only [w, delta]
      rw [hHJB.1 y (by omega), hHJB.1 (y + 1) (by omega), hHJB'.1 y (by omega), hHJB'.1 (y + 1) (by omega)]
      have hcm : 0 ≤ M.cm (y + 1) - M.cm y := sub_nonneg.mpr (M.cm_mono y (by omega))
      nlinarith
    have hw_der : ∀ s, 0 ≤ s → HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs =>
      (((hder_opt lam hlam y (by omega) s hs).sub (hder_opt lam hlam (y + 1) (by omega) s hs)).const_mul lam).sub
        (((hder_opt lam' hlam' y (by omega) s hs).sub (hder_opt lam' hlam' (y + 1) (by omega) s hs)).const_mul lam')
    have hw_cond : ∀ s, 0 ≤ s → 0 ≤ w s → w' s ≤ 0 := fun s hs hws => by
      have hge : lam' * delta M lam' y s ≤ lam * delta M lam y s := by dsimp only [w] at hws; linarith
      have hH1 := CondBasedProdLamDelta.ham_antitone M hge
      have hH2 := CondBasedProdLamDelta.ham_antitone M (hy_ih s hs)
      have hprop1 := proposition_1 M lam' hlam' y (by omega) s hs
      have hH_nn : 0 ≤ CondBasedProdLamDelta.ham M (lam' * delta M lam' y s) -
          CondBasedProdLamDelta.ham M (lam' * delta M lam' (y + 1) s) :=
        sub_nonneg.mpr (CondBasedProdLamDelta.ham_antitone M (mul_le_mul_of_nonneg_left hprop1 hlam'))
      dsimp only [w']; nlinarith
    have hres := CondBasedProdLamDelta.nonpos_of_deriv_nonpos_when_nonneg hw0 hw_der hw_cond τ hτ
    dsimp only [w] at hres; linarith
