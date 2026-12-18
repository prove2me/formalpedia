-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_covering
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:56:39.435977+00:00
-- url     : https://prove2.me/submissions/a8865411-20a9-47de-9979-f333adc03b73

import Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts
import Theorems.hex_22.hex_ac.Thm_NatInvMeasMWU_claim_5_3_2_no_homtervals

set_option autoImplicit false

open Set

namespace CovAux
open NatInvMeasMWU

theorem F_cont (a b : ℝ) : Continuous (Fconj a b) := by
  unfold Fconj
  have : Continuous fun y : ℝ => Real.exp (-a * y) + 1 := by fun_prop
  exact (continuous_id.add continuous_const).sub
    (continuous_const.div this fun y => by positivity)

theorem step {f : ℝ → ℝ} {I X Y : Set ℝ} {k : ℕ} (hX : X ⊆ f^[k] '' I) (hY : Y ⊆ f '' X) :
    Y ⊆ f^[k + 1] '' I := by
  rw [Function.iterate_succ', image_comp]
  exact hY.trans (image_mono hX)

/-- first non-injectivity time -/
theorem first_noninj {f : ℝ → ℝ} (hf : Continuous f) (I : Set ℝ) (hI : IsPreconnected I)
    (h : ∃ n : ℕ, ¬ InjOn f^[n] I) :
    ∃ k : ℕ, OrdConnected (f^[k] '' I) ∧ ¬ InjOn f (f^[k] '' I) := by
  classical
  let m := Nat.find h
  have hm : ¬ InjOn f^[m] I := Nat.find_spec h
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact hm (fun x _ y _ hxy => hxy)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hinj : InjOn f^[k] I := by
    have := Nat.find_min h (show k < m by omega)
    push Not at this
    exact this
  refine ⟨k, isPreconnected_iff_ordConnected.1 (hI.image _ (hf.iterate k).continuousOn), ?_⟩
  intro hF
  apply hm
  rw [hk, Function.iterate_succ']
  exact hF.comp hinj (mapsTo_image _ _)

end CovAux

open CovAux NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ u v : ℝ, Fconj a b (yr a) ≤ u → u < v → v ≤ Fconj a b (yl a) →
      ∃ k : ℕ, Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ⊆ (Fconj a b)^[k] '' Icc u v := by
  obtain ⟨hyl, hyr, h01, h1l, hlf, hf0, hr5, hFf, hm1, hm2, hm3, hK⟩ :=
    claim_5_3_2_core_facts a b ha₁ ha₂ hb₁ hb₂ h₂
  set F := Fconj a b with hFdef
  have hc := F_cont a b
  rw [← hFdef] at hc
  set p0 := F (yr a) with hp0
  set p5 := F (yl a) with hp5
  set p1 := F p5 with hp1
  have hFp0 : F p0 = yl a := by
    have := h₂; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at this
    exact this
  have hFp1 : F p1 = yf a b := by
    have := h₃; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at this
    exact this
  have hlr : yl a < yr a := by linarith
  have hNH := claim_5_3_2_no_homtervals a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  have hcI : ∀ s t : ℝ, ContinuousOn F (Icc s t) := fun s t => hc.continuousOn
  -- non-injectivity of F on an ord-connected set
  have G1 : ∀ J : Set ℝ, ¬ InjOn F J →
      ∃ x1 ∈ J, ∃ x2 ∈ J, ∃ x3 ∈ J, yl a < x1 ∧ (x2 < yl a ∨ yr a < x2) ∧ x3 < yr a := by
    intro J hJ
    have e1 : ∃ x1 ∈ J, yl a < x1 := by
      by_contra hn; push Not at hn
      exact hJ (hm1.injOn.mono fun x hx => hn x hx)
    have e2 : ∃ x2 ∈ J, (x2 < yl a ∨ yr a < x2) := by
      by_contra hn; push Not at hn
      exact hJ (hm2.injOn.mono fun x hx => (hn x hx))
    have e3 : ∃ x3 ∈ J, x3 < yr a := by
      by_contra hn; push Not at hn
      exact hJ (hm3.injOn.mono fun x hx => hn x hx)
    obtain ⟨x1, h1, i1⟩ := e1
    obtain ⟨x2, h2, i2⟩ := e2
    obtain ⟨x3, h3, i3⟩ := e3
    exact ⟨x1, h1, x2, h2, x3, h3, i1, i2, i3⟩
  -- chase steps
  have C_p0 : ∀ w, p0 < w → ∃ w', yl a < w' ∧ Icc (yl a) w' ⊆ F '' Icc p0 w := by
    intro w hw
    set w'' := min w (yl a)
    have hw'' : p0 < w'' := lt_min hw (h01.trans h1l)
    have hle : w'' ≤ yl a := min_le_right _ _
    refine ⟨F w'', ?_, ?_⟩
    · rw [← hFp0]
      exact hm1 (show p0 ∈ Iic (yl a) from (h01.trans h1l).le) hle hw''
    · rw [← hFp0]
      exact (intermediate_value_Icc hw''.le (hcI _ _)).trans
        (image_mono (Icc_subset_Icc le_rfl (min_le_left _ _)))
  have C_yl : ∀ w, yl a < w → ∃ w', w' < p5 ∧ Icc w' p5 ⊆ F '' Icc (yl a) w := by
    intro w hw
    set w'' := min w (yr a)
    have hw'' : yl a < w'' := lt_min hw hlr
    refine ⟨F w'', ?_, ?_⟩
    · exact hm2 ⟨le_rfl, hlr.le⟩ ⟨hw''.le, min_le_right _ _⟩ hw''
    · exact (intermediate_value_Icc' hw''.le (hcI _ _)).trans
        (image_mono (Icc_subset_Icc le_rfl (min_le_left _ _)))
  have C_p5 : ∀ w, w < p5 → ∃ w', w' < p1 ∧ Icc w' p1 ⊆ F '' Icc w p5 := by
    intro w hw
    set w'' := max w (yr a)
    have hw'' : w'' < p5 := max_lt hw hr5
    refine ⟨F w'', ?_, ?_⟩
    · exact hm3 (show yr a ≤ w'' from le_max_right _ _)
        (show p5 ∈ Ici (yr a) from hr5.le) hw''
    · exact (intermediate_value_Icc hw''.le (hcI _ _)).trans
        (image_mono (Icc_subset_Icc (le_max_left _ _) le_rfl))
  have C_p1 : ∀ w, w < p1 → ∃ w', w' < yf a b ∧ Icc w' (yf a b) ⊆ F '' Icc w p1 := by
    intro w hw
    set w'' := max w p0
    have hw'' : w'' < p1 := max_lt hw h01
    refine ⟨F w'', ?_, ?_⟩
    · rw [← hFp1]
      exact hm1 (show w'' ∈ Iic (yl a) from (hw''.trans h1l).le)
        (show p1 ∈ Iic (yl a) from h1l.le) hw''
    · rw [← hFp1]
      exact (intermediate_value_Icc hw''.le (hcI _ _)).trans
        (image_mono (Icc_subset_Icc (le_max_left _ _) le_rfl))
  -- final three steps
  have Fin : ∀ (I : Set ℝ) (k : ℕ), Icc (yf a b) (yr a) ⊆ F^[k] '' I →
      Icc p0 p5 ⊆ F^[k + 1 + 1 + 1] '' I := by
    intro I k hk
    have i1 := intermediate_value_Icc' (show yf a b ≤ yr a by linarith) (hcI (yf a b) (yr a))
    rw [hFf] at i1
    have s1 : Icc p0 (yl a) ⊆ F^[k + 1] '' I := step hk
      ((Icc_subset_Icc le_rfl hlf.le).trans i1)
    have i2 := intermediate_value_Icc (h01.trans h1l).le (hcI p0 (yl a))
    rw [hFp0] at i2
    have s2 : Icc (yl a) (yr a) ⊆ F^[k + 1 + 1] '' I := step s1
      ((Icc_subset_Icc le_rfl hr5.le).trans i2)
    exact step s2 (intermediate_value_Icc' hlr.le (hcI _ _))
  -- the fixed point step
  have Fix : ∀ u, p0 ≤ u → u < yf a b → ∃ k, Icc (yf a b) (yr a) ⊆ F^[k] '' Icc u (yf a b) := by
    intro u hu huf
    obtain ⟨k, hJc, hJ⟩ := first_noninj hc (Icc u (yf a b)) isPreconnected_Icc
      (hNH u (yf a b) hu huf (by linarith))
    have hfJ : yf a b ∈ F^[k] '' Icc u (yf a b) :=
      ⟨yf a b, ⟨huf.le, le_rfl⟩, Function.iterate_fixed hFf k⟩
    obtain ⟨x1, -, x2, h2, x3, -, -, i2, -⟩ := G1 _ hJ
    rcases i2 with i2 | i2
    · have hsub : Icc (yl a) (yf a b) ⊆ F^[k] '' Icc u (yf a b) :=
        (Icc_subset_Icc i2.le le_rfl).trans (hJc.out h2 hfJ)
      have i1 := intermediate_value_Icc' hlf.le (hcI (yl a) (yf a b))
      rw [hFf] at i1
      exact ⟨k + 1, step hsub ((Icc_subset_Icc le_rfl hr5.le).trans i1)⟩
    · exact ⟨k, (Icc_subset_Icc le_rfl i2.le).trans (hJc.out hfJ h2)⟩
  -- left neighbourhood of yf ⇒ covering
  have FromYf : ∀ (I : Set ℝ) (k : ℕ) (w : ℝ), w < yf a b → Icc w (yf a b) ⊆ F^[k] '' I →
      ∃ k', Icc p0 p5 ⊆ F^[k'] '' I := by
    intro I k w hw hk
    obtain ⟨j, hj⟩ := Fix (max w p0) (le_max_right _ _) (max_lt hw (by linarith))
    have hk' : Icc (max w p0) (yf a b) ⊆ F^[k] '' I :=
      (Icc_subset_Icc (le_max_left _ _) le_rfl).trans hk
    have : Icc (yf a b) (yr a) ⊆ F^[j + k] '' I := by
      rw [Function.iterate_add, image_comp]
      exact hj.trans (image_mono hk')
    exact ⟨_, Fin I _ this⟩
  intro u v hu huv hv
  set I := Icc u v
  obtain ⟨k, hJc, hJ⟩ := first_noninj hc I isPreconnected_Icc (hNH u v hu huv hv)
  obtain ⟨x1, h1, x2, h2, x3, h3, i1, i2, i3⟩ := G1 _ hJ
  -- left neighbourhood of p5 ⇒ yf
  have FromP5 : ∀ (k : ℕ) (w : ℝ), w < p5 → Icc w p5 ⊆ F^[k] '' I →
      ∃ k', Icc p0 p5 ⊆ F^[k'] '' I := by
    intro k w hw hk
    obtain ⟨w1, hw1, hs1⟩ := C_p5 w hw
    obtain ⟨w2, hw2, hs2⟩ := C_p1 w1 hw1
    exact FromYf I (k + 1 + 1) w2 hw2 (step (step hk hs1) hs2)
  rcases i2 with i2 | i2
  · -- J ⊇ [x2, yl]
    have hsub : Icc x2 (yl a) ⊆ F^[k] '' I := (Icc_subset_Icc le_rfl i1.le).trans (hJc.out h2 h1)
    have himg : Icc (F x2) p5 ⊆ F '' Icc x2 (yl a) := intermediate_value_Icc i2.le (hcI _ _)
    exact FromP5 (k + 1) (F x2) (hm1 (show x2 ∈ Iic (yl a) from i2.le) (show yl a ∈ Iic (yl a) from le_refl (yl a)) i2)
      (step hsub himg)
  · -- J ⊇ [yr, x2]
    have hsub : Icc (yr a) x2 ⊆ F^[k] '' I := (Icc_subset_Icc i3.le le_rfl).trans (hJc.out h3 h2)
    have himg : Icc p0 (F x2) ⊆ F '' Icc (yr a) x2 := intermediate_value_Icc i2.le (hcI _ _)
    have hp0x : p0 < F x2 := hm3 (show yr a ∈ Ici (yr a) from le_refl (yr a))
      (show x2 ∈ Ici (yr a) from i2.le) i2
    obtain ⟨w1, hw1, hs1⟩ := C_p0 (F x2) hp0x
    obtain ⟨w2, hw2, hs2⟩ := C_yl w1 hw1
    exact FromP5 (k + 1 + 1 + 1) w2 hw2 (step (step (step hsub himg) hs1) hs2)
