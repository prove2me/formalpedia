-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.sideProb_scale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:18:48.675747+00:00
-- url     : https://prove2.me/submissions/a08d44bd-3ba1-402f-816d-e8c517316a14

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb
import Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum

namespace OfflineStochMatch.Attenuation.ScaleAux

open OfflineStochMatch.Attenuation

variable {E : Type} [DecidableEq E]

/-- `Φ s m x = Σ_{F ⊆ s, |F| + m ≤ n} ∏_F x c ∏_{s \ F} (1 - x u)`. -/
noncomputable def Phi (u c : E → ℝ) (n : ℕ∞) (s : Finset E) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ F ∈ s.powerset.filter (fun F => (F.card : ℕ∞) + m ≤ n),
    (∏ f ∈ F, x * c f) * ∏ f ∈ s \ F, (1 - x * u f)

lemma Phi_empty (u c : E → ℝ) (n : ℕ∞) (m : ℕ) (x : ℝ) :
    Phi u c n ∅ m x = if (m : ℕ∞) ≤ n then 1 else 0 := by
  unfold Phi
  rw [Finset.powerset_empty]
  by_cases h : (m : ℕ∞) ≤ n
  · rw [Finset.filter_singleton, if_pos (by simpa using h), if_pos h]; simp
  · rw [Finset.filter_singleton, if_neg (by simpa using h), if_neg h]; simp

lemma Phi_insert (u c : E → ℝ) (n : ℕ∞) (s : Finset E) (g : E) (hg : g ∉ s) (m : ℕ) (x : ℝ) :
    Phi u c n (insert g s) m x = (1 - x * u g) * Phi u c n s m x + x * c g * Phi u c n s (m + 1) x := by
  unfold Phi
  rw [Finset.powerset_insert, Finset.filter_union, Finset.sum_union]
  · congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F hF
      rw [Finset.mem_filter, Finset.mem_powerset] at hF
      have hgF : g ∉ F := fun h => hg (hF.1 h)
      have : insert g s \ F = insert g (s \ F) := by
        rw [Finset.insert_sdiff_of_notMem _ hgF]
      rw [this, Finset.prod_insert (by simp [hg])]
      ring
    · rw [Finset.filter_image, Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr
        · ext F
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have hgF : g ∉ F := fun h => hg (h1 h)
            rw [Finset.card_insert_of_notMem hgF] at h2
            push_cast at h2 ⊢
            rw [add_assoc, add_comm (1 : ℕ∞)] at h2
            exact h2
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have hgF : g ∉ F := fun h => hg (h1 h)
            rw [Finset.card_insert_of_notMem hgF]
            push_cast at h2 ⊢
            rw [add_assoc, add_comm (1 : ℕ∞)]
            exact h2
        · intro F hF
          rw [Finset.mem_filter, Finset.mem_powerset] at hF
          have hgF : g ∉ F := fun h => hg (hF.1 h)
          rw [Finset.prod_insert hgF]
          have : insert g s \ insert g F = s \ F := by
            rw [Finset.insert_sdiff_insert]
            exact Finset.sdiff_insert_of_notMem hg F
          rw [this]; ring
      · intro F hF F' hF' h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at hF hF'
        have hgF : g ∉ F := fun h => hg (hF.1 h)
        have hgF' : g ∉ F' := fun h => hg (hF'.1 h)
        rw [← Finset.erase_insert hgF, ← Finset.erase_insert hgF']
        exact congrArg (fun S => Finset.erase S g) h
  · rw [Finset.disjoint_left]
    intro F h1 h2
    rw [Finset.mem_filter, Finset.mem_powerset] at h1
    rw [Finset.mem_filter, Finset.mem_image] at h2
    obtain ⟨F', _, rfl⟩ := h2.1
    exact hg (h1.1 (Finset.mem_insert_self g F'))

/-- Basic shape facts: `0 ≤ Φ(m+1) ≤ Φ(m) ≤ 1`, given per-edge masses `0 ≤ x c ≤ x u ≤ 1`. -/
lemma Phi_basic (u c : E → ℝ) (n : ℕ∞) (x : ℝ) (hc0 : ∀ f, 0 ≤ x * c f)
    (_hcu : ∀ f, x * c f ≤ x * u f) (hu1 : ∀ f, x * u f ≤ 1) (s : Finset E) :
    ∀ m : ℕ, 0 ≤ Phi u c n s (m + 1) x ∧ Phi u c n s (m + 1) x ≤ Phi u c n s m x := by
  induction s using Finset.induction_on with
  | empty =>
    intro m
    rw [Phi_empty, Phi_empty]
    refine ⟨by split_ifs <;> norm_num, ?_⟩
    by_cases h1 : ((m + 1 : ℕ) : ℕ∞) ≤ n
    · have h2 : (m : ℕ∞) ≤ n := le_trans (by exact_mod_cast Nat.le_succ m) h1
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; split_ifs <;> norm_num
  | insert g s hg ih =>
    intro m
    rw [Phi_insert u c n s g hg, Phi_insert u c n s g hg]
    obtain ⟨a1, a2⟩ := ih m
    obtain ⟨b1, b2⟩ := ih (m + 1)
    have k1 : 0 ≤ 1 - x * u g := by linarith [hu1 g]
    refine ⟨?_, ?_⟩
    · have := mul_nonneg k1 a1
      have := mul_nonneg (hc0 g) b1
      linarith
    · have := mul_le_mul_of_nonneg_left a2 k1
      have := mul_le_mul_of_nonneg_left b2 (hc0 g)
      linarith

/-- Monotonicity: `Φ` decreases when every edge's failure mass `x c` and success mass
`x (u - c)` increase. -/
lemma Phi_mono (u c u' c' : E → ℝ) (n : ℕ∞) (x x' : ℝ)
    (hc0 : ∀ f, 0 ≤ x * c f) (_hcu : ∀ f, x * c f ≤ x * u f) (hu1 : ∀ f, x * u f ≤ 1)
    (hc0' : ∀ f, 0 ≤ x' * c' f) (hcu' : ∀ f, x' * c' f ≤ x' * u' f) (hu1' : ∀ f, x' * u' f ≤ 1)
    (hcc : ∀ f, x * c f ≤ x' * c' f)
    (hss : ∀ f, x * u f - x * c f ≤ x' * u' f - x' * c' f) (s : Finset E) :
    ∀ m : ℕ, Phi u' c' n s m x' ≤ Phi u c n s m x := by
  induction s using Finset.induction_on with
  | empty => intro m; rw [Phi_empty, Phi_empty]
  | insert g s hg ih =>
    intro m
    rw [Phi_insert u c n s g hg, Phi_insert u' c' n s g hg]
    obtain ⟨a1, a2⟩ := Phi_basic u' c' n x' hc0' hcu' hu1' s m
    have a0 : 0 ≤ Phi u' c' n s m x' := le_trans a1 a2
    have i1 := ih m
    have i2 := ih (m + 1)
    have hcg := hcc g; have hsg := hss g
    have k : 0 ≤ 1 - x * u g := by linarith [hu1 g]
    have e1 : (1 - x' * u' g) * Phi u' c' n s m x' + x' * c' g * Phi u' c' n s (m + 1) x'
        ≤ (1 - x * u g) * Phi u' c' n s m x' + x * c g * Phi u' c' n s (m + 1) x' := by
      nlinarith [mul_le_mul_of_nonneg_right hsg a0,
        mul_le_mul_of_nonneg_right hcg (sub_nonneg.2 a2)]
    have e2 := mul_le_mul_of_nonneg_left i1 k
    have e3 := mul_le_mul_of_nonneg_left i2 (hc0 g)
    linarith

end OfflineStochMatch.Attenuation.ScaleAux

namespace OfflineStochMatch.Attenuation.ScaleAux
open OfflineStochMatch.Attenuation

theorem sideProb_eq_Phi {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (e : E) (r : V) (x : ℝ) :
    sideProb G p t y aT e r x =
      Phi (fun f => y f * attProb aT p y f) (fun f => y f * attProb aT p y f * (1 - p f)) (t r)
        (otherIncident G e r) 1 x := by
  rw [sideProb_eq_sum]
  unfold Phi
  push_cast
  apply Finset.sum_congr rfl
  intro F _
  congr 1
  · apply Finset.prod_congr rfl; intro f _; ring
  · apply Finset.prod_congr rfl; intro f _; ring

lemma att_facts (aT : ℝ → ℝ) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (z z' : ℝ)
    (hz' : 0 ≤ z') (hzz : z' ≤ z) (hz1 : z ≤ 1) :
    0 ≤ aT z ∧ aT z ≤ 1 ∧ aT z ≤ aT z' := by
  rcases haT with rfl | rfl
  · unfold expAtt
    refine ⟨(Real.exp_pos _).le, ?_, ?_⟩
    · rw [Real.exp_le_one_iff]; linarith
    · exact Real.exp_le_exp.2 (by linarith)
  · unfold linAtt
    refine ⟨by linarith, by linarith, by linarith⟩

end OfflineStochMatch.Attenuation.ScaleAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.ScaleAux in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V)
    (Z u : ℝ) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    sideProb G p t (fun f => Z * y f) aT e r u ≤ sideProb G p t y aT e r (Z * u) := by
  rw [sideProb_eq_Phi, sideProb_eq_Phi]
  have hA : ∀ f, 0 ≤ attProb aT p (fun f => Z * y f) f ∧ attProb aT p (fun f => Z * y f) f ≤ 1 ∧
      attProb aT p y f ≤ attProb aT p (fun f => Z * y f) f ∧ 0 ≤ attProb aT p y f ∧
      attProb aT p y f ≤ 1 := by
    intro f
    unfold attProb
    have h0 := (hp f).1; have h1 := (hp f).2; have h2 := (hy f).1; have h3 := (hy f).2
    have hpy0 : 0 ≤ p f * y f := mul_nonneg h0 h2
    have hpy1 : p f * y f ≤ 1 := by nlinarith
    have hz0 : 0 ≤ p f * (Z * y f) := by positivity
    have hz1 : p f * (Z * y f) ≤ p f * y f := by
      have : Z * y f ≤ y f := by nlinarith
      exact mul_le_mul_of_nonneg_left this h0
    obtain ⟨b0, b1, -⟩ := att_facts aT haT (p f * (Z * y f)) (p f * (Z * y f)) hz0 le_rfl
      (le_trans hz1 hpy1)
    obtain ⟨c0, c1, c2⟩ := att_facts aT haT (p f * y f) (p f * (Z * y f)) hz0 hz1 hpy1
    exact ⟨b0, b1, c2, c0, c1⟩
  apply Phi_mono
  · intro f
    obtain ⟨-, -, -, a0, -⟩ := hA f
    have := (hy f).1; have := (hp f).2
    have : 0 ≤ 1 - p f := by linarith
    positivity
  · intro f
    obtain ⟨-, -, -, a0, -⟩ := hA f
    have := (hy f).1; have := (hp f).1
    have hxy : 0 ≤ Z * u * (y f * attProb aT p y f) := by positivity
    nlinarith
  · intro f
    obtain ⟨-, -, -, a0, a1⟩ := hA f
    have := (hy f).1; have := (hy f).2
    have q1 : y f * attProb aT p y f ≤ 1 := by nlinarith
    have q2 : Z * u ≤ 1 := by nlinarith
    have q3 : 0 ≤ y f * attProb aT p y f := by positivity
    nlinarith [mul_le_mul q2 q1 q3 zero_le_one]
  · intro f
    obtain ⟨b0, -, -, -, -⟩ := hA f
    have := (hy f).1; have := (hp f).2
    have : 0 ≤ 1 - p f := by linarith
    positivity
  · intro f
    obtain ⟨b0, -, -, -, -⟩ := hA f
    have := (hy f).1; have := (hp f).1
    have hxy : 0 ≤ u * (Z * y f * attProb aT p (fun f => Z * y f) f) := by positivity
    nlinarith
  · intro f
    obtain ⟨b0, b1, -, -, -⟩ := hA f
    have := (hy f).1; have := (hy f).2
    have q1 : Z * y f * attProb aT p (fun f => Z * y f) f ≤ 1 := by
      have : Z * y f ≤ 1 := by nlinarith
      nlinarith
    have q3 : 0 ≤ Z * y f * attProb aT p (fun f => Z * y f) f := by positivity
    nlinarith [mul_le_mul hu1 q1 q3 zero_le_one]
  · intro f
    obtain ⟨-, -, c2, -, -⟩ := hA f
    have := (hy f).1; have := (hp f).2
    have : 0 ≤ 1 - p f := by linarith
    have hk : 0 ≤ Z * u * y f * (1 - p f) := by positivity
    have := mul_le_mul_of_nonneg_left c2 hk
    nlinarith
  · intro f
    obtain ⟨-, -, c2, -, -⟩ := hA f
    have := (hy f).1; have := (hp f).1
    have hk : 0 ≤ Z * u * y f * p f := by positivity
    have := mul_le_mul_of_nonneg_left c2 hk
    nlinarith

