-- Prove2me | solution 1 for BernoulliPoA.lemma_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:26:33.591705+00:00
-- url     : https://prove2.me/submissions/a7f85197-433e-4958-bc0c-2ca91e98409a

import Mathlib
import Definitions.hex_7f.hex_a6.Def_BernoulliPoA_IsCostClass
import Definitions.hex_6f.hex_b7.Def_BernoulliPoA_prophetSmoothParams
import Definitions.hex_fe.hex_c8.Def_BernoulliPoA_gammaPr
import Definitions.hex_8d.hex_43.Def_BernoulliPoA_Psi
open scoped ENNReal
open BernoulliPoA

lemma EC1_binomExp_nonneg (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → 0 ≤ c k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (m : ℕ) : 0 ≤ binomExp c q m := by
  unfold binomExp
  apply mul_nonneg hq0
  apply Finset.sum_nonneg
  intro j _
  have : 0 ≤ 1 - q := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg this _))
    (hc _ (by omega))

lemma EC1_binomExp_zero (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → c k = 0) (q : ℝ) (m : ℕ) :
    binomExp c q m = 0 := by
  unfold binomExp
  rw [Finset.sum_eq_zero, mul_zero]
  intro j _
  rw [hc _ (by omega), mul_zero]

lemma EC1_key (q : ℝ) (hq : 0 < q) (t : (ℕ → ℝ) × ℕ × ℕ) (hk : 1 ≤ t.2.1) (hck : 0 < t.1 t.2.1)
    (ω : ℝ) (hω : 0 < ω) (γ : ℝ) :
    beta q t ω ≤ γ ↔ (1 / q) * t.2.1 * binomExp t.1 q (1 + t.2.2) ≤
      (γ / ω) * t.2.1 * t.1 t.2.1 + (1 - 1 / ω) * t.2.2 * binomExp t.1 q t.2.2 := by
  have hk' : (0:ℝ) < t.2.1 := by exact_mod_cast hk
  have e : beta q t ω - γ = (ω / (t.2.1 * t.1 t.2.1)) *
      ((1 / q) * t.2.1 * binomExp t.1 q (1 + t.2.2) -
        ((γ / ω) * t.2.1 * t.1 t.2.1 + (1 - 1 / ω) * t.2.2 * binomExp t.1 q t.2.2)) := by
    unfold beta
    field_simp
    ring
  have hpos : 0 < ω / (t.2.1 * t.1 t.2.1) := div_pos hω (mul_pos hk' hck)
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have := mul_pos hpos (sub_pos.mpr hc)
    linarith
  · intro h
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)
    linarith

theorem solution {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ((∃ c ∈ C, (∃ j, 1 ≤ j ∧ c j ≠ 0) ∧ ∃ k, 1 ≤ k ∧ c k = 0) →
      prophetSmoothParams C q = ∅ ∧ gammaPr C q = ⊤) ∧
    ((∀ c ∈ C, (∃ j, 1 ≤ j ∧ c j ≠ 0) → ∀ k, 1 ≤ k → 0 < c k) →
      gammaPr C q = ⨅ ω ∈ Set.Ici (1 : ℝ), Psi C q ω) := by
  constructor
  · rintro ⟨c, hc, ⟨j, hj1, hj⟩, ⟨k, hk1, hck⟩⟩
    have hempty : prophetSmoothParams C q = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h := hx.2.2.2 c hc k
      have hnn := EC1_binomExp_nonneg c (hC c hc).1 q hq0.le hq1
      have hk' : (0:ℝ) < k := by exact_mod_cast hk1
      have hall : ∀ m, binomExp c q m = 0 := by
        intro m
        induction m with
        | zero => simp [binomExp]
        | succ m ih =>
          have h1 := h m
          rw [hck, ih] at h1
          simp only [mul_zero, add_zero] at h1
          have h2 : 0 < 1 / q * (k:ℝ) := by positivity
          have h3 := hnn (1 + m)
          rw [add_comm m 1]
          nlinarith
      have hz := hall j
      unfold binomExp at hz
      have hsum : ∑ i ∈ Finset.range j, ((j - 1).choose i : ℝ) * q ^ i * (1 - q) ^ (j - 1 - i) * c (1 + i) = 0 := by
        rcases mul_eq_zero.mp hz with h0 | h0
        · exact absurd h0 hq0.ne'
        · exact h0
      have h1q : 0 ≤ 1 - q := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)) (pow_nonneg h1q _))
          ((hC c hc).1 _ (by omega)))).mp hsum (j - 1) (Finset.mem_range.mpr (by omega))
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hterm
      rw [show 1 + (j - 1) = j by omega] at hterm
      rcases mul_eq_zero.mp hterm with h0 | h0
      · exact absurd h0 (pow_ne_zero _ hq0.ne')
      · exact hj h0
    refine ⟨hempty, ?_⟩
    unfold gammaPr
    rw [hempty]
    simp
  · intro hpos
    apply le_antisymm
    · apply le_iInf₂
      intro ω hω
      have hω1 : (1:ℝ) ≤ ω := hω
      have hω0 : 0 < ω := by linarith
      by_cases hP : Psi C q ω = ⊤
      · rw [hP]; exact le_top
      · set γ : ℝ := (Psi C q ω).toReal with hγ
        have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg
        have hγe : ENNReal.ofReal γ = Psi C q ω := ENNReal.ofReal_toReal hP
        have hx : ((γ / ω, 1 - 1 / ω) : ℝ × ℝ) ∈ prophetSmoothParams C q := by
          have h1 : 1 / ω ≤ 1 := by rw [div_le_one hω0]; exact hω1
          have h2 : 0 < 1 / ω := by positivity
          refine ⟨div_nonneg hγ0 hω0.le, by show 0 ≤ 1 - 1 / ω; linarith,
            by show 1 - 1 / ω < 1; linarith, ?_⟩
          intro c hc k m
          show (1 / q) * k * binomExp c q (1 + m) ≤ (γ / ω) * k * c k + (1 - 1 / ω) * m * binomExp c q m
          have hnn := EC1_binomExp_nonneg c (hC c hc).1 q hq0.le hq1
          rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk
            have := hnn m
            have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
            have : 0 ≤ (1 - 1 / ω) * m * binomExp c q m :=
              mul_nonneg (mul_nonneg (by linarith) hm) this
            simpa using this
          · by_cases hz : ∃ j, 1 ≤ j ∧ c j ≠ 0
            · have ht : ((c, k, m) : (ℕ → ℝ) × ℕ × ℕ) ∈ triples C := ⟨hc, hz, hk⟩
              have hle : ENNReal.ofReal (beta q (c, k, m) ω) ≤ ENNReal.ofReal γ := by
                rw [hγe]
                unfold Psi
                exact le_iSup₂ (f := fun t (_ : t ∈ triples C) => ENNReal.ofReal (beta q t ω)) (c, k, m) ht
              have hb := (ENNReal.ofReal_le_ofReal_iff hγ0).mp hle
              exact (EC1_key q hq0 (c, k, m) hk (hpos c hc hz k hk) ω hω0 γ).mp hb
            · push_neg at hz
              rw [EC1_binomExp_zero c hz, EC1_binomExp_zero c hz, hz k hk]
              simp
        unfold gammaPr
        refine le_trans (iInf₂_le _ hx) ?_
        rw [← hγe]
        apply ENNReal.ofReal_le_ofReal
        apply le_of_eq
        show γ / ω / (1 - (1 - 1 / ω)) = γ
        field_simp
        ring
    · unfold gammaPr
      apply le_iInf₂
      intro x hx
      obtain ⟨hlam, hmu0, hmu1, h28⟩ := hx
      have hmu : 0 < 1 - x.2 := by linarith
      set ω : ℝ := 1 / (1 - x.2) with hω
      have hω1 : 1 ≤ ω := by
        rw [hω, le_div_iff₀ hmu]; linarith
      have hω0 : 0 < ω := by linarith
      refine le_trans (iInf₂_le ω hω1) ?_
      unfold Psi
      apply iSup₂_le
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      rw [EC1_key q hq0 t ht.2.2 (hpos t.1 ht.1 ht.2.1 _ ht.2.2) ω hω0]
      have e1 : x.1 / (1 - x.2) / ω = x.1 := by rw [hω]; field_simp
      have e2 : 1 - 1 / ω = x.2 := by rw [hω]; field_simp; ring
      rw [e1, e2]
      exact h28 t.1 ht.1 t.2.1 t.2.2
