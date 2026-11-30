-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:01:48.603864+00:00
-- url     : https://prove2.me/submissions/be03e691-867b-4256-b9c0-148d6a71f6a6

import Mathlib
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction
import Theorems.hex_fd.hex_05.Thm_ParityBarrier563_Trilinear_lemma_3_1
import Theorems.hex_c0.hex_df.Thm_ParityBarrier563_Trilinear_restrExpect_avg_restrict
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ParityBarrier563.Trilinear
namespace L3BAux

section General
variable {W : Type} [Fintype W] [DecidableEq W]

lemma isCNF_true' (b : ℕ) : IsCNF b (fun _ : W → Bool => true) :=
  ⟨∅, le_top, by simp, by simp⟩

lemma corr_set_bdd (b : ℕ) (ψ : RealFn W) :
    BddAbove ((fun J : BoolFn W => |avg (fun x => ψ x * ind J x)|) '' {J | IsCNF b J}) :=
  (Set.toFinite _).bddAbove

lemma le_corr {b : ℕ} {ψ : RealFn W} {J : BoolFn W} (hJ : IsCNF b J) :
    |avg (fun x => ψ x * ind J x)| ≤ corr b ψ :=
  le_csSup (corr_set_bdd b ψ) ⟨J, hJ, rfl⟩

lemma corr_le {b : ℕ} {ψ : RealFn W} {c : ℝ}
    (h : ∀ J : BoolFn W, IsCNF b J → |avg (fun x => ψ x * ind J x)| ≤ c) : corr b ψ ≤ c := by
  apply csSup_le (Set.Nonempty.image _ ⟨fun _ => true, isCNF_true' b⟩)
  rintro _ ⟨J, hJ, rfl⟩
  exact h J hJ

lemma sizeB_nonneg' (b : ℕ) (F : RealFn W) : 0 ≤ sizeB b F := by
  unfold sizeB
  apply Real.sInf_nonneg
  rintro r ⟨N, a, J, -, -, rfl⟩
  exact Finset.sum_nonneg (fun j _ => abs_nonneg _)

lemma avg_abs_le_one {f : RealFn W} (hf : ∀ x, |f x| ≤ 1) : |avg f| ≤ 1 := by
  unfold avg
  have hc : (0 : ℝ) < (Fintype.card (W → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [abs_div, abs_of_pos hc, div_le_one hc]
  calc |∑ z, f z| ≤ ∑ z, |f z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : W → Bool, (1 : ℝ) := Finset.sum_le_sum (fun z _ => hf z)
    _ = _ := by simp

lemma avg_lin (g : RealFn W) {N : ℕ} (a : Fin N → ℝ) (J : Fin N → BoolFn W) :
    avg (fun x => g x * ∑ j, a j * ind (J j) x) = ∑ j, a j * avg (fun x => g x * ind (J j) x) := by
  simp only [avg]
  simp_rw [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

lemma rep_exists {b : ℕ} (hb : 1 ≤ b) (F : RealFn W) :
    ∃ r, r ∈ {r : ℝ | ∃ (N : ℕ) (c : Fin N → ℝ) (J : Fin N → BoolFn W),
      (∀ j, IsCNF b (J j)) ∧ (∀ x, F x = ∑ j, c j * ind (J j) x) ∧ r = ∑ j, |c j|} := by
  classical
  let e := Fintype.equivFin (W → Bool)
  let pt : (W → Bool) → BoolFn W := fun y x => decide (x = y)
  have hpt : ∀ y, IsCNF b (pt y) := by
    intro y
    refine ⟨Finset.univ.image (fun v => ({(v, y v)} : LitSet W)), le_top, ?_, ?_⟩
    · intro C hC
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hC
      simp [width]; exact hb
    · intro x
      simp only [pt, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, ClauseSat, Finset.mem_singleton,
        exists_eq_left]
      exact ⟨fun h v => by rw [h], fun h => funext h⟩
  refine ⟨_, Fintype.card (W → Bool), fun j => F (e.symm j), fun j => pt (e.symm j),
    fun j => hpt _, fun x => ?_, rfl⟩
  rw [Equiv.sum_comp e.symm (fun y => F y * ind (pt y) x)]
  simp only [ind, pt, decide_eq_true_eq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ x]; simp

lemma abs_avg_le_sizeB {b : ℕ} (hb : 1 ≤ b) {g F : RealFn W} {ε : ℝ} (hε : 0 ≤ ε)
    (hg : corr b g ≤ ε) : |avg (fun x => g x * F x)| ≤ ε * sizeB b F := by
  have hall : ∀ r ∈ {r : ℝ | ∃ (N : ℕ) (c : Fin N → ℝ) (J : Fin N → BoolFn W),
      (∀ j, IsCNF b (J j)) ∧ (∀ x, F x = ∑ j, c j * ind (J j) x) ∧ r = ∑ j, |c j|},
      |avg (fun x => g x * F x)| ≤ ε * r := by
    rintro r ⟨N, c, J, hJ, hF, rfl⟩
    have : (fun x => g x * F x) = (fun x => g x * ∑ j, c j * ind (J j) x) := by
      funext x; rw [hF x]
    rw [this, avg_lin, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul, mul_comm ε]
    exact mul_le_mul_of_nonneg_left ((le_corr (hJ j)).trans hg) (abs_nonneg _)
  obtain ⟨r0, hr0⟩ := rep_exists hb F
  rcases hε.lt_or_eq with hpos | hzero
  · have : |avg (fun x => g x * F x)| / ε ≤ sizeB b F := by
      apply le_csInf ⟨r0, hr0⟩
      intro r hr
      rw [div_le_iff₀ hpos, mul_comm]
      exact hall r hr
    rw [div_le_iff₀ hpos] at this
    linarith
  · subst hzero
    have := hall r0 hr0
    simp only [zero_mul] at this ⊢
    exact this

end General

lemma theta_le (k b : ℕ) (hb : 1 ≤ b) (hbk : b ≤ k) :
    ∑ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) *
      (2 * ((b : ℝ) / (64 * k)) / (1 - (b : ℝ) / (64 * k))) ^ ℓ ≤ 1 := by
  set p : ℝ := (b : ℝ) / (64 * k) with hp
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hbk' : (b : ℝ) ≤ k := by exact_mod_cast hbk
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 / 64 := by
    rw [hp, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr : 2 * p / (1 - p) ≤ 4 * p := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hr0 : 0 ≤ 2 * p / (1 - p) := div_nonneg (by linarith) (by linarith)
  have hterm : ∀ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) * (2 * p / (1 - p)) ^ ℓ ≤
      (1 / 2 : ℝ) ^ ℓ * (1 / 2) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hℓ1 : 1 ≤ ℓ := by omega
    have hbℓ : (b : ℝ) ≤ ℓ := by exact_mod_cast (show b ≤ ℓ by omega)
    have hfac : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
    calc (k.choose ℓ : ℝ) * (2 * p / (1 - p)) ^ ℓ
        ≤ ((k : ℝ) ^ ℓ / ℓ.factorial) * (4 * p) ^ ℓ :=
          mul_le_mul (Nat.choose_le_pow_div ℓ k) (pow_le_pow_left₀ hr0 hr ℓ)
            (pow_nonneg hr0 ℓ) (by positivity)
      _ = ((b : ℝ) / 16) ^ ℓ / ℓ.factorial := by
          rw [hp, div_mul_eq_mul_div, ← mul_pow]; congr 2; field_simp; ring
      _ ≤ ((ℓ : ℝ) / 16) ^ ℓ / ℓ.factorial := by
          apply div_le_div_of_nonneg_right _ hfac.le
          exact pow_le_pow_left₀ (by positivity) (by linarith) ℓ
      _ = ((ℓ : ℝ) ^ ℓ / ℓ.factorial) * (1 / 16) ^ ℓ := by simp only [div_pow, one_div, inv_pow]; ring
      _ ≤ Real.exp ℓ * (1 / 16) ^ ℓ :=
          mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) ℓ)
            (by positivity)
      _ = (Real.exp 1 / 16) ^ ℓ := by
          rw [← Real.exp_one_pow, div_pow, div_pow, one_pow, mul_one_div]
      _ ≤ (1 / 4) ^ ℓ := pow_le_pow_left₀ (by positivity)
          (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) ℓ
      _ = (1 / 2) ^ ℓ * (1 / 2) ^ ℓ := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 2) ^ ℓ * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ((1:ℝ) / 2) ^ ℓ ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ1
            _ = 1 / 2 := by norm_num
  calc _ ≤ ∑ ℓ ∈ Finset.Icc (b + 1) k, (1 / 2 : ℝ) ^ ℓ * (1 / 2) := Finset.sum_le_sum hterm
    _ ≤ ∑ ℓ ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ ℓ * (1 / 2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro ℓ; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    _ = (∑ ℓ ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ ℓ) * (1 / 2) := by rw [Finset.sum_mul]
    _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by norm_num)
    _ = 1 := by norm_num

lemma per_phi {W : Type} [Fintype W] [DecidableEq W] (k b : ℕ) (hb : 1 ≤ b) (hbk : b ≤ k)
    (g : RealFn W) (hg : ∀ z, |g z| ≤ 1) (ε : ℝ) (hε : 0 ≤ ε) :
    corr k g ≤ ε + restrProb ((b : ℝ) / (64 * k))
      (fun ρ : Restriction W => ¬ corr b (restrict ρ g) ≤ ε) := by
  set p : ℝ := (b : ℝ) / (64 * k) with hp
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hbk' : (b : ℝ) ≤ k := by exact_mod_cast hbk
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    rw [hp, div_lt_one (by positivity)]; linarith
  have hθ := theta_le k b hb hbk
  have hw : ∀ ρ : Restriction W, 0 ≤ restrictionWeight p ρ := by
    intro ρ; unfold restrictionWeight
    refine Finset.prod_nonneg (fun v _ => ?_)
    cases ρ v <;> simp <;> linarith
  apply corr_le
  intro J hJ
  have h31 := lemma_3_1 W k b p J hb hJ hp0 hp1 hθ
  rw [← restrExpect_avg_restrict W p (fun z => g z * ind J z)]
  unfold restrProb
  unfold restrExpect at h31 ⊢
  calc |∑ ρ, restrictionWeight p ρ * avg (restrict ρ (fun z => g z * ind J z))|
      ≤ ∑ ρ, |restrictionWeight p ρ * avg (restrict ρ (fun z => g z * ind J z))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ, restrictionWeight p ρ * (ε * sizeB b (ind (restrict ρ J)) +
          if ¬ corr b (restrict ρ g) ≤ ε then 1 else 0) := by
        refine Finset.sum_le_sum (fun ρ _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw ρ)]
        refine mul_le_mul_of_nonneg_left ?_ (hw ρ)
        show |avg (fun z => restrict ρ g z * ind (restrict ρ J) z)| ≤ _
        by_cases hgood : corr b (restrict ρ g) ≤ ε
        · rw [if_neg (not_not.2 hgood), add_zero]
          exact abs_avg_le_sizeB hb hε hgood
        · rw [if_pos hgood]
          have h1 : |avg (fun z => restrict ρ g z * ind (restrict ρ J) z)| ≤ 1 := by
            apply avg_abs_le_one
            intro z
            rw [abs_mul]
            have : |ind (restrict ρ J) z| ≤ 1 := by
              unfold ind; split_ifs <;> simp
            exact mul_le_one₀ (hg _) (abs_nonneg _) this
          have := mul_nonneg hε (sizeB_nonneg' b (ind (restrict ρ J)))
          linarith
    _ = ε * ∑ ρ, restrictionWeight p ρ * sizeB b (ind (restrict ρ J)) +
          ∑ ρ, restrictionWeight p ρ * (if ¬ corr b (restrict ρ g) ≤ ε then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun ρ _ => by ring)
    _ ≤ ε * 1 + ∑ ρ, restrictionWeight p ρ * (if ¬ corr b (restrict ρ g) ≤ ε then 1 else 0) := by
        gcongr
    _ = _ := by
        rw [mul_one]; congr 1
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        by_cases h : corr b (restrict ρ g) ≤ ε <;> simp [h]

end L3BAux
end ParityBarrier563.Trilinear

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.L3BAux in
theorem solution (V : Type) [Fintype V] [DecidableEq V] (k b : ℕ) (ψ : RealFn V)
    (w : Restriction V → ℝ) (ε δ : ℝ)
    (hb : 1 ≤ b) (hbk : b ≤ k) (hψ : ∀ x, ψ x ∈ Set.Icc (-1 : ℝ) 1)
    (hw0 : ∀ φ, 0 ≤ w φ) (hw1 : ∑ φ, w φ = 1) (hε : 0 ≤ ε)
    (hfail : ∑ φ, w φ * restrProb ((b : ℝ) / (64 * k))
        (fun ρ : Restriction (Live φ) => ¬ corr b (restrict ρ (restrict φ ψ)) ≤ ε) ≤ δ) :
    ∑ φ, w φ * corr k (restrict φ ψ) ≤ ε + δ := by
  have hper : ∀ φ : Restriction V, corr k (restrict φ ψ) ≤ ε + restrProb ((b : ℝ) / (64 * k))
      (fun ρ : Restriction (Live φ) => ¬ corr b (restrict ρ (restrict φ ψ)) ≤ ε) := by
    intro φ
    exact per_phi k b hb hbk (restrict φ ψ) (fun z => abs_le.2 ⟨(hψ _).1, (hψ _).2⟩) ε hε
  calc ∑ φ, w φ * corr k (restrict φ ψ)
      ≤ ∑ φ, w φ * (ε + restrProb ((b : ℝ) / (64 * k))
          (fun ρ : Restriction (Live φ) => ¬ corr b (restrict ρ (restrict φ ψ)) ≤ ε)) :=
        Finset.sum_le_sum (fun φ _ => mul_le_mul_of_nonneg_left (hper φ) (hw0 φ))
    _ = ε * ∑ φ, w φ + ∑ φ, w φ * restrProb ((b : ℝ) / (64 * k))
          (fun ρ : Restriction (Live φ) => ¬ corr b (restrict ρ (restrict φ ψ)) ≤ ε) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun φ _ => by ring)
    _ ≤ ε + δ := by rw [hw1, mul_one]; linarith
