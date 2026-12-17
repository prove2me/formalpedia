-- Prove2me | solution 1 for AtomicOrbitalSim.endmatter_lambda_min_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:27:21.819133+00:00
-- url     : https://prove2.me/submissions/3e00e1ca-10ff-4687-8153-1102e72360cf

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Theorems.hex_e1.hex_c3.Thm_AtomicOrbitalSim_endmatter_gram_entry_bound

set_option autoImplicit false

open MeasureTheory

open AtomicOrbitalSim

/-- Packing in a finite-dimensional inner product space with a Haar measure. -/
private lemma pack_card_gen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {n : ℕ} (q : Fin n → F) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ I J, I ≠ J → δ ≤ ‖q I - q J‖) (I : Fin n) (s : ℝ) (hs : 0 ≤ s) :
    ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) * (δ / 2) ^ (Module.finrank ℝ F) ≤
      (s + δ / 2) ^ (Module.finrank ℝ F) := by
  set T := Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s) with hT
  have hδ2 : (0:ℝ) < δ / 2 := by positivity
  have hdisj : (T : Set (Fin n)).PairwiseDisjoint (fun J => Metric.ball (q J) (δ / 2)) := by
    intro J _ K _ hJK
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxJ hxK
    have h1 := hsep J K hJK
    rw [Metric.mem_ball] at hxJ hxK
    have h2 : dist (q J) (q K) ≤ dist x (q J) + dist x (q K) := dist_triangle_left _ _ _
    rw [dist_eq_norm] at h2
    linarith
  have hsub : (⋃ J ∈ T, Metric.ball (q J) (δ / 2)) ⊆ Metric.ball (q I) (s + δ / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    rw [Metric.mem_ball] at hxJ ⊢
    have hJ' : ‖q I - q J‖ ≤ s := (Finset.mem_filter.mp hJ).2
    have h3 : dist (q J) (q I) = ‖q I - q J‖ := by rw [dist_eq_norm, norm_sub_rev]
    calc dist x (q I) ≤ dist x (q J) + dist (q J) (q I) := dist_triangle _ _ _
      _ < s + δ / 2 := by linarith
  have hvol := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun J _ => measurableSet_ball)] at hvol
  simp only [Measure.addHaar_ball_of_pos μ _ hδ2] at hvol
  rw [Measure.addHaar_ball_of_pos μ _ (by positivity : (0:ℝ) < s + δ / 2),
    Finset.sum_const, nsmul_eq_mul] at hvol
  set V := μ (Metric.ball 0 1)
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos μ (0 : F) one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hvol
  have h4 := (ENNReal.mul_le_mul_iff_left hV0 hVt).mp hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

/-- The counting bound `#{J : |r_I − r_J| ≤ s} ≤ (3s/δ)^d` for `s ≥ δ` in dimension `≤ d`. -/
private lemma count_gen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {n d : ℕ} (q : Fin n → F)
    (hdim : Module.finrank ℝ F ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ I J, I ≠ J → δ ≤ ‖q I - q J‖) (I : Fin n) (s : ℝ) (hs : δ ≤ s) :
    ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
  have h1 := pack_card_gen (Measure.addHaar : Measure F) q δ hδ hsep I s (by linarith)
  set k := Module.finrank ℝ F
  have hδ2 : (0:ℝ) < (δ / 2) ^ k := by positivity
  have hratio : 1 ≤ (s + δ / 2) / (δ / 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) ≤
      ((s + δ / 2) / (δ / 2)) ^ k := by
    rw [div_pow, le_div_iff₀ hδ2]
    exact h1
  have h3 : ((s + δ / 2) / (δ / 2)) ^ k ≤ ((s + δ / 2) / (δ / 2)) ^ d :=
    pow_le_pow_right₀ hratio hdim
  have h4 : ((s + δ / 2) / (δ / 2)) ^ d ≤ (3 * s / δ) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hδ]
    nlinarith
  linarith

private lemma exp_eq_integral (ζ : ℝ) (hζ : 0 < ζ) (c : ℝ) :
    Real.exp (-ζ * c) = ∫ s in Set.Ioi c, ζ * Real.exp (-ζ * s) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -ζ < 0)]
  field_simp


private lemma gamma_int (a : ℝ) (ha : 0 < a) (d : ℕ) :
    ∫ s in Set.Ioi (0:ℝ), s ^ d * Real.exp (-(a * s)) = (1 / a) ^ (d + 1) * (Nat.factorial d : ℝ) := by
  have h1 : ∫ s in Set.Ioi (0:ℝ), s ^ d * Real.exp (-(a * s)) =
      ∫ s in Set.Ioi (0:ℝ), s ^ (((d : ℝ) + 1) - 1) * Real.exp (-(a * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) ha, Real.Gamma_nat_eq_factorial,
    show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]


/-- Eq. (12) of Lemma 9 from an abstract counting bound. -/
private lemma part12_abs {X : Type*} [NormedAddCommGroup X] {d n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (r : Fin n → X) (hsep : ∀ I J, I ≠ J → δ ≤ ‖r I - r J‖) (I : Fin n)
    (hcount : ∀ s : ℝ, δ ≤ s →
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d)
    (ζ : ℝ) (hζ : 0 < ζ) (r' : ℝ) :
    ∑ J ∈ Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖), Real.exp (-ζ * ‖r I - r J‖) ≤
      2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2) := by
  set A := Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖) with hA
  set g : ℝ → ℝ := fun s => ζ * Real.exp (-ζ * s) with hg
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -ζ < 0) 0).const_mul ζ
  have hterm : ∀ J ∈ A, Real.exp (-ζ * ‖r I - r J‖) =
      ∫ s in Set.Ioi 0, (Set.Ioi ‖r I - r J‖).indicator g s := by
    intro J _
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (norm_nonneg _))]
    exact exp_eq_integral ζ hζ _
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ (fun J _ => hg_int.indicator measurableSet_Ioi)]
  set C : ℝ := ζ * Real.exp (-ζ * r' / 2) * (3 / δ) ^ d with hC
  have hgam := gamma_int (ζ / 2) (by positivity) d
  have hbound_int : IntegrableOn (fun s : ℝ => C * (s ^ d * Real.exp (-(ζ / 2 * s)))) (Set.Ioi 0) := by
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [hgam]
    positivity
  calc ∫ s in Set.Ioi 0, ∑ J ∈ A, (Set.Ioi ‖r I - r J‖).indicator g s
      ≤ ∫ s in Set.Ioi 0, C * (s ^ d * Real.exp (-(ζ / 2 * s))) := by
        apply setIntegral_mono_on
        · exact integrable_finsetSum _ (fun J _ => hg_int.indicator measurableSet_Ioi)
        · exact hbound_int
        · exact measurableSet_Ioi
        · intro s hs
          have hs0 : 0 < s := hs
          have hsum : ∑ J ∈ A, (Set.Ioi ‖r I - r J‖).indicator g s =
              ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * g s := by
            simp only [Set.indicator_apply, Set.mem_Ioi]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [hsum]
          by_cases hne : (A.filter (fun J => ‖r I - r J‖ < s)).Nonempty
          · obtain ⟨J₀, hJ₀⟩ := hne
            simp only [Finset.mem_filter, hA, Finset.mem_univ, true_and] at hJ₀
            have hδs : δ ≤ s := (hsep I J₀ (Ne.symm hJ₀.1.1)).trans hJ₀.2.le
            have hr's : r' < s := lt_of_le_of_lt hJ₀.1.2 hJ₀.2
            have hsub : A.filter (fun J => ‖r I - r J‖ < s) ⊆
                Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s) := by
              intro J hJ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
              exact hJ.2.le
            have hcnt : ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
              have := Finset.card_le_card hsub
              have h' : ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) ≤
                  ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) := by
                exact_mod_cast this
              exact h'.trans (hcount s hδs)
            have hgs : g s ≤ ζ * Real.exp (-ζ * r' / 2) * Real.exp (-(ζ / 2 * s)) := by
              simp only [hg]
              rw [mul_assoc, ← Real.exp_add]
              apply mul_le_mul_of_nonneg_left _ hζ.le
              apply Real.exp_le_exp.mpr
              nlinarith
            have hg0 : 0 ≤ g s := by simp only [hg]; positivity
            calc ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * g s
                ≤ (3 * s / δ) ^ d * (ζ * Real.exp (-ζ * r' / 2) * Real.exp (-(ζ / 2 * s))) :=
                  mul_le_mul hcnt hgs hg0 (by positivity)
              _ = C * (s ^ d * Real.exp (-(ζ / 2 * s))) := by
                  rw [hC, show 3 * s / δ = (3 / δ) * s by ring, mul_pow]
                  ring
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul]
            positivity
    _ = 2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2) := by
        rw [integral_const_mul, hgam, hC]
        have hζ' : ζ ≠ 0 := hζ.ne'
        have hδ' : δ ≠ 0 := hδ.ne'
        rw [pow_succ, div_pow, div_pow, div_pow, div_pow, one_pow, mul_pow]
        have h6 : (6:ℝ) ^ d = 2 ^ d * 3 ^ d := by rw [← mul_pow]; norm_num
        rw [h6]
        field_simp

/-- Gershgorin-type bound for a symmetric matrix with small absolute row sums. -/
private lemma gersh {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (hT : ∀ p q, T p q = T q p)
    (ε : ℝ) (hrow : ∀ p, ∑ q, |T p q| ≤ ε) (v : ι → ℝ) :
    -(ε * ∑ p, v p ^ 2) ≤ ∑ p, ∑ q, v p * T p q * v q := by
  have hε : 0 ≤ ε ∨ True := Or.inr trivial
  have key : |∑ p, ∑ q, v p * T p q * v q| ≤ ε * ∑ p, v p ^ 2 := by
    calc |∑ p, ∑ q, v p * T p q * v q| ≤ ∑ p, |∑ q, v p * T p q * v q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, ∑ q, |v p * T p q * v q| :=
          Finset.sum_le_sum (fun p _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ p, ∑ q, |T p q| * ((v p ^ 2 + v q ^ 2) / 2) := by
          apply Finset.sum_le_sum; intro p _
          apply Finset.sum_le_sum; intro q _
          rw [abs_mul, abs_mul]
          have h2 : 2 * (|v p| * |v q|) ≤ v p ^ 2 + v q ^ 2 := by
            have := two_mul_le_add_sq (|v p|) (|v q|)
            rw [sq_abs, sq_abs] at this
            linarith
          have h0 := abs_nonneg (T p q)
          nlinarith [abs_nonneg (v p), abs_nonneg (v q)]
      _ = (∑ p, v p ^ 2 * ∑ q, |T p q|) / 2 + (∑ q, v q ^ 2 * ∑ p, |T q p|) / 2 := by
          have e1 : ∑ p, ∑ q, |T p q| * ((v p ^ 2 + v q ^ 2) / 2) =
              (∑ p, ∑ q, |T p q| * v p ^ 2) / 2 + (∑ p, ∑ q, |T p q| * v q ^ 2) / 2 := by
            rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            ring
          rw [e1, Finset.sum_comm (f := fun p q => |T p q| * v q ^ 2)]
          congr 2
          · refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            ring
          · refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [hT p q]
            ring
      _ ≤ (∑ p, v p ^ 2 * ε) / 2 + (∑ q, v q ^ 2 * ε) / 2 := by
          gcongr with p _ q _
          · exact hrow p
          · exact hrow q
      _ = ε * ∑ p, v p ^ 2 := by
          rw [← Finset.sum_mul]
          ring
  have := neg_abs_le (∑ p, ∑ q, v p * T p q * v q)
  linarith

theorem solution (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (L : ℕ) (hL : 1 ≤ L)
    (β ζ δ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ) (hδ : 0 < δ) (n : ℕ) (r : Fin n → E3)
    (hsep : IsSeparated r δ) (hdim : IsDimConfig d r) (χ : Fin n × Fin L → E3 → ℝ)
    (hL2 : ∀ p, MemLp (χ p) 2) (hnorm : ∀ p, ∫ x, χ p x ^ 2 = 1)
    (hdec : ∀ I i, HasDecay (χ (I, i)) (r I) β ζ)
    (honsite : ∀ (I : Fin n) (i j : Fin L), i ≠ j → ∫ x, χ (I, i) x * χ (I, j) x = 0) :
    ∀ v : Fin n × Fin L → ℝ,
      (1 - 16 * Real.pi * β ^ 2 * L / ζ ^ 3 * (Nat.factorial d : ℝ) * (12 / (δ * ζ)) ^ d *
          Real.exp (-ζ * δ / 4)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (gram χ).mulVec v := by
  intro v
  set ε := 16 * Real.pi * β ^ 2 * L / ζ ^ 3 * (Nat.factorial d : ℝ) * (12 / (δ * ζ)) ^ d *
    Real.exp (-ζ * δ / 4) with hε
  -- the counting bound for the nuclei, via the vector span
  have hcount : ∀ I : Fin n, ∀ s : ℝ, δ ≤ s →
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
    intro I s hs
    set V := vectorSpan ℝ (Set.range r) with hV
    have hmem : ∀ J, r J - r I ∈ V := fun J =>
      vsub_mem_vectorSpan ℝ (Set.mem_range_self J) (Set.mem_range_self I)
    let q : Fin n → V := fun J => ⟨r J - r I, hmem J⟩
    have hq : ∀ J K, ‖q J - q K‖ = ‖r J - r K‖ := by
      intro J K
      show ‖((r J - r I) - (r K - r I) : E3)‖ = _
      congr 1
      abel
    have hsepq : ∀ J K, J ≠ K → δ ≤ ‖q J - q K‖ := by
      intro J K hJK
      rw [hq]
      exact hsep J K hJK
    have h := count_gen q hdim δ hδ hsepq I s hs
    simpa only [hq] using h
  -- the off-diagonal part of the Gram matrix
  set S := gram χ with hS
  have hdiag : ∀ p, S p p = 1 := by
    intro p
    rw [hS, gram]
    simpa [sq] using hnorm p
  have hsymm : ∀ p q, S p q = S q p := by
    intro p q
    rw [hS, gram, gram]
    congr 1
    ext x
    ring
  set T : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ := fun p q => if p = q then 0 else S p q
    with hTdef
  have hTsymm : ∀ p q, T p q = T q p := by
    intro p q
    simp only [hTdef]
    by_cases h : p = q
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), hsymm]
  -- off-site entries
  have hoff : ∀ (I J : Fin n) (i j : Fin L), I ≠ J →
      |S (I, i) (J, j)| ≤ 8 * Real.pi * β ^ 2 / ζ ^ 3 * Real.exp (-(ζ / 2) * ‖r I - r J‖) := by
    intro I J i j _
    obtain ⟨h1, h2⟩ := endmatter_gram_entry_bound (r I) (r J) β ζ hβ hζ (χ (I, i)) (χ (J, j))
      (hL2 _) (hL2 _) (hdec I i) (hdec J j)
    have e : -ζ * ‖r I - r J‖ / 2 = -(ζ / 2) * ‖r I - r J‖ := by ring
    rw [e] at h2
    exact h1.trans h2
  -- row sums
  have hrow : ∀ p, ∑ q, |T p q| ≤ ε := by
    rintro ⟨I, i⟩
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I)]
    have hzero : ∑ j, |T (I, i) (I, j)| = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp only [hTdef]
      by_cases hij : (I, i) = (I, j)
      · rw [if_pos hij, abs_zero]
      · rw [if_neg hij]
        have hij' : i ≠ j := fun h => hij (by rw [h])
        rw [hS, gram, honsite I i j hij', abs_zero]
    rw [hzero, zero_add]
    have hbound : ∀ J ∈ Finset.univ.erase I, ∑ j, |T (I, i) (J, j)| ≤
        L * (8 * Real.pi * β ^ 2 / ζ ^ 3 * Real.exp (-(ζ / 2) * ‖r I - r J‖)) := by
      intro J hJ
      have hJI : J ≠ I := Finset.ne_of_mem_erase hJ
      have : ∀ j, |T (I, i) (J, j)| ≤ 8 * Real.pi * β ^ 2 / ζ ^ 3 *
          Real.exp (-(ζ / 2) * ‖r I - r J‖) := by
        intro j
        simp only [hTdef]
        have hne : (I, i) ≠ (J, j) := fun h => hJI (congrArg Prod.fst h).symm
        rw [if_neg hne]
        exact hoff I J i j (Ne.symm hJI)
      calc ∑ j, |T (I, i) (J, j)| ≤ ∑ _j : Fin L, 8 * Real.pi * β ^ 2 / ζ ^ 3 *
            Real.exp (-(ζ / 2) * ‖r I - r J‖) := Finset.sum_le_sum (fun j _ => this j)
        _ = L * (8 * Real.pi * β ^ 2 / ζ ^ 3 * Real.exp (-(ζ / 2) * ‖r I - r J‖)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfilter : Finset.univ.erase I =
        Finset.univ.filter (fun J => J ≠ I ∧ δ ≤ ‖r I - r J‖) := by
      ext J
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      constructor
      · intro h
        exact ⟨h, hsep I J (Ne.symm h)⟩
      · intro h
        exact h.1
    have h12 := part12_abs δ hδ r hsep I (hcount I) (ζ / 2) (by positivity) δ
    rw [← hfilter] at h12
    calc ∑ J ∈ Finset.univ.erase I, ∑ j, |T (I, i) (J, j)|
        ≤ ∑ J ∈ Finset.univ.erase I,
            L * (8 * Real.pi * β ^ 2 / ζ ^ 3 * Real.exp (-(ζ / 2) * ‖r I - r J‖)) :=
          Finset.sum_le_sum hbound
      _ = L * (8 * Real.pi * β ^ 2 / ζ ^ 3) *
            ∑ J ∈ Finset.univ.erase I, Real.exp (-(ζ / 2) * ‖r I - r J‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun J _ => ?_)
          ring
      _ ≤ L * (8 * Real.pi * β ^ 2 / ζ ^ 3) *
            (2 * (Nat.factorial d : ℝ) * (6 / (δ * (ζ / 2))) ^ d *
              Real.exp (-(ζ / 2) * δ / 2)) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = ε := by
          rw [hε]
          have e1 : 6 / (δ * (ζ / 2)) = 12 / (δ * ζ) := by
            field_simp
            ring
          have e2 : -(ζ / 2) * δ / 2 = -ζ * δ / 4 := by ring
          rw [e1, e2]
          ring
  -- the quadratic form
  have hquad : v ⬝ᵥ S.mulVec v = ∑ p, v p ^ 2 + ∑ p, ∑ q, v p * T p q * v q := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hTp : T p p = 0 := by simp [hTdef]
    rw [hdiag, hTp]
    have hrest : ∑ x ∈ Finset.univ.erase p, v p * (S p x * v x) =
        ∑ x ∈ Finset.univ.erase p, v p * T p x * v x := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxp : p ≠ x := (Finset.ne_of_mem_erase hx).symm
      simp only [hTdef, if_neg hxp]
      ring
    rw [hrest]
    ring
  have hvv : v ⬝ᵥ v = ∑ p, v p ^ 2 := by
    simp only [dotProduct, sq]
  rw [hquad, hvv]
  have hg := gersh T hTsymm ε hrow v
  nlinarith
