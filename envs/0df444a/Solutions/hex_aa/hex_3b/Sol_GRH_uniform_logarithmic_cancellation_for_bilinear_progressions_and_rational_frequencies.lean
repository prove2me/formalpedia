-- Prove2me | solution 1 for GRH.uniform_logarithmic_cancellation_for_bilinear_progressions_and_rational_frequencies
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T07:22:46.188905+00:00
-- url     : https://prove2.me/submissions/1db30e97-b14e-4fbe-9d93-d2e234830de4

import Theorems.hex_f8.hex_dc.Thm_GRH_uniform_logarithmic_moebius_bounds_over_all_residue_classes
import Theorems.hex_42.hex_9c.Thm_GRH_coprime_moebius_reciprocal_log_bound_uniform_in_the_modulus
import Theorems.hex_59.hex_5f.Thm_GRH_centered_moebius_uniform_large_modulus_range
import Theorems.hex_ad.hex_e3.Thm_Helfgott_coprime_mobius_reciprocal_le_one
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum

/- The signed fiber identity is adapted from the accepted large-modulus proof.
https://prove2.me/submissions/dc0048dc-5648-4712-8b8c-07d527bc5d09 -/
private theorem prefixIdentity {q : ℕ} (a : ZMod q) (N : ℕ) :
    fiber a N (weight true N) = 2 * GRH.OneSidedMoebius.residue a N.sqrt -
      GRH.OneSidedMoebius.residue a N := by
  classical
  let f := fun k : ℕ => if (k : ZMod q) = a then (ArithmeticFunction.moebius k : ℝ) else 0
  have hset : (range (N+1)).filter (fun k => k ≤ N.sqrt) = range (N.sqrt+1) := by
    ext k
    simp only [mem_filter, mem_range]
    have := Nat.sqrt_le_self N
    omega
  have hp : (∑ k ∈ range (N+1), if k ≤ N.sqrt then f k else 0) =
      GRH.OneSidedMoebius.residue a N.sqrt := by
    rw [← sum_filter, hset]
    rfl
  unfold fiber
  calc
    _ = ∑ k ∈ range (N+1), (2 * (if k ≤ N.sqrt then f k else 0) - f k) := by
      apply sum_congr rfl
      intro k _
      by_cases hr : (k : ZMod q) = a <;> by_cases hk : k ≤ N.sqrt <;>
        simp [f,weight,hr,hk,Nat.lt_of_not_ge,not_lt.mpr]
      all_goals ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hp]; rfl

private theorem sameResidue {q : ℕ} (a : ZMod q) (N : ℕ) :
    GRH.OneSidedMoebius.residue a N = residue a N := by
  have he : range (N+1) = insert 0 (Ioc 0 N) := by ext n; simp
  unfold GRH.OneSidedMoebius.residue residue
  rw [he,sum_insert (by simp)]
  simp

private theorem scaleOne (N : ℕ) : 1 ≤ scale N := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ)≤(N:ℝ)+1)]

private theorem scaleRoot (N : ℕ) : scale N ≤ 2*scale N.sqrt := by
  have h := Nat.succ_le_of_lt (Nat.lt_succ_sqrt' N)
  have h' : (N:ℝ)+1 ≤ ((N.sqrt:ℝ)+1)^2 := by exact_mod_cast h
  have l := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at l
  unfold scale
  norm_num only [Nat.cast_ofNat] at l
  linarith

/- Grouping by additive characters is adapted from the accepted finite Fourier identities
https://prove2.me/submissions/fce99dad-3a58-411e-96c6-57fd5088a0df and the prime-square filter
https://prove2.me/submissions/ee3f3cdf-1dd7-484d-9427-d6451ad0a244 . -/
private theorem fourierRows (q b N : ℕ) [NeZero q] (s : Bool) :
    ‖transform s N ((b:ℚ)/q)‖ ≤ ∑ a : ZMod q, |fiber a N (weight s N)| := by
  classical
  have phase (n : ℕ) : Complex.exp (2*Real.pi*Complex.I*((n:ℝ)*(((b:ℚ)/q:ℚ):ℝ))) =
      ZMod.stdAddChar ((n:ZMod q)*(b:ZMod q)) := by
    have h := ZMod.stdAddChar_coe (N:=q) ((n*b:ℕ):ℤ)
    push_cast at h
    rw [h]
    push_cast
    congr 1
    ring
  have group : transform s N ((b:ℚ)/q) = ∑ a : ZMod q, (fiber a N (weight s N):ℂ)*ZMod.stdAddChar (a*(b:ZMod q)) := by
    simp only [transform,phase,fiber,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
      sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    simp
  rw [group]
  exact (norm_sum_le _ _).trans_eq (by simp [ZMod.stdAddChar_apply,Circle.norm_coe,Real.norm_eq_abs])

theorem solution : ∃ C : ℝ, 0≤C ∧
    (∀ (q : ℕ) [NeZero q] (N : ℕ), 0 ≤ correction q N ∧
      correction q N ≤ min ((N:ℝ)/q) (C*(N:ℝ)/(scale N)^2)) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| ≤
      min (2*(N:ℝ)/q+1) (C*(N:ℝ)/scale N)) ∧
    (∀ (q : ℕ) [NeZero q] (b N : ℕ) (s : Bool), ‖transform s N ((b:ℚ)/q)‖ ≤ C*(q:ℝ)*(N:ℝ)/scale N) ∧
    (∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → ∀ (q : ℕ) [NeZero q] (a : ZMod q),
      |GRH.centeredMoebiusBilinear q a N| ≤ ε*(N:ℝ)) := by
  classical
  obtain ⟨D,hD,_,hd⟩ := GRH.uniform_logarithmic_moebius_bounds_over_all_residue_classes
  obtain ⟨K,hK,hk⟩ := GRH.coprime_moebius_reciprocal_log_bound_uniform_in_the_modulus
  let C := 5*D+4*K^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hc (q : ℕ) [NeZero q] (N : ℕ) :
      0 ≤ correction q N ∧ correction q N ≤ (N:ℝ)/q ∧ correction q N*(scale N)^2 ≤ 4*K^2*(N:ℝ) := by
    let H := GRH.reducedMoebiusHarmonic q N.sqrt
    have bound : |H| ≤ 1 := by
      have eq : Ioc 0 N.sqrt = Icc 1 N.sqrt := by ext n; simp;omega
      simpa only [H,GRH.reducedMoebiusHarmonic,eq,ZMod.isUnit_iff_coprime] using
        Helfgott.coprime_mobius_reciprocal_le_one q N.sqrt
    have small : H^2≤1 := by
      have h := pow_le_pow_left₀ (abs_nonneg H) bound 2
      simpa only [sq_abs,one_pow] using h
    have log := hk q N.sqrt
    change |H| * scale N.sqrt ≤ K*Real.sqrt q at log
    have eq : |H| * scale N ≤ 2*(K*Real.sqrt q) := by
      calc
        _ ≤ |H| * (2*scale N.sqrt) := mul_le_mul_of_nonneg_left (scaleRoot N) (abs_nonneg _)
        _ ≤ _ := by linarith only [log]
    have sqr := pow_le_pow_left₀ (mul_nonneg (abs_nonneg H) (zero_le_one.trans (scaleOne N))) eq 2
    rw [mul_pow,sq_abs,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) q)] at sqr
    refine ⟨by unfold correction;positivity,(mul_le_mul_of_nonneg_left small (by positivity : 0≤(N:ℝ)/q)).trans_eq (mul_one _),?_⟩
    calc
      _ = ((N:ℝ)/q)*(H^2*(scale N)^2) := by unfold correction;dsimp [H];ring
      _ ≤ ((N:ℝ)/q)*((2:ℝ)^2*(K^2*(q:ℝ))) := mul_le_mul_of_nonneg_left sqr (by positivity)
      _ = _ := by
        have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
        field_simp [hq]
        ring
  have row (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ) (s : Bool) :
      |fiber a N (weight s N)| * scale N ≤ 5*D*(N:ℝ) := by
    cases s with
    | false =>
      have eq : fiber a N (weight false N) = GRH.OneSidedMoebius.residue a N := by
        unfold fiber GRH.OneSidedMoebius.residue
        simp [weight]
      rw [eq,sameResidue]
      exact (hd q a N).trans (mul_le_mul_of_nonneg_right (by linarith : D≤5*D) (Nat.cast_nonneg _))
    | true =>
      rw [prefixIdentity,sameResidue,sameResidue]
      have um : (N.sqrt:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
      have root : |residue a N.sqrt| * scale N ≤ 2*(D*(N:ℝ)) := by
        calc
          _ ≤ |residue a N.sqrt| * (2*scale N.sqrt) := mul_le_mul_of_nonneg_left (scaleRoot N) (abs_nonneg _)
          _ ≤ 2*(D*(N.sqrt:ℝ)) := by linarith only [hd q a N.sqrt]
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left um hD) (by norm_num)
      have tri := abs_sub (2*residue a N.sqrt) (residue a N)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
      linarith only [mul_le_mul_of_nonneg_right tri (zero_le_one.trans (scaleOne N)),root,hd q a N]
  have bil (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ) : |GRH.centeredMoebiusBilinear q a N| *scale N ≤ C*(N:ℝ) := by
    obtain ⟨e,_⟩ := GRH.centered_moebius_uniform_large_modulus_range q a N
    have eq := eq_sub_of_add_eq e
    have tri := abs_sub (fiber a N (weight true N)) (correction q N)
    rw [← eq,abs_of_nonneg (hc q N).1] at tri
    have c1 := (mul_le_mul_of_nonneg_left (show scale N ≤ (scale N)^2 by nlinarith [scaleOne N]) (hc q N).1).trans (hc q N).2.2
    dsimp [C]
    linarith only [mul_le_mul_of_nonneg_right tri (zero_le_one.trans (scaleOne N)),c1,row q a N true]
  refine ⟨C,hC,?_,?_,?_,?_⟩
  · intro q _ N
    refine ⟨(hc q N).1,le_min (hc q N).2.1 ((le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le (scaleOne N)))).mpr ?_)⟩
    exact (hc q N).2.2.trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith : 4*K^2 ≤ C) (Nat.cast_nonneg _))
  · intro q _ a N
    exact le_min (GRH.centered_moebius_uniform_large_modulus_range q a N).2.1
      ((le_div_iff₀ (zero_lt_one.trans_le (scaleOne N))).mpr (bil q a N))
  · intro q _ b N s
    apply (le_div_iff₀ (zero_lt_one.trans_le (scaleOne N))).mpr
    calc
      _ ≤ (∑ a : ZMod q, |fiber a N (weight s N)|)*scale N := mul_le_mul_of_nonneg_right (fourierRows q b N s) (zero_le_one.trans (scaleOne N))
      _ ≤ ∑ _a : ZMod q, 5*D*(N:ℝ) := by rw [sum_mul];exact sum_le_sum (fun a _ => row q a N s)
      _ = (q:ℝ)*(5*D*(N:ℝ)) := by simp [ZMod.card]
      _ ≤ _ := by
        have h : 5*D≤C := by dsimp [C];nlinarith only [sq_nonneg K]
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) q)) (Nat.cast_nonneg (α:=ℝ) N)]
  · intro ε hε
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hl : Tendsto (fun n : ℕ => scale n) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp hn)
    obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (hl.eventually_ge_atTop (C/ε))
    refine ⟨N₀,fun N hN q _ a => ?_⟩
    have he := (div_le_iff₀ hε).mp (h₀ N hN)
    have res : |GRH.centeredMoebiusBilinear q a N| * scale N ≤ (ε*(N:ℝ))*scale N :=
      (bil q a N).trans (by nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) N)])
    exact le_of_mul_le_mul_right res (zero_lt_one.trans_le (scaleOne N))
