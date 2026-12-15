-- Prove2me | solution 1 for ApproxVI.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:43:56.195187+00:00
-- url     : https://prove2.me/submissions/f3fe41b8-c6bd-4897-b733-99e49d99ce02

import Mathlib
import Definitions.hex_1f.hex_50.Def_ApproxVI_wNorm
import Definitions.hex_02.hex_ad.Def_ApproxVI_euclNorm
import Definitions.hex_c9.hex_d8.Def_ApproxVI_IsAVI

open MeasureTheory Filter Topology ApproxVI

noncomputable def sigS {d : ℕ} (J : ℕ → Fin d → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => max (sigS J n) (1 + euclNorm (J n))

noncomputable def Rseq {d : ℕ} (a : ℕ → ℝ) (M : ℕ → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | n + 1 => (1 - a n) • Rseq a M n + a n • M (n + 1)

lemma wN_nonneg {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) :
    0 ≤ wNorm ν x :=
  Real.iSup_nonneg (fun i => div_nonneg (abs_nonneg _) (hν i).le)

lemma wN_abs {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ ν i * wNorm ν x := by
  have h : |x i| / ν i ≤ wNorm ν x :=
    le_ciSup (f := fun j => |x j| / ν j) (Finite.bddAbove_range _) i
  rw [div_le_iff₀ (hν i)] at h; linarith

lemma wN_le {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i, |x i| ≤ ν i * B) : wNorm ν x ≤ B :=
  Real.iSup_le (fun i => by rw [div_le_iff₀ (hν i)]; linarith [h i]) hB

lemma wN_comb {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ i, 0 < ν i) (p q : ℝ) (u v : Fin d → ℝ) :
    wNorm ν (p • u + q • v) ≤ |p| * wNorm ν u + |q| * wNorm ν v := by
  have hu := wN_nonneg hν u
  have hv := wN_nonneg hν v
  apply wN_le hν _ _ (by positivity)
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := wN_abs hν u i
  have h2 := wN_abs hν v i
  calc |p * u i + q * v i| ≤ |p| * |u i| + |q| * |v i| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |p| * (ν i * wNorm ν u) + |q| * (ν i * wNorm ν v) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = ν i * (|p| * wNorm ν u + |q| * wNorm ν v) := by ring

lemma wN_add {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ i, 0 < ν i) (u v : Fin d → ℝ) :
    wNorm ν (u + v) ≤ wNorm ν u + wNorm ν v := by
  have := wN_comb hν 1 1 u v
  simpa using this

lemma wN_sub {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ i, 0 < ν i) (u v : Fin d → ℝ) :
    wNorm ν (u - v) ≤ wNorm ν u + wNorm ν v := by
  have := wN_comb hν 1 (-1) u v
  simpa [sub_eq_add_neg] using this

lemma wN_le_sum {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) :
    wNorm ν x ≤ ∑ i, |x i| / ν i :=
  Real.iSup_le (fun i => Finset.single_le_sum (f := fun i => |x i| / ν i)
    (fun j _ => div_nonneg (abs_nonneg _) (hν j).le) (Finset.mem_univ i))
    (Finset.sum_nonneg (fun j _ => div_nonneg (abs_nonneg _) (hν j).le))

lemma eucl_le_sum {d : ℕ} (x : Fin d → ℝ) : euclNorm x ≤ ∑ i, |x i| := by
  unfold euclNorm
  have hS : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  rw [Real.sqrt_le_left hS, sq, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    (abs_nonneg _)

lemma eucl_le {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) :
    euclNorm x ≤ (∑ i, ν i) * wNorm ν x := by
  refine (eucl_le_sum x).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => wN_abs hν x i)

lemma lemL (u a b d : ℕ → ℝ) (c B : ℝ) (hc : 0 < c) (ha : ∀ n, 0 ≤ a n)
    (hdiv : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop)
    (hd : ∀ n, 0 ≤ d n) (hds : Summable d)
    (hrec : ∀ᶠ n in atTop, c * a n ≤ 1 ∧ u (n + 1) ≤ (1 - c * a n) * u n + a n * b n + d n)
    (hb : ∀ δ > 0, ∀ᶠ n in atTop, b n ≤ B + δ) :
    ∀ δ > 0, ∀ᶠ n in atTop, u n ≤ B / c + δ := by
  intro δ hδ
  set D : ℕ → ℝ := fun n => ∑' k, d (k + n) with hDdef
  have hD0 : Tendsto D atTop (𝓝 0) := tendsto_sum_nat_add d
  have hDrec : ∀ n, D n = d n + D (n + 1) := by
    intro n
    have hs : Summable (fun k => d (k + n)) := (summable_nat_add_iff n).mpr hds
    simp only [hDdef]
    rw [hs.tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    apply tsum_congr; intro k; congr 1; omega
  have hDnn : ∀ n, 0 ≤ D n := fun n => tsum_nonneg (fun k => hd _)
  set K := B / c + δ / 2 with hK
  have hcK : c * K = B + c * (δ / 2) := by rw [hK]; field_simp
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((hrec.and (hb (c * (δ / 4)) (by positivity))).and
    (hD0.eventually (ge_mem_nhds (by positivity : (0:ℝ) < δ / 4))))
  set w : ℕ → ℝ := fun n => max (u n + D n - K) 0 with hw
  have hwnn : ∀ n, 0 ≤ w n := fun n => le_max_right _ _
  have hstep : ∀ n ≥ N1, w (n + 1) ≤ (1 - c * a n) * w n := by
    intro n hn
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hN1 n hn
    have h1' : 0 ≤ 1 - c * a n := by linarith
    have hab : a n * (b n + c * D n) ≤ a n * (B + c * (δ / 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (ha n)
    have key : u (n + 1) + D (n + 1) - K ≤ (1 - c * a n) * (u n + D n - K) := by
      have := hDrec n
      have hk : c * a n * K = a n * (B + c * (δ / 2)) := by rw [← hcK]; ring
      nlinarith
    exact max_le (le_trans key (mul_le_mul_of_nonneg_left (le_max_left _ _) h1'))
      (mul_nonneg h1' (le_max_right _ _))
  have hprod : ∀ m, w (N1 + m) ≤ w N1 * Real.exp (-(c * ∑ k ∈ Finset.range m, a (N1 + k))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := hstep (N1 + m) (by omega)
      have he : 1 - c * a (N1 + m) ≤ Real.exp (-(c * a (N1 + m))) := by
        have := Real.add_one_le_exp (-(c * a (N1 + m))); linarith
      have hexp : Real.exp (-(c * ∑ k ∈ Finset.range (m + 1), a (N1 + k)))
          = Real.exp (-(c * a (N1 + m))) * Real.exp (-(c * ∑ k ∈ Finset.range m, a (N1 + k))) := by
        rw [← Real.exp_add, Finset.sum_range_succ]; ring_nf
      rw [show N1 + (m + 1) = N1 + m + 1 by omega, hexp]
      calc w (N1 + m + 1) ≤ (1 - c * a (N1 + m)) * w (N1 + m) := hs
        _ ≤ Real.exp (-(c * a (N1 + m))) * w (N1 + m) :=
            mul_le_mul_of_nonneg_right he (hwnn _)
        _ ≤ Real.exp (-(c * a (N1 + m))) *
              (w N1 * Real.exp (-(c * ∑ k ∈ Finset.range m, a (N1 + k)))) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by ring
  have hS : Tendsto (fun m => ∑ k ∈ Finset.range m, a (N1 + k)) atTop atTop := by
    have h1 := hdiv.comp (tendsto_add_atTop_nat N1)
    have h2 := tendsto_atTop_add_const_right _ (-(∑ k ∈ Finset.range N1, a k)) h1
    refine h2.congr (fun m => ?_)
    simp only [Function.comp_apply]
    rw [add_comm m N1, Finset.sum_range_add]; ring
  have hE : Tendsto (fun m => w N1 * Real.exp (-(c * ∑ k ∈ Finset.range m, a (N1 + k))))
      atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hS.const_mul_atTop hc)).const_mul (w N1)
    simpa using this
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 (hE.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ / 4)))
  filter_upwards [eventually_ge_atTop (N1 + M1)] with n hn
  have hw1 : w n ≤ δ / 4 := by
    have := hprod (n - N1)
    rw [show N1 + (n - N1) = n by omega] at this
    have := hM1 (n - N1) (by omega)
    linarith
  have hD1 := hDnn n
  have : u n + D n - K ≤ w n := le_max_left _ _
  linarith

lemma sigS_mono {d : ℕ} (J : ℕ → Fin d → ℝ) : Monotone (sigS J) :=
  monotone_nat_of_le_succ (fun n => le_max_left _ _)

lemma sigS_ge_one {d : ℕ} (J : ℕ → Fin d → ℝ) (n : ℕ) : 1 ≤ sigS J n := by
  induction n with
  | zero => simp [sigS]
  | succ n ih => exact le_trans ih (le_max_left _ _)

lemma eucl_le_sigS {d : ℕ} (J : ℕ → Fin d → ℝ) (n : ℕ) : 1 + euclNorm (J n) ≤ sigS J (n + 1) :=
  le_max_right _ _

lemma bdd_of_ev (f : ℕ → ℝ) (B : ℝ) (h : ∀ᶠ n in atTop, f n ≤ B) :
    ∃ P, 0 ≤ P ∧ ∀ n, f n ≤ P := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 h
  refine ⟨|B| + ∑ k ∈ Finset.range N1, |f k|, by positivity, fun n => ?_⟩
  have hs : 0 ≤ ∑ k ∈ Finset.range N1, |f k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rcases lt_or_ge n N1 with hn | hn
  · have := Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hn)
    have := le_abs_self (f n)
    have := abs_nonneg B
    linarith
  · have := hN1 n hn
    have := le_abs_self B
    linarith

theorem det {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (α : ℝ) (hα : 0 < α ∧ α < 1)
    (T : (Fin d → ℝ) → (Fin d → ℝ))
    (hT : ∀ x y, wNorm ν (T x - T y) ≤ α * wNorm ν (x - y))
    (Jstar : Fin d → ℝ) (hJstar : T Jstar = Jstar) (ε : ℝ)
    (a : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop)
    (ha0 : Tendsto a atTop (𝓝 0))
    (J e M : ℕ → Fin d → ℝ) (hAVI : IsAVI T a J e M)
    (hconv : ∀ i, ∃ L, Tendsto
      (fun n => ∑ k ∈ Finset.range n, a k * (M (k + 1) i / sigS J (k + 1))) atTop (𝓝 L))
    (he : ∀ δ > 0, ∀ᶠ n in atTop, wNorm ν (e n) ≤ ε + δ) :
    (∃ C : ℝ, ∀ n, euclNorm (J n) ≤ C) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, wNorm ν (J n - Jstar) ≤ ε / (1 - α) + δ := by
  choose L hL using hconv
  set σ := sigS J with hσdef
  set r : ℕ → Fin d → ℝ :=
    fun n i => ∑ k ∈ Finset.range n, a k * (M (k + 1) i / σ (k + 1)) - L i with hrdef
  set ρ : ℕ → ℝ := fun n => wNorm ν (r n) with hρdef
  have hρnn : ∀ n, 0 ≤ ρ n := fun n => wN_nonneg hν _
  have hρ0 : Tendsto ρ atTop (𝓝 0) := by
    have hr : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 0) := fun i => by
      simpa [hrdef] using (hL i).sub_const (L i)
    have hsum : Tendsto (fun n => ∑ i, |r n i| / ν i) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ (α := Fin d))
        (fun i _ => ((hr i).abs).div_const (ν i))
      simpa using this
    exact squeeze_zero (fun n => wN_nonneg hν _) (fun n => wN_le_sum hν _) hsum
  have hσ1 : ∀ n, 1 ≤ σ n := sigS_ge_one J
  have hσm : Monotone σ := sigS_mono J
  have hkey : ∀ n i, a n * M (n + 1) i = σ (n + 1) * (r (n + 1) i - r n i) := by
    intro n i
    have : σ (n + 1) ≠ 0 := by linarith [hσ1 (n + 1)]
    simp only [hrdef, Finset.sum_range_succ]; field_simp; ring
  set R := Rseq a M with hRdef
  set Q : ℕ → Fin d → ℝ := fun n => R n - σ n • r n with hQdef
  set x : ℕ → Fin d → ℝ := fun n => J n - Jstar with hxdef
  set z : ℕ → Fin d → ℝ := fun n => x n - R n with hzdef
  have hQrec : ∀ n, Q (n + 1) = (1 - a n) • Q n + (-(a n * σ n + (σ (n + 1) - σ n))) • r n := by
    intro n; funext i
    have := hkey n i
    simp only [hQdef, hRdef, Rseq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have hzrec : ∀ n, z (n + 1) = (1 - a n) • z n + a n • ((T (J n) - T Jstar) + e n) := by
    intro n; funext i
    have h := congrFun (hAVI n) i
    simp only [hzdef, hxdef, hRdef, Rseq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h ⊢
    rw [hJstar, h]; ring
  set W := wNorm ν with hW
  have hWnn : ∀ v, 0 ≤ W v := wN_nonneg hν
  have hQn : ∀ n, a n ≤ 1 →
      W (Q (n + 1)) ≤ (1 - a n) * W (Q n) + (a n * σ n + (σ (n + 1) - σ n)) * ρ n := by
    intro n hn
    rw [hQrec n]
    refine (wN_comb hν _ _ _ _).trans (le_of_eq ?_)
    have h1 : 0 ≤ a n * σ n + (σ (n + 1) - σ n) := by
      have := hσm (Nat.le_succ n)
      have := mul_nonneg (ha_nonneg n) (le_trans zero_le_one (hσ1 n))
      linarith
    rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg h1]
  have hxzR : ∀ n, W (x n) ≤ W (z n) + W (R n) := by
    intro n
    have : x n = z n + R n := by simp [hzdef]
    rw [this]; exact wN_add hν _ _
  have hzn : ∀ n, a n ≤ 1 →
      W (z (n + 1)) ≤ (1 - (1 - α) * a n) * W (z n) + a n * (α * W (R n) + W (e n)) := by
    intro n hn
    rw [hzrec n]
    have h1 := wN_comb hν (1 - a n) (a n) (z n) ((T (J n) - T Jstar) + e n)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (ha_nonneg n)] at h1
    have h2 : W ((T (J n) - T Jstar) + e n) ≤ α * (W (z n) + W (R n)) + W (e n) := by
      refine (wN_add hν _ _).trans ?_
      have h0 : W (T (J n) - T Jstar) ≤ α * W (x n) := hT (J n) Jstar
      have h3 := hxzR n
      have : α * W (x n) ≤ α * (W (z n) + W (R n)) := mul_le_mul_of_nonneg_left h3 hα.1.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (ha_nonneg n)
    nlinarith
  have hRQ : ∀ n, W (R n) ≤ W (Q n) + σ n * ρ n := by
    intro n
    have : R n = (1 : ℝ) • Q n + σ n • r n := by simp [hQdef]
    rw [this]
    refine (wN_comb hν _ _ _ _).trans (le_of_eq ?_)
    rw [abs_one, abs_of_nonneg (by linarith [hσ1 n])]; ring
  obtain ⟨E, hE0, hE⟩ := bdd_of_ev (fun n => W (e n)) (ε + 1) (he 1 one_pos)
  have ha1 : ∀ᶠ n in atTop, a n ≤ 1 :=
    (ha0.eventually (gt_mem_nhds one_pos)).mono (fun n h => h.le)
  -- boundedness
  set c₁ := ∑ i, ν i with hc₁
  have hc₁0 : 0 ≤ c₁ := Finset.sum_nonneg (fun i _ => (hν i).le)
  set η := (1 - α) / (4 * (c₁ + 1)) with hη
  have hη0 : 0 < η := by apply div_pos <;> linarith [hα.2]
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((hρ0.eventually (ge_mem_nhds hη0)).and ha1)
  set A := W (Q N0) with hA
  have hA0 : 0 ≤ A := hWnn _
  have claim1 : ∀ n ≥ N0, W (Q n) ≤ A + η * σ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => nlinarith [hσ1 N0]
    | succ n hn ih =>
      obtain ⟨hρn, han⟩ := hN0 n hn
      have h1 := hQn n han
      have h2 : 0 ≤ a n * σ n + (σ (n + 1) - σ n) := by
        have := hσm (Nat.le_succ n)
        have := mul_nonneg (ha_nonneg n) (le_trans zero_le_one (hσ1 n))
        linarith
      have h3 := mul_le_mul_of_nonneg_left hρn h2
      have h4 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - a n)
      have h5 : 0 ≤ a n * A := mul_nonneg (ha_nonneg n) hA0
      nlinarith
  have hRb : ∀ n ≥ N0, W (R n) ≤ A + 2 * η * σ n := by
    intro n hn
    have h1 := hRQ n
    have h2 := claim1 n hn
    have h3 := mul_le_mul_of_nonneg_left (hN0 n hn).1 (by linarith [hσ1 n] : 0 ≤ σ n)
    linarith
  set Bz : ℕ → ℝ := fun n => max (W (z N0)) ((α * A + E + 2 * α * η * σ n) / (1 - α)) with hBz
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hαAE : 0 ≤ α * A + E := add_nonneg (mul_nonneg hα.1.le hA0) hE0
  have hαη : 0 ≤ 2 * α * η := by have := hα.1; positivity
  have claim2 : ∀ n ≥ N0, W (z n) ≤ Bz n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ n hn ih =>
      have han := (hN0 n hn).2
      have h1 := hzn n han
      have h2 : α * A + E + 2 * α * η * σ n ≤ (1 - α) * Bz n := by
        have := le_max_right (W (z N0)) ((α * A + E + 2 * α * η * σ n) / (1 - α))
        rw [div_le_iff₀ h1α] at this
        simp only [hBz]; linarith
      have h3 : α * W (R n) ≤ α * (A + 2 * η * σ n) :=
        mul_le_mul_of_nonneg_left (hRb n hn) hα.1.le
      have h4 : 0 ≤ 1 - (1 - α) * a n := by nlinarith [ha_nonneg n]
      have h5 := mul_le_mul_of_nonneg_left ih h4
      have h6 : a n * (α * W (R n) + W (e n)) ≤ a n * ((1 - α) * Bz n) := by
        apply mul_le_mul_of_nonneg_left _ (ha_nonneg n)
        have := hE n; linarith
      have h7 : Bz n ≤ Bz (n + 1) := by
        apply max_le_max le_rfl
        apply div_le_div_of_nonneg_right _ h1α.le
        have := hσm (Nat.le_succ n)
        nlinarith
      nlinarith
  have hθ : 2 * α * η / (1 - α) + 2 * η = 1 / (2 * (c₁ + 1)) := by
    rw [hη]; field_simp; ring
  set C₃ := c₁ * (W (z N0) + (α * A + E) / (1 - α) + A) + c₁ * W Jstar with hC₃
  have hJb : ∀ n ≥ N0, euclNorm (J n) ≤ C₃ + σ n / 2 := by
    intro n hn
    have h1 := eucl_le hν (J n)
    have h2 : W (J n) ≤ W (x n) + W Jstar := by
      have : J n = x n + Jstar := by simp [hxdef]
      rw [this]; exact wN_add hν _ _
    have h3 := hxzR n
    have h4 := claim2 n hn
    have h5 := hRb n hn
    have h6 : Bz n ≤ W (z N0) + (α * A + E) / (1 - α) + 2 * α * η / (1 - α) * σ n := by
      have e1 : (α * A + E + 2 * α * η * σ n) / (1 - α)
          = (α * A + E) / (1 - α) + 2 * α * η / (1 - α) * σ n := by field_simp
      have : 0 ≤ (α * A + E) / (1 - α) := div_nonneg hαAE h1α.le
      have : 0 ≤ 2 * α * η / (1 - α) * σ n :=
        mul_nonneg (div_nonneg hαη h1α.le) (by linarith [hσ1 n])
      apply max_le
      · linarith [hWnn (z N0)]
      · rw [e1]; linarith [hWnn (z N0)]
    have h7 : W (x n) ≤ (W (z N0) + (α * A + E) / (1 - α) + A) + 1 / (2 * (c₁ + 1)) * σ n := by
      rw [← hθ]; nlinarith
    have h8 : euclNorm (J n) ≤ c₁ * (W (z N0) + (α * A + E) / (1 - α) + A) + c₁ * W Jstar
        + c₁ * (1 / (2 * (c₁ + 1))) * σ n := by
      have := mul_le_mul_of_nonneg_left (h2.trans (add_le_add h7 le_rfl)) hc₁0
      linarith
    have h9 : c₁ * (1 / (2 * (c₁ + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h10 := mul_le_mul_of_nonneg_right h9 (by linarith [hσ1 n] : 0 ≤ σ n)
    linarith
  have hC₃0 : 0 ≤ C₃ := by
    have : 0 ≤ (α * A + E) / (1 - α) := div_nonneg hαAE h1α.le
    have := hWnn (z N0); have := hWnn Jstar
    have : 0 ≤ W (z N0) + (α * A + E) / (1 - α) + A := by linarith
    have := mul_nonneg hc₁0 this
    have := mul_nonneg hc₁0 (hWnn Jstar)
    linarith
  set S := max (σ N0) (2 * (1 + C₃)) with hS
  have claim3 : ∀ n ≥ N0, σ n ≤ S := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ n hn ih =>
      have h1 := hJb n hn
      have h2 : 2 * (1 + C₃) ≤ S := le_max_right _ _
      show max (σ n) (1 + euclNorm (J n)) ≤ S
      exact max_le ih (by linarith)
  have hσS : ∀ n, σ n ≤ S := by
    intro n
    rcases le_total n N0 with h | h
    · exact (hσm h).trans (le_max_left _ _)
    · exact claim3 n h
  have hS1 : 1 ≤ S := (hσ1 0).trans (hσS 0)
  refine ⟨⟨S, fun n => ?_⟩, ?_⟩
  · have := eucl_le_sigS J n
    have := hσS (n + 1)
    simp only [hσdef] at *
    linarith
  -- limit part
  obtain ⟨P, hP0, hP⟩ := bdd_of_ev ρ 1 ((hρ0.eventually (ge_mem_nhds one_pos)))
  have hdsum : Summable (fun n => σ (n + 1) - σ n) := by
    refine summable_of_sum_range_le (c := S) (fun n => by linarith [hσm (Nat.le_succ n)])
      (fun n => ?_)
    rw [Finset.sum_range_sub (fun n => σ n)]
    linarith [hσS n, hσ1 0]
  have hdQ : Summable (fun n => (σ (n + 1) - σ n) * ρ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by linarith [hσm (Nat.le_succ n)])
      (hρnn n)) (fun n => ?_) (hdsum.mul_right P)
    exact mul_le_mul_of_nonneg_left (hP n) (by linarith [hσm (Nat.le_succ n)])
  have hQlim := lemL (fun n => W (Q n)) a (fun n => σ n * ρ n)
    (fun n => (σ (n + 1) - σ n) * ρ n) 1 0 one_pos ha_nonneg ha_div
    (fun n => mul_nonneg (by linarith [hσm (Nat.le_succ n)]) (hρnn n)) hdQ
    (by
      filter_upwards [ha1] with n hn
      refine ⟨by linarith, ?_⟩
      have := hQn n hn
      linarith)
    (by
      intro δ hδ
      filter_upwards [hρ0.eventually (ge_mem_nhds (by positivity : (0:ℝ) < δ / S))] with n hn
      have h1 := mul_le_mul_of_nonneg_right (hσS n) (hρnn n)
      have h2 := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ S)
      rw [mul_div_cancel₀ _ (by linarith : S ≠ 0)] at h2
      linarith)
  have hRlim : ∀ δ > 0, ∀ᶠ n in atTop, W (R n) ≤ δ := by
    intro δ hδ
    filter_upwards [hQlim (δ / 2) (by positivity),
      hρ0.eventually (ge_mem_nhds (by positivity : (0:ℝ) < δ / 2 / S))] with n h1 hn
    have h3 := mul_le_mul_of_nonneg_right (hσS n) (hρnn n)
    have h2 := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ S)
    rw [mul_div_cancel₀ _ (by linarith : S ≠ 0)] at h2
    have := hRQ n
    simp only [zero_div, zero_add] at h1
    linarith
  have hzlim := lemL (fun n => W (z n)) a (fun n => α * W (R n) + W (e n)) (fun _ => 0)
    (1 - α) ε h1α ha_nonneg ha_div (fun _ => le_rfl) summable_zero
    (by
      filter_upwards [ha1] with n hn
      refine ⟨by nlinarith [ha_nonneg n], ?_⟩
      have := hzn n hn
      linarith)
    (by
      intro δ hδ
      filter_upwards [hRlim (δ / 2) (by positivity), he (δ / 2) (by positivity)] with n h1 h2
      have : α * W (R n) ≤ W (R n) := by nlinarith [hWnn (R n)]
      linarith)
  intro δ hδ
  filter_upwards [hzlim (δ / 2) (by positivity), hRlim (δ / 2) (by positivity)] with n h1 h2
  have := hxzR n
  linarith

lemma real_conv {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) (a : ℕ → ℝ)
    (ha_sq : Summable fun n => a n ^ 2)
    (Y : ℕ → Ω → ℝ)
    (hY_adapt : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y (n + 1)))
    (hY_sq : ∀ n, MemLp (Y (n + 1)) 2 μ)
    (hY_mds : ∀ n, μ[Y (n + 1) | ℱ n] =ᵐ[μ] 0)
    (B : ℝ) (hB : ∀ n, ∫ ω, (Y (n + 1) ω) ^ 2 ∂μ ≤ B) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun n => ∑ i ∈ Finset.range n, a i * Y (i + 1) ω) atTop (𝓝 L) := by
  set N : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, a i * Y (i + 1) ω with hN
  have hNsm : ∀ n, StronglyMeasurable[ℱ n] (N n) := by
    intro n
    show StronglyMeasurable[ℱ n] (fun ω => ∑ i ∈ Finset.range n, a i * Y (i + 1) ω)
    refine Finset.stronglyMeasurable_fun_sum _ (fun i hi => ?_)
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    exact ((hY_adapt i).mono (ℱ.mono hi')).const_mul (a i)
  have hYint : ∀ i, Integrable (Y (i + 1)) μ := fun i => (hY_sq i).integrable (by norm_num)
  have hNmem : ∀ n, MemLp (N n) 2 μ := by
    intro n
    have : N n = ∑ i ∈ Finset.range n, (fun ω => a i * Y (i + 1) ω) := by
      ext ω; simp [hN]
    rw [this]
    exact memLp_finsetSum' _ (fun i _ => (hY_sq i).const_mul (a i))
  have hNint : ∀ n, Integrable (N n) μ := fun n => (hNmem n).integrable (by norm_num)
  have hstep : ∀ n, N (n + 1) = N n + fun ω => a n * Y (n + 1) ω := by
    intro n; ext ω; simp [hN, Finset.sum_range_succ]
  have hmart : Martingale N ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun n => hNsm n) hNint (fun n => ?_)
    have : N (n + 1) - N n = a n • Y (n + 1) := by
      rw [hstep n]; ext ω; simp
    rw [this]
    filter_upwards [condExp_smul (a n) (Y (n + 1)) (ℱ n), hY_mds n] with ω h1 h2
    rw [h1]; simp [h2]
  -- L2 bound
  have hcross : ∀ n, ∫ ω, N n ω * Y (n + 1) ω ∂μ = 0 := by
    intro n
    have hint : Integrable (N n * Y (n + 1)) μ := (hNmem n).integrable_mul (hY_sq n)
    have h1 := condExp_mul_of_stronglyMeasurable_left (hNsm n) hint (hYint n)
    have h2 : μ[N n * Y (n + 1) | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [h1, hY_mds n] with ω a1 a2
      rw [a1]; simp [a2]
    have := integral_condExp (μ := μ) (m := ℱ n) (ℱ.le n) (f := N n * Y (n + 1))
    simp only [Pi.mul_apply] at this
    rw [← this, integral_congr_ae h2]; simp
  have hL2 : ∀ n, ∫ ω, (N n ω) ^ 2 ∂μ ≤ B * ∑ i ∈ Finset.range n, a i ^ 2 := by
    intro n
    induction n with
    | zero => simp [hN]
    | succ n ih =>
      have e : ∀ ω, N (n + 1) ω ^ 2 = N n ω ^ 2 + 2 * a n * (N n ω * Y (n + 1) ω)
          + a n ^ 2 * Y (n + 1) ω ^ 2 := by
        intro ω; rw [hstep n]; simp; ring
      have i1 : Integrable (fun ω => N n ω ^ 2) μ := (hNmem n).integrable_sq
      have i2 : Integrable (fun ω => N n ω * Y (n + 1) ω) μ := (hNmem n).integrable_mul (hY_sq n)
      have i3 : Integrable (fun ω => Y (n + 1) ω ^ 2) μ := (hY_sq n).integrable_sq
      simp_rw [e]
      have i4 : Integrable (fun ω => N n ω ^ 2 + 2 * a n * (N n ω * Y (n + 1) ω)) μ :=
        i1.add (i2.const_mul _)
      have i5 : Integrable (fun ω => a n ^ 2 * Y (n + 1) ω ^ 2) μ := i3.const_mul _
      rw [integral_add i4 i5, integral_add i1 (i2.const_mul _),
        integral_const_mul, integral_const_mul, hcross, Finset.sum_range_succ]
      have := hB n
      have h4 : a n ^ 2 * ∫ ω, Y (n + 1) ω ^ 2 ∂μ ≤ a n ^ 2 * B :=
        mul_le_mul_of_nonneg_left this (sq_nonneg _)
      nlinarith
  have hB0 : 0 ≤ B := le_trans (integral_nonneg (fun ω => sq_nonneg _)) (hB 0)
  set S := ∑' n, a n ^ 2 with hS
  have hpart : ∀ n, ∑ i ∈ Finset.range n, a i ^ 2 ≤ S :=
    fun n => ha_sq.sum_le_tsum _ (fun i _ => sq_nonneg _)
  have hL1 : ∀ n, eLpNorm (N n) 1 μ ≤ ((1 + B * S).toNNReal : ENNReal) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hNint n)]
    show _ ≤ ENNReal.ofReal _
    apply ENNReal.ofReal_le_ofReal
    have : ∫ ω, ‖N n ω‖ ∂μ ≤ ∫ ω, (1 + N n ω ^ 2) ∂μ := by
      apply integral_mono (hNint n).norm (integrable_const _ |>.add (hNmem n).integrable_sq)
      intro ω
      simp only [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs (N n ω), abs_nonneg (N n ω)]
    rw [integral_add (integrable_const _) (hNmem n).integrable_sq] at this
    simp at this
    simp only [Real.norm_eq_abs]
    have h5 := hL2 n
    have h6 : B * ∑ i ∈ Finset.range n, a i ^ 2 ≤ B * S := mul_le_mul_of_nonneg_left (hpart n) hB0
    linarith
  filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hL1] with ω hω
  exact ⟨_, hω⟩

theorem solution {d : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (α : ℝ) (hα : 0 < α ∧ α < 1)
    (T : (Fin d → ℝ) → (Fin d → ℝ))
    (hT : ∀ x y, wNorm ν (T x - T y) ≤ α * wNorm ν (x - y))
    (Jstar : Fin d → ℝ) (hJstar : T Jstar = Jstar)
    (ε : ℝ) (hε : 0 < ε)
    (a : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop)
    (ha_sq : Summable fun n => a n ^ 2)
    (J e M : ℕ → Ω → Fin d → ℝ)
    (hAVI : ∀ ω, IsAVI T a (fun n => J n ω) (fun n => e n ω) (fun n => M n ω))
    (hJ0 : StronglyMeasurable[ℱ 0] (J 0))
    (he_adapt : ∀ n, StronglyMeasurable[ℱ n] (e n))
    (hM_adapt : ∀ n, StronglyMeasurable[ℱ (n + 1)] (M (n + 1)))
    (hM_sq : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_mds : ∀ n, μ[M (n + 1) | ℱ n] =ᵐ[μ] 0)
    (K : ℝ) (hK : 0 < K)
    (hM_var : ∀ n, μ[fun ω => euclNorm (M (n + 1) ω) ^ 2 | ℱ n]
      ≤ᵐ[μ] fun ω => K * (1 + euclNorm (J n ω) ^ 2))
    (hAV3 : ∀ᵐ ω ∂μ, ∀ δ > 0, ∀ᶠ n in atTop, wNorm ν (e n ω) ≤ ε + δ) :
    ∀ᵐ ω ∂μ, (∃ C : ℝ, ∀ n, euclNorm (J n ω) ≤ C) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, wNorm ν (J n ω - Jstar) ≤ ε / (1 - α) + δ := by
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have h := ha_sq.tendsto_atTop_zero
    have := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at this
    exact this.congr (fun n => by simp [Function.comp, Real.sqrt_sq (ha_nonneg n)])
  -- continuity of T
  have hTc : Continuous T := by
    set C := (∑ i, ν i) * α * ∑ j, 1 / ν j with hC
    refine (LipschitzWith.of_dist_le' (K := C) (fun x y => ?_)).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have hn0 : 0 ≤ ‖x - y‖ := norm_nonneg _
    have hS : 0 ≤ ∑ j, 1 / ν j := Finset.sum_nonneg (fun j _ => (one_div_pos.2 (hν j)).le)
    have hνS : ∀ i, ν i ≤ ∑ i, ν i := fun i =>
      Finset.single_le_sum (f := ν) (fun j _ => (hν j).le) (Finset.mem_univ i)
    have hW : wNorm ν (x - y) ≤ (∑ j, 1 / ν j) * ‖x - y‖ := by
      refine (wN_le_sum hν _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (one_div_pos.2 (hν j)).le
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg
      (Finset.sum_nonneg (fun i _ => (hν i).le)) hα.1.le) hS |> fun h => mul_nonneg h hn0)).2 (fun i => ?_)
    rw [Real.norm_eq_abs]
    have h1 := wN_abs hν (T x - T y) i
    have h2 := hT x y
    have h3 : ν i * wNorm ν (T x - T y) ≤ ν i * (α * ((∑ j, 1 / ν j) * ‖x - y‖)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hW hα.1.le)) (hν i).le
    have h4 : ν i * (α * ((∑ j, 1 / ν j) * ‖x - y‖)) ≤ C * ‖x - y‖ := by
      rw [hC]
      have := mul_le_mul_of_nonneg_right (hνS i)
        (mul_nonneg hα.1.le (mul_nonneg hS hn0))
      nlinarith
    linarith
  have hEc : Continuous (fun z : Fin d → ℝ => euclNorm z) := by unfold euclNorm; fun_prop
  -- adaptedness of J
  have hJm : ∀ n, Measurable[ℱ n] (J n) := by
    intro n
    induction n with
    | zero => exact hJ0.measurable
    | succ n ih =>
      have hrec : J (n + 1) = fun ω => J n ω + a n • (T (J n ω) - J n ω + e n ω + M (n + 1) ω) :=
        funext (fun ω => hAVI ω n)
      rw [hrec]
      have h1 : Measurable[ℱ (n + 1)] (J n) := ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl
      have h2 : Measurable[ℱ (n + 1)] (e n) :=
        (he_adapt n).measurable.mono (ℱ.mono (Nat.le_succ n)) le_rfl
      have h3 : Measurable[ℱ (n + 1)] (M (n + 1)) := (hM_adapt n).measurable
      exact h1.add (((((hTc.measurable.comp h1).sub h1).add h2).add h3).const_smul (a n))
  set s : ℕ → Ω → ℝ := fun n ω => sigS (fun k => J k ω) n with hsdef
  have hsm : ∀ n, Measurable[ℱ n] (s (n + 1)) := by
    intro n
    induction n with
    | zero =>
      show Measurable[ℱ 0] (fun ω => max (sigS (fun k => J k ω) 0) (1 + euclNorm (J 0 ω)))
      simp only [sigS]
      exact measurable_const.max (measurable_const.add (hEc.measurable.comp (hJm 0)))
    | succ n ih =>
      show Measurable[ℱ (n + 1)]
        (fun ω => max (s (n + 1) ω) (1 + euclNorm (J (n + 1) ω)))
      exact (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl).max
        (measurable_const.add (hEc.measurable.comp (hJm (n + 1))))
  have hs1 : ∀ n ω, 1 ≤ s n ω := fun n ω => sigS_ge_one (fun k => J k ω) n
  have hsJ : ∀ n ω, 1 + euclNorm (J n ω) ≤ s (n + 1) ω := fun n ω => eucl_le_sigS (fun k => J k ω) n
  have hint : ∀ n, Integrable (M (n + 1)) μ := fun n => (hM_sq n).integrable (by norm_num)
  have hcomp : ∀ j : Fin d, ∀ᵐ ω ∂μ, ∃ L, Tendsto
      (fun n => ∑ k ∈ Finset.range n, a k * (M (k + 1) ω j / s (k + 1) ω)) atTop (𝓝 L) := by
    intro j
    set Y : ℕ → Ω → ℝ := fun n ω => M n ω j / s n ω with hY
    have hMj : ∀ n, MemLp (fun ω => M (n + 1) ω j) 2 μ := fun n => (hM_sq n).eval j
    have hYad : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y (n + 1)) := by
      intro n
      have h1 : Measurable[ℱ (n + 1)] (fun ω => M (n + 1) ω j) :=
        (measurable_pi_apply j).comp (hM_adapt n).measurable
      have h2 : Measurable[ℱ (n + 1)] (s (n + 1)) := (hsm n).mono (ℱ.mono (Nat.le_succ n)) le_rfl
      exact (h1.div h2).stronglyMeasurable
    have hYsq : ∀ n, MemLp (Y (n + 1)) 2 μ := by
      intro n
      refine MemLp.of_le (hMj n) ((hYad n).mono (ℱ.le _)).aestronglyMeasurable
        (Eventually.of_forall (fun ω => ?_))
      simp only [hY, Real.norm_eq_abs, abs_div]
      rw [abs_of_pos (by linarith [hs1 (n + 1) ω] : 0 < s (n + 1) ω)]
      exact div_le_self (abs_nonneg _) (hs1 (n + 1) ω)
    have hYmds : ∀ n, μ[Y (n + 1) | ℱ n] =ᵐ[μ] 0 := by
      intro n
      have heq : Y (n + 1) = (fun ω => (s (n + 1) ω)⁻¹) * (fun ω => M (n + 1) ω j) := by
        funext ω; simp [hY, div_eq_inv_mul]
      have hf : StronglyMeasurable[ℱ n] (fun ω => (s (n + 1) ω)⁻¹) := (hsm n).inv.stronglyMeasurable
      have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) hf
        (by rw [← heq]; exact (hYsq n).integrable (by norm_num)) ((hMj n).integrable (by norm_num))
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp_condExp_comm
        (hint n) (m := ℱ n)
      rw [heq]
      filter_upwards [hpull, h, hM_mds n] with ω h0 h1 h2
      simp only [Function.comp_apply, ContinuousLinearMap.proj_apply] at h1
      have h3 : (μ[fun ω => M (n + 1) ω j | ℱ n]) ω = (μ[M (n + 1) | ℱ n]) ω j := by
        rw [h1]; rfl
      rw [h0]
      simp only [Pi.mul_apply, Pi.zero_apply]
      rw [h3, h2]; simp
    have hYB : ∀ n, ∫ ω, (Y (n + 1) ω) ^ 2 ∂μ ≤ K := by
      intro n
      have hjint : ∀ i, Integrable (fun ω => (M (n + 1) ω i) ^ 2) μ :=
        fun i => ((hM_sq n).eval i).integrable_sq
      set g : Ω → ℝ := fun ω => euclNorm (M (n + 1) ω) ^ 2 with hg
      have hgint : Integrable g μ := by
        have : g = fun ω => ∑ i, (M (n + 1) ω i) ^ 2 := by
          ext ω; simp only [hg]; unfold euclNorm
          rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
        rw [this]; exact integrable_finsetSum _ (fun i _ => hjint i)
      have hgnn : ∀ ω, 0 ≤ g ω := fun ω => sq_nonneg _
      set f : Ω → ℝ := fun ω => ((s (n + 1) ω)⁻¹) ^ 2 with hf
      have hfm : StronglyMeasurable[ℱ n] f := ((hsm n).inv.pow_const 2).stronglyMeasurable
      have hf01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1 := by
        intro ω
        have h1 := hs1 (n + 1) ω
        have : 0 < (s (n + 1) ω)⁻¹ := inv_pos.2 (by linarith)
        have : (s (n + 1) ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        exact ⟨by positivity, by simp only [hf]; nlinarith⟩
      have hfg : Integrable (f * g) μ := by
        refine hgint.mono' ((hfm.mono (ℱ.le n)).aestronglyMeasurable.mul hgint.1)
          (Eventually.of_forall (fun ω => ?_))
        simp only [Pi.mul_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg (hf01 ω).1 (hgnn ω))]
        nlinarith [hf01 ω, hgnn ω]
      have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) hfm hfg hgint
      have i1 : ∫ ω, (Y (n + 1) ω) ^ 2 ∂μ ≤ ∫ ω, (f * g) ω ∂μ := by
        apply integral_mono (hYsq n).integrable_sq hfg
        intro ω
        simp only [hY, Pi.mul_apply, hf, hg]
        have hj : (M (n + 1) ω j) ^ 2 ≤ euclNorm (M (n + 1) ω) ^ 2 := by
          unfold euclNorm
          rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
          exact Finset.single_le_sum (f := fun i => (M (n + 1) ω i) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j)
        rw [div_pow, div_eq_mul_inv, mul_comm, inv_pow]
        exact mul_le_mul_of_nonneg_left hj (by positivity)
      have i2 : ∫ ω, (f * g) ω ∂μ = ∫ ω, (μ[f * g | ℱ n]) ω ∂μ :=
        (integral_condExp (ℱ.le n)).symm
      have i3 : ∫ ω, (μ[f * g | ℱ n]) ω ∂μ ≤ ∫ _ω, K ∂μ := by
        apply integral_mono_ae integrable_condExp (integrable_const _)
        filter_upwards [hpull, hM_var n] with ω h1 h2
        rw [h1]
        simp only [Pi.mul_apply]
        have h3 := hsJ n ω
        have h4 := hs1 (n + 1) ω
        have h5 : 0 ≤ euclNorm (J n ω) := Real.sqrt_nonneg _
        have h6 : f ω * (K * (1 + euclNorm (J n ω) ^ 2)) ≤ K := by
          simp only [hf]
          rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
          have : 1 + euclNorm (J n ω) ^ 2 ≤ s (n + 1) ω ^ 2 := by nlinarith
          nlinarith
        calc f ω * (μ[g | ℱ n]) ω ≤ f ω * (K * (1 + euclNorm (J n ω) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 (hf01 ω).1
          _ ≤ K := h6
      simp at i3
      linarith
    exact real_conv μ ℱ a ha_sq Y hYad hYsq hYmds K hYB
  have hall := ae_all_iff.2 hcomp
  filter_upwards [hall, hAV3] with ω h1 h2
  exact det ν hν α hα T hT Jstar hJstar ε a ha_nonneg ha_div ha0
    (fun n => J n ω) (fun n => e n ω) (fun n => M n ω) (hAVI ω) h1 h2
