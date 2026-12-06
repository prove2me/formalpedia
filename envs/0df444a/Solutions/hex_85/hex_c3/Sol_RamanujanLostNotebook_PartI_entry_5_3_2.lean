-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:53:48.766331+00:00
-- url     : https://prove2.me/submissions/7f568ded-6cc8-4d89-87d9-3386af81d1d0

import Definitions.hex_24.hex_de.Def_RamanujanLostNotebook_PartI_ch05_ch05A
import Definitions.hex_dc.hex_54.Def_RamanujanLostNotebook_PartI_ch05_ch05AInt
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_7f.hex_28.Def_RamanujanLostNotebook_PartI_ch05_ch05EpsNumer
import Definitions.hex_e1.hex_a6.Def_RamanujanLostNotebook_PartI_ch05_ch05Gaussian
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_3f.hex_f2.Def_RamanujanLostNotebook_PartI_ch05_ch05Y
import Definitions.hex_28.hex_9a.Def_RNotes_PartI_Chapter05_Entry_5_3_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_3_2`

Title: Periodic fraction and its continued positive root.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.3.2, p. 135, eq. (5.3.5), (5.3.8)–(5.3.9).
Follows from: `RNotes.PartI.Chapter05.Entry_5_3_2.entry_5_3_2`, which is a corrected version: Z is the root of (5.3.5) of least modulus, because the printed positive-sign reading (principal square root, rnote `Entry_5_3_2.Zplus`) is refuted in `RNotes/Refutations/Entry_5_3_2_Refutation.lean`; `RNotes.PartI.Chapter05.Entry_5_3_2.entry_5_3_2_root` concerns Zplus and does not apply; no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: the node fixes Z by a square-root branch s continued along t ↦ (t a, t λ) on [0,1] (s 0 = 1, s t^2 = discriminant, 2 λ Z = -Y + s 1), while rnote's Z is the least-modulus root. The node needs a continuous branch s to exist and to end at the least-modulus root; neither fact is in rnote (unchecked gap, the main work of this bridge).
Difference: extra conjunct ch05AInt a q (n-1) ≠ 0; proved inside the proof of entry_5_3_2 (local hD, via private block_good) but not exported.
Difference: extra conjunct ∀ N, ch05Q 0 (ch05EpsNumer n a q lam) 1 N ≠ 0; not exported. Q does not depend on the first partial numerator 1, so StrictCF.Q_ne_zero applied to the sequence with that entry replaced may give it (unchecked).
Difference: rnote also asserts minimality of ‖Z‖ among roots; the node drops it.
Difference: ch05EpsNumer = rnote `Entry_5_3_2.numer` (same body); ch05Y n a q lam vs `Entry_5_3_2.Y n a q lam` (same body up to the Aint argument order); right side (-a)^n q^(n(n+1)/2) written inline vs `Entry_5_3_2.c n a q`.
Difference: continued fractions use the platform ch05P b0 a b / ch05Q b0 a b (continuant pairs with P_(-1)=1, P_0=b0, Q_(-1)=0, Q_0=1) vs rnote `RNotes.PartI.Chapter05.ContinuedFractionDefs.cfP`/`cfQ` (and `P`/`Q` = cfP/cfQ with denominators 1); same recurrence, so ch05P 0 = cfP and ch05Q b0 = cfQ by induction (unchecked in Lean).
Difference: ch05AInt a q n vs rnote `RNotes.PartI.Chapter05.Entry_5_3_1.Aint q a n` (arguments a, q swapped); same conventions A_(-1)=1, A_(-2)=0 and same finite sum, but the Gaussian coefficient differs in form: platform ch05Gaussian uses [n+1,k+1] = [n,k] + q^(k+1) [n,k+1], rnote uses RNotesQseries.gaussianBinom with [n+1,k+1] = [n,k+1] + q^(n-k) [n,k]. rnote's private lemma `pascal_alt'` in Entry_5_3_1 (from `PartI.Ch03.gaussianBinom_pascal_alt`) gives the platform
recursion for gaussianBinom, so ch05Gaussian = gaussianBinom by induction; no such equality lemma is exported (unchecked).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
open RNotes.PartI.Chapter05.StrictCF
open RNotes.PartI.Chapter05.Entry_5_3_1
open RNotes.PartI.Chapter05.Entry_5_3_2

private lemma e532_gaussian (q : ℂ) (n k : ℕ) :
    ch05Gaussian q n k = RNotesQseries.gaussianBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp only [ch05Gaussian,
      RNotesQseries.gaussianBinom_zero_right,
      RNotesQseries.gaussianBinom_zero_left_succ]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [ch05Gaussian, RNotesQseries.gaussianBinom_zero_right]
    | succ k =>
      simp only [ch05Gaussian, ih]
      by_cases hk : k ≤ n
      · rw [RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt q n k hk]
        exact add_comm _ _
      · have h0 : RNotesQseries.gaussianBinom q n k = 0 :=
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
        have h1 : RNotesQseries.gaussianBinom q n (k+1) = 0 :=
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
        have h2 : RNotesQseries.gaussianBinom q (n+1) (k+1) = 0 :=
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
        simp only [h0, h1, h2, mul_zero, add_zero]

private lemma e532_A (a q : ℂ) (n : ℕ) :
    ch05A a q n = A q a n := by
  simp only [ch05A, A, e532_gaussian]

private lemma e532_AInt (a q : ℂ) (n : ℤ) :
    ch05AInt a q n = Aint q a n := by
  simp only [ch05AInt, Aint, e532_A]

private lemma e532_Y (n : ℕ) (a q lam : ℂ) :
    ch05Y n a q lam = Y n a q lam := by
  simp only [ch05Y, Y, e532_AInt]

private lemma e532_numer (n : ℕ) (a q lam : ℂ) :
    ch05EpsNumer n a q lam = numer n a q lam := rfl

private lemma e532_continuants (a b : ℕ → ℂ) (N : ℕ) :
    ch05Continuants 0 a b N =
      (((gpq a b N).1, (gpq a b (N+1)).1),
       ((gpq a b N).2, (gpq a b (N+1)).2)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [ch05Continuants, ih, gpq, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

private lemma e532_P (a : ℕ → ℂ) (N : ℕ) :
    ch05P 0 a (fun _ => 1) N = P a N := by
  simp only [ch05P, e532_continuants, P, cfP]

private lemma e532_Q (a : ℕ → ℂ) (N : ℕ) :
    ch05Q 0 a (fun _ => 1) N = Q a N := by
  simp only [ch05Q, e532_continuants, Q, cfQ]

-- The stream after the exceptional initial numerator 1.
private noncomputable def e532_epsTail (n : ℕ) (a q lam : ℂ) (k : ℕ) : ℂ :=
  if k % (n+1) = 0 then lam else a*q^(k % (n+1))

private lemma e532_tail_bound (n : ℕ) (a q lam : ℂ) (r : ℝ)
    (ha : ‖a‖ ≤ r) (hl : ‖lam‖ ≤ r) (hq : ‖q‖ ≤ 1) (k : ℕ) :
    ‖e532_epsTail n a q lam k‖ ≤ r := by
  unfold e532_epsTail
  split_ifs
  · exact hl
  · rw [norm_mul, norm_pow]
    calc
      ‖a‖*‖q‖^(k % (n+1)) ≤ ‖a‖*1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq) (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ ≤ r := ha

private lemma e532_pair_congr (u v : ℕ → ℂ) (k l N : ℕ)
    (h : ∀ j : ℕ, u (k+j) = v (l+j)) :
    bp u k N = bp v l N := by
  induction N generalizing k l with
  | zero => rfl
  | succ N ih =>
    have h0 : u k = v l := by simpa only [Nat.add_zero] using h 0
    rw [bp_succ, bp_succ, h0]
    congr 1
    apply ih
    intro j
    simpa only [Nat.add_assoc] using h (1+j)

-- The initial 1 is handled algebraically, outside the strict-disk theorem.
private theorem e532_eps_regular (n : ℕ) (a q lam : ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1/4)
    (hb : ∀ k : ℕ, 1 ≤ k → ‖e532_epsTail n a q lam k‖ ≤ r) :
    (∀ N : ℕ, Q (numer n a q lam) N ≠ 0) ∧
    Tendsto (fun N : ℕ => P (numer n a q lam) N / Q (numer n a q lam) N)
      atTop (𝓝 (1/(1+limit (e532_epsTail n a q lam) 1))) := by
  let u := numer n a q lam
  let b := e532_epsTail n a q lam
  have hfirst : u 1 = 1 := by simp [u, numer]
  have hpair (N : ℕ) : bp u 2 N = bp b 1 N := by
    apply e532_pair_congr
    intro j
    have hh : ¬ 2+j ≤ 1 := by omega
    have he : 2+j-1 = 1+j := by omega
    simp only [u, b, numer, e532_epsTail, if_neg hh, he]
  have ht (N : ℕ) : tail u 2 N = tail b 1 N := by
    unfold tail
    rw [hpair N]
  have hstep (N : ℕ) :
      (bp u 1 (N+1)).2 ≠ 0 ∧ tail u 1 (N+1) = 1/(1+tail b 1 N) := by
    obtain ⟨hd, hs⟩ := tail_regular b r hr hb N 1 (by omega)
    have hd' : (bp u 2 N).2 ≠ 0 := by rw [hpair]; exact hd
    have hs' : ‖tail u 2 N‖ ≤ 1/2 := by rw [ht]; exact hs
    obtain ⟨hden, hval⟩ := tail_step_algebra u 1 N hd' (half_den_ne _ hs')
    rw [hfirst, ht] at hval
    exact ⟨hden, hval⟩
  constructor
  · intro N
    change Q u N ≠ 0
    cases N with
    | zero => simp [Q]
    | succ N =>
      have hd := (hstep N).1
      rw [bp_eq_PQ] at hd
      exact hd
  · have happ (N : ℕ) :
        P u (N+1)/Q u (N+1) = 1/(1+tail b 1 N) := by
      calc
        _ = tail u 1 (N+1) := by unfold tail; rw [bp_eq_PQ]
        _ = _ := (hstep N).2
    obtain ⟨hlim, hsmall⟩ := limit_spec b r hr0 hr hb 1 (by omega)
    have hshift : Tendsto (fun N : ℕ => P u (N+1)/Q u (N+1))
        atTop (𝓝 (1/(1+limit b 1))) := by
      have hh : Tendsto (fun N : ℕ => (1 : ℂ)/(1+tail b 1 N))
          atTop (𝓝 (1/(1+limit b 1))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hlim) (half_den_ne _ hsmall)
      exact hh.congr (fun N => (happ N).symm)
    change Tendsto (fun N : ℕ => P u N/Q u N) atTop (𝓝 (1/(1+limit b 1)))
    apply Metric.tendsto_atTop.2
    intro eps heps
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hshift eps heps
    refine ⟨M+1, ?_⟩
    intro N hN
    have h := hM (N-1) (by omega)
    simpa only [show N-1+1=N by omega] using h

-- Geometric error against the actual limit (uniform in the coefficient stream).
private lemma e532_tail_error (b : ℕ → ℂ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r < 1/4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) (N k : ℕ)
    (hk : 1 ≤ k) :
    ‖tail b k N - limit b k‖ ≤ (1/2 : ℝ)*(4*r)^N := by
  induction N generalizing k with
  | zero =>
    simpa [tail, bp_zero, norm_neg] using (limit_spec b r hr0 hr hb k hk).2
  | succ N ih =>
    rw [tail_rec b r hr hb k N hk, limit_rec b r hr0 hr hb k hk]
    calc
      _ ≤ 4*r*‖tail b (k+1) N-limit b (k+1)‖ :=
        step_contract _ _ _ r hr0 (hb k hk)
          (tail_regular b r hr hb N (k+1) (by omega)).2
          (limit_spec b r hr0 hr hb (k+1) (by omega)).2
      _ ≤ 4*r*((1/2 : ℝ)*(4*r)^N) :=
        mul_le_mul_of_nonneg_left (ih (k+1) (by omega)) (by positivity)
      _ = (1/2 : ℝ)*(4*r)^(N+1) := by rw [pow_succ]; ring

private lemma e532_bp_cont (b : ℝ → ℕ → ℂ)
    (hb : ∀ k, Continuous (fun t => b t k)) (N k : ℕ) :
    Continuous (fun t => bp (b t) k N) := by
  induction N generalizing k with
  | zero =>
    simpa only [bp_zero] using
      (continuous_const : Continuous (fun _ : ℝ => ((0,1) : ℂ × ℂ)))
  | succ N ih =>
    have h := ih (k+1)
    simpa only [bp_succ, step, Pi.mul_apply, Pi.add_apply] using
      ((hb k).mul h.snd).prodMk (h.fst.add h.snd)

private lemma e532_tail_cont (b : ℝ → ℕ → ℂ) (S : Set ℝ)
    (r : ℝ) (hr : r < 1/4)
    (hb : ∀ t ∈ S, ∀ k, 1 ≤ k → ‖b t k‖ ≤ r)
    (hc : ∀ k, Continuous (fun t => b t k)) (N k : ℕ) (hk : 1 ≤ k) :
    ContinuousOn (fun t => tail (b t) k N) S := by
  unfold tail
  have hp := e532_bp_cont b hc N k
  exact hp.fst.continuousOn.div hp.snd.continuousOn
    (fun t ht => (tail_regular (b t) r hr (hb t ht) N k hk).1)

-- Epsilon-delta proof of continuity of the uniform limit.
private lemma e532_limit_cont (b : ℝ → ℕ → ℂ) (S : Set ℝ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1/4)
    (hb : ∀ t ∈ S, ∀ k, 1 ≤ k → ‖b t k‖ ≤ r)
    (hc : ∀ k, Continuous (fun t => b t k)) :
    ContinuousOn (fun t => limit (b t) 1) S := by
  have hp : Tendsto (fun N : ℕ => (4*r)^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)
  have hg : Tendsto (fun N : ℕ => (1/2 : ℝ)*(4*r)^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop
        (𝓝 (1/2 : ℝ))).mul hp
  apply Metric.continuousOn_iff.2
  intro t ht eps heps
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (eps/3) (by positivity)
  have hsmall : (1/2 : ℝ)*(4*r)^N < eps/3 := by
    have h := hN N le_rfl
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (show 0 ≤ (1/2 : ℝ)*(4*r)^N by positivity)] using h
  obtain ⟨delta, hd, hd'⟩ :=
    Metric.continuousOn_iff.1 (e532_tail_cont b S r hr hb hc N 1 (by omega))
      t ht (eps/3) (by positivity)
  refine ⟨delta, hd, ?_⟩
  intro u hu hud
  have hu' : dist (limit (b u) 1) (tail (b u) 1 N) < eps/3 := by
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (e532_tail_error (b u) r hr0 hr (hb u hu) N 1 (by omega)) hsmall
  have ht' : dist (tail (b t) 1 N) (limit (b t) 1) < eps/3 := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (e532_tail_error (b t) r hr0 hr (hb t ht) N 1 (by omega)) hsmall
  have hm := hd' u hu hud
  calc
    dist (limit (b u) 1) (limit (b t) 1) ≤
        dist (limit (b u) 1) (tail (b u) 1 N) +
          dist (tail (b u) 1 N) (limit (b t) 1) := dist_triangle _ _ _
    _ ≤ dist (limit (b u) 1) (tail (b u) 1 N) +
          (dist (tail (b u) 1 N) (tail (b t) 1 N) +
            dist (tail (b t) 1 N) (limit (b t) 1)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < eps := by linarith

private lemma e532_scale_norm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    ‖(t : ℂ)*z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  calc
    t*‖z‖ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _

-- Domain of the finite block at terminal eta = 0.
private lemma e532_cf_good (q : ℂ) (hq : ‖q‖ ≤ 1) (m : ℕ)
    (a : ℂ) (ha : ‖a‖ ≤ 1/4) :
    cfDefined q 0 m a ∧ ‖cf q 0 m a‖ ≤ 2 := by
  induction m generalizing a with
  | zero => norm_num [cfDefined, cf]
  | succ m ih =>
    have haq : ‖a*q‖ ≤ 1/4 := by
      rw [norm_mul]
      calc
        ‖a‖*‖q‖ ≤ ‖a‖*1 := mul_le_mul_of_nonneg_left hq (norm_nonneg a)
        _ = ‖a‖ := mul_one _
        _ ≤ 1/4 := ha
    obtain ⟨hd, hx⟩ := ih (a*q) haq
    have hs : ‖a*q*cf q 0 m (a*q)‖ ≤ 1/2 := by
      rw [norm_mul]
      calc
        ‖a*q‖*‖cf q 0 m (a*q)‖ ≤ (1/4 : ℝ)*2 :=
          mul_le_mul haq hx (norm_nonneg _) (by norm_num)
        _ = 1/2 := by norm_num
    refine ⟨⟨hd, half_den_ne _ hs⟩, ?_⟩
    change ‖1/(1+a*q*cf q 0 m (a*q))‖ ≤ 2
    have h := half_den _ hs
    rw [norm_div, norm_one]
    apply (div_le_iff₀ (show 0 < ‖1+a*q*cf q 0 m (a*q)‖ by linarith)).2
    linarith

private lemma e532_A_ne (n : ℕ) (hn : 0 < n) (a q : ℂ)
    (ha : ‖a‖ ≤ 1/4) (hq : ‖q‖ ≤ 1) :
    Aint q a ((n : ℤ)-1) ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
  have hc : (n : ℤ)-1 = (m : ℤ) := by omega
  rw [hc]
  simpa only [zero_mul, add_zero] using
    (entry_5_3_1_iv q 0 a m (e532_cf_good q hq m a ha).1).1

private lemma e532_A_zero (q : ℂ) (n : ℕ) : Aint q (0 : ℂ) (n : ℤ) = 1 := by
  induction n with
  | zero =>
    simpa [Aint] using (entry_5_3_1_iii q (0 : ℂ) 0)
  | succ n ih =>
    have hc : (((n+1 : ℕ) : ℤ)-1) = (n : ℤ) := by omega
    simpa only [zero_mul, add_zero, hc, ih] using (entry_5_3_1_iii q (0 : ℂ) (n+1))

private lemma e532_A_cont (q a : ℂ) (n : ℤ) :
    Continuous (fun t : ℝ => Aint q ((t : ℂ)*a) n) := by
  by_cases hm : n = -1
  · simpa only [Aint, if_pos hm] using
      (continuous_const : Continuous (fun _ : ℝ => (1 : ℂ)))
  · by_cases hz : n < 0
    · simpa only [Aint, if_neg hm, if_pos hz] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · simp only [Aint, if_neg hm, if_neg hz, A]
      let f : ℕ → ℝ → ℂ := fun j t =>
        ((t : ℂ)*a)^j * q^(j^2) * RNotesQseries.gaussianBinom q (n.toNat-j+1) j
      have hf (j : ℕ) : Continuous (f j) := by
        dsimp only [f]
        fun_prop
      have hs (s : Finset ℕ) : Continuous (fun t : ℝ => ∑ j ∈ s, f j t) := by
        classical
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using
            (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
        | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (hf j).add ih
      exact hs _

-- Work in the source definitions.  At each t use the already proved
-- convergence theorem to identify the root with D(t) X(t) - B(t).
private theorem e532_source (n : ℕ) (hn : 0 < n) (a q lam : ℂ)
    (ha : ‖a‖ < 1/4) (hl : ‖lam‖ < 1/4) (hq : ‖q‖ ≤ 1) :
    Aint q a ((n : ℤ)-1) ≠ 0 ∧
    (∀ N : ℕ, Q (numer n a q lam) N ≠ 0) ∧
    ∃ (Z : ℂ) (s : ℝ → ℂ),
      ContinuousOn s (Set.Icc 0 1) ∧ s 0 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        s t ^ 2 = Y n ((t : ℂ)*a) q ((t : ℂ)*lam)^2 +
          4*(t : ℂ)*lam*c n ((t : ℂ)*a) q) ∧
      2*lam*Z = -Y n a q lam + s 1 ∧
      lam*Z^2 + Y n a q lam*Z = c n a q ∧
      Tendsto (fun N : ℕ => P (numer n a q lam) N / Q (numer n a q lam) N) atTop
        (𝓝 ((Aint q (a*q) ((n : ℤ)-2)+Z)/Aint q a ((n : ℤ)-1))) := by
  let S : Set ℝ := Set.Icc 0 1
  let r : ℝ := max ‖a‖ ‖lam‖
  let b : ℝ → ℕ → ℂ := fun t => e532_epsTail n ((t : ℂ)*a) q ((t : ℂ)*lam)
  have hr0 : 0 ≤ r := (norm_nonneg a).trans (le_max_left _ _)
  have hr : r < 1/4 := max_lt ha hl
  have hsa (t : ℝ) (ht : t ∈ S) : ‖(t : ℂ)*a‖ ≤ ‖a‖ := e532_scale_norm t ht a
  have hsl (t : ℝ) (ht : t ∈ S) : ‖(t : ℂ)*lam‖ ≤ ‖lam‖ := e532_scale_norm t ht lam
  have hb (t : ℝ) (ht : t ∈ S) (k : ℕ) (_hk : 1 ≤ k) : ‖b t k‖ ≤ r :=
    e532_tail_bound n ((t : ℂ)*a) q ((t : ℂ)*lam) r
      ((hsa t ht).trans (le_max_left _ _)) ((hsl t ht).trans (le_max_right _ _)) hq k
  have hbc (k : ℕ) : Continuous (fun t => b t k) := by
    dsimp only [b, e532_epsTail]
    split_ifs <;> fun_prop
  have hlimcont := e532_limit_cont b S r hr0 hr hb hbc
  let X : ℝ → ℂ := fun t => 1/(1+limit (b t) 1)
  have hXcont : ContinuousOn X S :=
    continuousOn_const.div (continuousOn_const.add hlimcont)
      (fun t ht => half_den_ne _ (limit_spec (b t) r hr0 hr (hb t ht) 1 (by omega)).2)
  let D : ℝ → ℂ := fun t => Aint q ((t : ℂ)*a) ((n : ℤ)-1)
  let B : ℝ → ℂ := fun t => Aint q (((t : ℂ)*a)*q) ((n : ℤ)-2)
  let Yt : ℝ → ℂ := fun t => Y n ((t : ℂ)*a) q ((t : ℂ)*lam)
  let Z : ℝ → ℂ := fun t => D t * X t - B t
  let s : ℝ → ℂ := fun t => Yt t + 2*((t : ℂ)*lam)*Z t
  have hD (t : ℝ) (ht : t ∈ S) : D t ≠ 0 :=
    e532_A_ne n hn ((t : ℂ)*a) q ((hsa t ht).trans ha.le) hq
  have hreg (t : ℝ) (ht : t ∈ S) :=
    e532_eps_regular n ((t : ℂ)*a) q ((t : ℂ)*lam) r hr0 hr (hb t ht)
  have hZspec (t : ℝ) (ht : t ∈ S) :
      ((t : ℂ)*lam)*Z t^2 + Yt t*Z t = c n ((t : ℂ)*a) q ∧
      Tendsto (fun N : ℕ =>
        P (numer n ((t : ℂ)*a) q ((t : ℂ)*lam)) N /
          Q (numer n ((t : ℂ)*a) q ((t : ℂ)*lam)) N)
        atTop (𝓝 ((B t+Z t)/D t)) := by
    obtain ⟨W, hW, _, hWlim⟩ :=
      RNotes.PartI.Chapter05.Entry_5_3_2.entry_5_3_2 n hn
        ((t : ℂ)*a) q ((t : ℂ)*lam) ((hsa t ht).trans_lt ha) ((hsl t ht).trans_lt hl) hq
    have hXlim := (hreg t ht).2
    change Tendsto (fun N : ℕ =>
        P (numer n ((t : ℂ)*a) q ((t : ℂ)*lam)) N /
          Q (numer n ((t : ℂ)*a) q ((t : ℂ)*lam)) N) atTop (𝓝 (X t)) at hXlim
    have he := tendsto_nhds_unique hXlim hWlim
    change X t = (B t+W)/D t at he
    have hmul := (eq_div_iff (hD t ht)).mp he
    have hZW : Z t = W := by
      dsimp only [Z]
      linear_combination hmul
    refine ⟨?_, ?_⟩
    · rw [hZW]; exact hW
    · rw [hZW]; exact hWlim
  have hDc : Continuous D := e532_A_cont q a ((n : ℤ)-1)
  have hBc : Continuous B := by
    simpa only [B, mul_assoc] using (e532_A_cont q (a*q) ((n : ℤ)-2))
  have hLc : Continuous (fun t : ℝ => (t : ℂ)*lam) :=
    Complex.continuous_ofReal.mul continuous_const
  have hYc : Continuous Yt := by
    change Continuous (fun t : ℝ =>
      Aint q ((t : ℂ)*a) (n : ℤ) + ((t : ℂ)*lam)*B t)
    exact (e532_A_cont q a (n : ℤ)).add (hLc.mul hBc)
  have hZc : ContinuousOn Z S := (hDc.continuousOn.mul hXcont).sub hBc.continuousOn
  have hsc : ContinuousOn s S :=
    hYc.continuousOn.add ((continuousOn_const.mul hLc.continuousOn).mul hZc)
  have ht1 : (1 : ℝ) ∈ S := by norm_num [S]
  have hQ : ∀ N : ℕ, Q (numer n a q lam) N ≠ 0 := by
    simpa only [Complex.ofReal_one, one_mul] using (hreg 1 ht1).1
  refine ⟨e532_A_ne n hn a q ha.le hq, hQ, Z 1, s, hsc, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s, Yt, Y, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    exact e532_A_zero q n
  · intro t ht
    change (Yt t + 2*((t : ℂ)*lam)*Z t)^2 =
      (Yt t)^2 + 4*(t : ℂ)*lam*c n ((t : ℂ)*a) q
    linear_combination (4*(t : ℂ)*lam) * (hZspec t ht).1
  · simp only [s, Yt, Complex.ofReal_one, one_mul]
    ring
  · simpa only [Yt, Complex.ofReal_one, one_mul] using (hZspec 1 ht1).1
  · simpa only [B, D, Complex.ofReal_one, one_mul] using (hZspec 1 ht1).2

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
open RNotes.PartI.Chapter05.StrictCF
open RNotes.PartI.Chapter05.Entry_5_3_1
open RNotes.PartI.Chapter05.Entry_5_3_2
theorem solution (n : ℕ) (hn : 0 < n) (a q lam : ℂ)
    (ha : ‖a‖ < (1 / 4 : ℝ)) (hl : ‖lam‖ < (1 / 4 : ℝ)) (hq : ‖q‖ ≤ 1) :
    ch05AInt a q ((n : ℤ) - 1) ≠ 0 ∧
    (∀ N : ℕ, ch05Q 0 (ch05EpsNumer n a q lam) (fun _ => 1) N ≠ 0) ∧
    ∃ (Z : ℂ) (s : ℝ → ℂ),
      ContinuousOn s (Set.Icc 0 1) ∧ s 0 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        s t ^ 2 = ch05Y n ((t : ℂ) * a) q ((t : ℂ) * lam) ^ 2 +
          4 * (t : ℂ) * lam * (-((t : ℂ) * a)) ^ n * q ^ (n * (n + 1) / 2)) ∧
      2 * lam * Z = -ch05Y n a q lam + s 1 ∧
      lam * Z ^ 2 + ch05Y n a q lam * Z = (-a) ^ n * q ^ (n * (n + 1) / 2) ∧
      Tendsto (fun N : ℕ => ch05P 0 (ch05EpsNumer n a q lam) (fun _ => 1) N /
        ch05Q 0 (ch05EpsNumer n a q lam) (fun _ => 1) N) atTop
        (𝓝 ((ch05AInt (a * q) q ((n : ℤ) - 2) + Z) /
          ch05AInt a q ((n : ℤ) - 1))) := by
  simpa only [e532_AInt, e532_Y, e532_numer, e532_P, e532_Q, c, mul_assoc] using
    (e532_source n hn a q lam ha hl hq)
