-- Prove2me | solution 1 for GaussProcSparsify.Optimal.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:44:40.591531+00:00
-- url     : https://prove2.me/submissions/70ad751c-29b2-43d7-af97-c257a3038758

import Mathlib
import Definitions.hex_87.hex_de.Def_GaussProcSparsify_Optimal_Gaussian
import Definitions.hex_c7.hex_ce.Def_GaussProcSparsify_Optimal_Softmax
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler
import Theorems.hex_73.hex_d6.Thm_GaussProcSparsify_Optimal_lemma_11
import Theorems.hex_68.hex_af.Thm_HighDimProb_RandomProcesses_sudakov_minoration_finite_separated
import Theorems.hex_32.hex_93.Thm_GaussProcSparsify_Optimal_Euler_lse_sandwich
import Theorems.hex_39.hex_4d.Thm_GaussProcSparsify_Optimal_width_nonnegative_zero_iff

open MeasureTheory ProbabilityTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

namespace F6

instance instProbGaussianF6 (n : ℕ) : IsProbabilityMeasure (gaussian n) := by
  unfold gaussian; infer_instance

instance instIsGaussianF6 (n : ℕ) : IsGaussian (gaussian n) := by
  unfold gaussian; infer_instance

lemma integrable_inner {n : ℕ} (s : Vec n) :
    Integrable (fun g : Vec n => inner ℝ g s) (gaussian n) := by
  have h := (innerSL ℝ s).integrable_comp (IsGaussian.integrable_id (μ := gaussian n))
  simpa [real_inner_comm] using h

lemma integral_inner {n : ℕ} (s : Vec n) : ∫ g, inner ℝ g s ∂(gaussian n) = 0 := by
  have := integral_strongDual_stdGaussian (E := Vec n) (innerSL ℝ s)
  simpa [gaussian, real_inner_comm] using this

lemma integral_inner_sq {n : ℕ} (d : Vec n) :
    ∫ g, (inner ℝ g d) ^ 2 ∂(gaussian n) = ‖d‖ ^ 2 := by
  have hv := variance_dual_stdGaussian (E := Vec n) (innerSL ℝ d)
  rw [variance_of_integral_eq_zero] at hv
  · simpa [gaussian, real_inner_comm, innerSL_apply_norm] using hv
  · exact (innerSL ℝ d).continuous.measurable.aemeasurable
  · simpa [gaussian] using integral_strongDual_stdGaussian (E := Vec n) (innerSL ℝ d)

lemma measurable_inner_left {n : ℕ} (s : Vec n) : Measurable (fun g : Vec n => inner ℝ g s) :=
  (continuous_id.inner continuous_const).measurable

lemma memLp_norm (n : ℕ) : MemLp (fun g : Vec n => ‖g‖) 2 (gaussian n) :=
  (IsGaussian.memLp_id (gaussian n) 2 (by simp)).norm

lemma integrable_sup' {n : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Vec n → ℝ) (hf : ∀ i ∈ s, Integrable (f i) (gaussian n)) :
    Integrable (fun g => s.sup' hs (fun i => f i g)) (gaussian n) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (by simp)
  | cons a s ha hs ih =>
    have h1 : Integrable (f a) (gaussian n) := hf a (by simp)
    have h2 := ih (fun i hi => hf i (by simp [hi]))
    have := h1.sup h2
    refine this.congr (Filter.Eventually.of_forall fun g => ?_)
    simp only [Pi.sup_apply]
    rw [Finset.sup'_cons hs]

lemma sup'_univ_eq {α : Type*} (N : Finset α) (hN : N.Nonempty) (f : α → ℝ) :
    haveI : Nonempty N := hN.coe_sort
    (Finset.univ : Finset N).sup' Finset.univ_nonempty (fun t => f t) = N.sup' hN f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun t _ => Finset.le_sup' f t.2)
  · exact Finset.sup'_le _ _ (fun t ht =>
      Finset.le_sup' (fun t : N => f t) (Finset.mem_univ ⟨t, ht⟩))

lemma width_ne_top {n : ℕ} (T : Set (Vec n)) (hb : Bornology.IsBounded T) :
    gaussianWidth T ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  set R' := max R 0
  have hle : gaussianWidth T ≤ ((R' * ∫ g, ‖g‖ ∂gaussian n : ℝ) : EReal) := by
    unfold gaussianWidth HighDimProb.RandomProcesses.processESup
    refine iSup_le fun T0 => ?_
    rw [EReal.coe_le_coe_iff, ← integral_const_mul]
    refine integral_mono (integrable_sup' T0.1 T0.2 _ (fun t _ => integrable_inner (t : Vec n)))
      ((memLp_norm n).integrable (by norm_num) |>.const_mul R') (fun g => ?_)
    refine Finset.sup'_le _ _ (fun t _ => ?_)
    calc inner ℝ g (t : Vec n) ≤ ‖g‖ * ‖(t : Vec n)‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * R' := by
          gcongr; exact le_trans (hR _ t.2) (le_max_left _ _)
      _ = R' * ‖g‖ := mul_comm _ _
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

lemma emax_le_width {n : ℕ} (T : Set (Vec n)) (hTb : gaussianWidth T ≠ ⊤)
    (S : Finset (Vec n)) (hS : S.Nonempty) (hST : (↑S : Set (Vec n)) ⊆ T) :
    ∫ g, S.sup' hS (fun s => inner ℝ g s) ∂gaussian n ≤ (gaussianWidth T).toReal := by
  classical
  let T0 : Finset T := S.subtype (· ∈ T)
  have hT0 : T0.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    exact ⟨⟨s, hST hs⟩, by simp [T0, Finset.mem_subtype, hs]⟩
  have heq : ∀ g : Vec n, T0.sup' hT0 (fun t => inner ℝ g (t : Vec n)) =
      S.sup' hS (fun s => inner ℝ g s) := by
    intro g
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun t ht => Finset.le_sup' (fun s => inner ℝ g s)
        ((Finset.mem_subtype).1 ht))
    · exact Finset.sup'_le _ _ (fun s hs => Finset.le_sup' (fun t : T => inner ℝ g (t : Vec n))
        (show (⟨s, hST hs⟩ : T) ∈ T0 from (Finset.mem_subtype).2 hs))
  have h1 : ((∫ g, S.sup' hS (fun s => inner ℝ g s) ∂gaussian n : ℝ) : EReal) ≤
      gaussianWidth T := by
    unfold gaussianWidth HighDimProb.RandomProcesses.processESup
    refine le_trans (le_of_eq ?_) (le_iSup _ ⟨T0, hT0⟩)
    simp only [heq]
  have := EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) hTb
  simpa using this


lemma exists_net {n : ℕ} (T : Set (Vec n)) (hT : T.Nonempty) (hb : Bornology.IsBounded T)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : Finset (Vec n), N.Nonempty ∧ (↑N : Set (Vec n)) ⊆ T ∧
      ∀ t ∈ T, ∃ s ∈ N, ‖t - s‖ < δ := by
  have htb : TotallyBounded T := hb.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨F, hFT, hFfin, hcov⟩ := Metric.finite_approx_of_totallyBounded htb δ hδ
  refine ⟨hFfin.toFinset, ?_, by simpa using hFT, ?_⟩
  · obtain ⟨t, ht⟩ := hT
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hcov ht)
    exact ⟨y, by simpa using hy⟩
  · intro t ht
    obtain ⟨y, hy, hty⟩ := Set.mem_iUnion₂.1 (hcov ht)
    exact ⟨y, by simpa using hy, by simpa [dist_eq_norm] using hty⟩

lemma processSup_bounds {n : ℕ} (T : Set (Vec n)) (hb : Bornology.IsBounded T)
    (N : Finset (Vec n)) (hN : N.Nonempty) (hNT : (↑N : Set (Vec n)) ⊆ T) (δ : ℝ)
    (hcov : ∀ t ∈ T, ∃ s ∈ N, ‖t - s‖ < δ) (g : Vec n) :
    N.sup' hN (fun t => inner ℝ g t) ≤ processSup T g ∧
      processSup T g ≤ N.sup' hN (fun t => inner ℝ g t) + δ * ‖g‖ := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hbdd : BddAbove ((fun t => inner ℝ g t) '' T) := by
    refine ⟨‖g‖ * R, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    calc inner ℝ g t ≤ ‖g‖ * ‖t‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * R := by gcongr; exact hR t ht
  constructor
  · exact Finset.sup'_le _ _ (fun t ht => le_csSup hbdd ⟨t, hNT ht, rfl⟩)
  · obtain ⟨t0, ht0⟩ := hN
    refine csSup_le ⟨_, ⟨t0, hNT ht0, rfl⟩⟩ ?_
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hts⟩ := hcov t ht
    have h1 : inner ℝ g t = inner ℝ g s + inner ℝ g (t - s) := by
      rw [inner_sub_right]; ring
    have h2 : inner ℝ g (t - s) ≤ δ * ‖g‖ := by
      calc inner ℝ g (t - s) ≤ ‖g‖ * ‖t - s‖ := real_inner_le_norm _ _
        _ ≤ ‖g‖ * δ := by gcongr
        _ = δ * ‖g‖ := mul_comm _ _
    have h3 : inner ℝ g s ≤ N.sup' ⟨t0, ht0⟩ (fun t => inner ℝ g t) :=
      Finset.le_sup' (fun t => inner ℝ g t) hs
    linarith

lemma exists_sep {n : ℕ} (N : Finset (Vec n)) (hN : N.Nonempty) (r : ℝ) (hr : 0 < r) :
    ∃ S ⊆ N, S.Nonempty ∧ (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → r ≤ ‖s - s'‖) ∧
      ∀ t ∈ N, ∃ s ∈ S, ‖t - s‖ ≤ r := by
  classical
  let F := N.powerset.filter (fun S => ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → r ≤ ‖s - s'‖)
  obtain ⟨t0, ht0⟩ := hN
  have h0 : ({t0} : Finset (Vec n)) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
    refine ⟨ht0, ?_⟩
    intro s hs s' hs' hne
    simp only [Finset.mem_singleton] at hs hs'
    exact absurd (hs.trans hs'.symm) hne
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨_, h0⟩
  have hSF' := hSF
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hSF'
  refine ⟨S, hSF'.1, ?_, hSF'.2, ?_⟩
  · rcases S.eq_empty_or_nonempty with h | h
    · have := hmax _ h0
      simp [h] at this
    · exact h
  · intro t ht
    by_contra hcon
    push Not at hcon
    have htS : t ∉ S := by
      intro h
      have := hcon t h
      simp at this
      linarith
    have hins : insert t S ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset ht hSF'.1, ?_⟩
      intro s hs s' hs' hne
      rw [Finset.mem_insert] at hs hs'
      rcases hs with rfl | hs <;> rcases hs' with rfl | hs'
      · exact absurd rfl hne
      · exact (hcon s' hs').le
      · rw [norm_sub_rev]; exact (hcon s hs).le
      · exact hSF'.2 s hs s' hs' hne
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem htS] at this
    omega

lemma sudakov_count : ∃ c0 : ℝ, 0 < c0 ∧ ∀ (n : ℕ) (S : Finset (Vec n)) (hS : S.Nonempty) (r : ℝ),
    0 ≤ r → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → r ≤ ‖s - s'‖) →
    c0 * r * Real.sqrt (Real.log S.card) ≤ ∫ g, S.sup' hS (fun s => inner ℝ g s) ∂gaussian n := by
  obtain ⟨c, hc, H⟩ := HighDimProb.RandomProcesses.sudakov_minoration_finite_separated
  refine ⟨c, hc, ?_⟩
  intro n S hS r hr hsep
  have : Nonempty S := hS.coe_sort
  have hGP : IsGaussianProcess (fun (i : S) (g : Vec n) => inner ℝ g (i : Vec n)) (gaussian n) := by
    refine ⟨fun I => ?_⟩
    have h := (IsGaussian.hasGaussianLaw_id (μ := gaussian n)).map
      (ContinuousLinearMap.pi (fun j : I => innerSL ℝ ((j : S) : Vec n)))
    have hf : (fun g : Vec n => I.restrict (fun i : S => inner ℝ g (i : Vec n))) =
        (ContinuousLinearMap.pi (fun j : I => innerSL ℝ ((j : S) : Vec n))) ∘ id := by
      funext g; funext j
      simp [real_inner_comm]
    rw [hf]; exact h
  have hmean : ∀ i : S, ∫ g, inner ℝ g (i : Vec n) ∂gaussian n = 0 := fun i => integral_inner _
  have hsq : ∀ i j : S, i ≠ j →
      r ^ 2 ≤ ∫ g, (inner ℝ g (i : Vec n) - inner ℝ g (j : Vec n)) ^ 2 ∂gaussian n := by
    intro i j hij
    have hne : (i : Vec n) ≠ (j : Vec n) := fun h => hij (Subtype.ext h)
    have h1 := hsep i i.2 j j.2 hne
    have h2 : ∫ g, (inner ℝ g (i : Vec n) - inner ℝ g (j : Vec n)) ^ 2 ∂gaussian n =
        ‖(i : Vec n) - j‖ ^ 2 := by
      rw [← integral_inner_sq]
      congr 1; funext g; rw [inner_sub_right]
    rw [h2]
    exact pow_le_pow_left₀ hr h1 2
  have := H (gaussian n) (fun (i : S) (g : Vec n) => inner ℝ g (i : Vec n)) hGP hmean r hr hsq
  rw [Fintype.card_coe] at this
  refine this.trans (le_of_eq ?_)
  congr 1; funext g
  exact sup'_univ_eq S hS (fun s => inner ℝ g s)


lemma measurable_softmax {n : ℕ} {ι : Type} [Fintype ι] (β : ℝ) (v : ι → ℝ → Vec n)
    (a : ι → ℝ → ℝ) (θ : ℝ) : Measurable (fun g => softmax β v a θ g) := by
  unfold softmax
  fun_prop

lemma sandwich_aux (A B H0 H1 k : ℝ) (h1 : A ≤ H0) (h2 : H0 ≤ A + k) (h3 : B ≤ H1)
    (h4 : H1 ≤ B + k) : |A - B| ≤ |H1 - H0| + 2 * k := by
  have := neg_abs_le (H1 - H0)
  have := le_abs_self (H1 - H0)
  rw [abs_le]
  constructor <;> linarith

lemma finite_core {n : ℕ} (N : Finset (Vec n)) (hN : N.Nonempty) (S : Finset (Vec n))
    (hS : S.Nonempty) (hSN : S ⊆ N) (r : ℝ) (hr : 0 < r)
    (hcov : ∀ t ∈ N, ∃ s ∈ S, ‖t - s‖ ≤ r) :
    ∃ c : Vec n → ℝ, (∀ s ∈ S, 0 ≤ c s) ∧
      eLpNorm (fun g => N.sup' hN (fun t => inner ℝ g t) - shiftedMax S hS c g) 2 (gaussian n)
        ≤ ENNReal.ofReal (2 * r) := by
  classical
  have hne : Nonempty N := hN.coe_sort
  have hc' : ∀ t : N, ∃ s, s ∈ S ∧ ‖(t : Vec n) - s‖ ≤ r ∧ ((t : Vec n) ∈ S → s = t) := by
    intro t
    by_cases ht : (t : Vec n) ∈ S
    · exact ⟨t, ht, by simp [hr.le], fun _ => rfl⟩
    · obtain ⟨s, hs, hd⟩ := hcov t t.2
      exact ⟨s, hs, hd, fun h => absurd h ht⟩
  choose P hPS hPd hPfix using hc'
  let proj : N → (↑S : Set (Vec n)) := fun t => ⟨P t, by simpa using hPS t⟩
  set κ := Real.log (Fintype.card N) with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  set β := 2 * κ / r + 1 with hβdef
  have hβ : 0 < β := by positivity
  have hκβ : 2 * κ / β ≤ r := by
    rw [div_le_iff₀ hβ, hβdef, mul_add, mul_div_assoc', mul_comm r (2 * κ), mul_div_assoc,
      div_self hr.ne', mul_one, mul_one]
    linarith
  obtain ⟨a, -, ha0, hfix, hL⟩ :=
    lemma_11 N hN r hr (↑S) proj (fun t => hPd t) β hβ
  let b : N → ℝ := fun t => a t 1
  let fib : Vec n → Finset N := fun x => Finset.univ.filter (fun t : N => P t = x)
  let c : Vec n → ℝ := fun x => if h : (fib x).Nonempty then (fib x).sup' h b else 0
  have hb_le : ∀ t : N, b t ≤ c (P t) := by
    intro t
    have ht : t ∈ fib (P t) := by simp [fib]
    have hne' : (fib (P t)).Nonempty := ⟨t, ht⟩
    simp only [c, dif_pos hne']
    exact Finset.le_sup' b ht
  have hc_eq : ∀ s ∈ S, ∃ t : N, P t = s ∧ c s = b t := by
    intro s hs
    have ht : (⟨s, hSN hs⟩ : N) ∈ fib s := by simp [fib, hPfix ⟨s, hSN hs⟩ hs]
    have hne' : (fib s).Nonempty := ⟨_, ht⟩
    obtain ⟨t, htm, heq⟩ := Finset.exists_mem_eq_sup' hne' b
    refine ⟨t, by simpa [fib] using htm, ?_⟩
    simp only [c, dif_pos hne']
    exact heq
  have hc_nonneg : ∀ s ∈ S, 0 ≤ c s := by
    intro s hs
    have hP : P ⟨s, hSN hs⟩ = s := hPfix ⟨s, hSN hs⟩ hs
    have h1 := hb_le ⟨s, hSN hs⟩
    rw [hP] at h1
    have h2 : b ⟨s, hSN hs⟩ = 0 := hfix ⟨s, hSN hs⟩ hP 1 (by simp)
    linarith
  -- identification of the shifted maximum
  have hB : ∀ g, shiftedMax S hS c g =
      (Finset.univ : Finset N).sup' Finset.univ_nonempty (fun t => inner ℝ g (P t) + b t) := by
    intro g
    unfold shiftedMax
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun s hs => ?_)
      obtain ⟨t, hPt, hct⟩ := hc_eq s hs
      rw [hct, ← hPt]
      exact Finset.le_sup' (fun t : N => inner ℝ g (P t) + b t) (Finset.mem_univ t)
    · refine Finset.sup'_le _ _ (fun t _ => ?_)
      calc inner ℝ g (P t) + b t ≤ inner ℝ g (P t) + c (P t) := by linarith [hb_le t]
        _ ≤ S.sup' hS (fun s => inner ℝ g s + c s) :=
          Finset.le_sup' (fun s => inner ℝ g s + c s) (hPS t)
  set V : N → ℝ → Vec n := fun (t : N) θ => (t : Vec n) - θ • ((t : Vec n) - (proj t : Vec n))
  have hH0 : ∀ g, softmax β V a 0 g = lse β (fun t : N => inner ℝ g (t : Vec n)) := by
    intro g
    simp only [softmax, lse, V, zero_smul, sub_zero, ha0, add_zero]
  have hH1 : ∀ g, softmax β V a 1 g = lse β (fun t : N => inner ℝ g (P t) + b t) := by
    intro g
    simp only [softmax, lse, V, one_smul, sub_sub_cancel, proj, b]
  have hpt : ∀ g, ‖N.sup' hN (fun t => inner ℝ g t) - shiftedMax S hS c g‖ ≤
      ‖softmax β V a 1 g - softmax β V a 0 g‖ + 2 * κ / β := by
    intro g
    have hA := sup'_univ_eq N hN (fun t => inner ℝ g t)
    have s0 := lse_sandwich β hβ (fun t : N => inner ℝ g (t : Vec n))
    have s1 := lse_sandwich β hβ (fun t : N => inner ℝ g (P t) + b t)
    rw [hB g, ← hA]
    rw [hH0 g, hH1 g]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_div_assoc]
    exact sandwich_aux _ _ _ _ _ s0.1 s0.2 s1.1 s1.2
  refine ⟨c, hc_nonneg, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun g => ‖softmax β V a 1 g - softmax β V a 0 g‖) (gaussian n) :=
    (((measurable_softmax β V a 1).sub (measurable_softmax β V a 0)).norm).aestronglyMeasurable
  calc eLpNorm (fun g => N.sup' hN (fun t => inner ℝ g t) - shiftedMax S hS c g) 2 (gaussian n)
      ≤ eLpNorm ((fun g => ‖softmax β V a 1 g - softmax β V a 0 g‖) + fun _ => 2 * κ / β)
          2 (gaussian n) := eLpNorm_mono_real (fun g => by simpa using hpt g)
    _ ≤ eLpNorm (fun g => ‖softmax β V a 1 g - softmax β V a 0 g‖) 2 (gaussian n) +
          eLpNorm (fun _ : Vec n => 2 * κ / β) 2 (gaussian n) :=
        eLpNorm_add_le hmeas aestronglyMeasurable_const (by norm_num)
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal (2 * κ / β) := by
        gcongr
        · rw [eLpNorm_norm]; exact hL
        · rw [eLpNorm_const _ (by norm_num) (NeZero.ne _)]
          simp only [measure_univ, ENNReal.one_rpow, mul_one]
          rw [Real.enorm_eq_ofReal (by positivity)]
    _ ≤ ENNReal.ofReal (2 * r) := by
        rw [← ENNReal.ofReal_add hr.le (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)


lemma log_card_bound (c0 r W ε L : ℝ) (hc0 : 0 < c0) (hε : 0 < ε) (hW : 0 < W)
    (hr : r = ε * W / 4) (hL : 0 ≤ L) (h : c0 * r * Real.sqrt L ≤ W) :
    L ≤ 16 / c0 ^ 2 / ε ^ 2 := by
  subst hr
  have hsq : Real.sqrt L * (c0 * ε) ≤ 4 := by
    have h' : (Real.sqrt L * (c0 * ε)) * (W / 4) ≤ 4 * (W / 4) := by nlinarith
    exact le_of_mul_le_mul_right h' (by positivity)
  have hs : Real.sqrt L ≤ 4 / (c0 * ε) := by
    rw [le_div_iff₀ (by positivity)]; exact hsq
  have : L = Real.sqrt L ^ 2 := (Real.sq_sqrt hL).symm
  rw [this]
  calc Real.sqrt L ^ 2 ≤ (4 / (c0 * ε)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    _ = 16 / c0 ^ 2 / ε ^ 2 := by field_simp; ring

lemma err_split (a b K2 δ : ℝ) (hK2 : 0 ≤ K2) (hδ : δ = a / (2 * (K2 + 1))) (ha : 0 ≤ a) :
    δ * K2 ≤ a / 2 := by
  subst hδ
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end F6

open F6 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (T : Set (Vec n)), T.Nonempty →
      Bornology.IsBounded T → ∀ ε : ℝ, 0 < ε →
      ∃ (S : Finset (Vec n)) (hS : S.Nonempty) (c : Vec n → ℝ),
        (↑S : Set (Vec n)) ⊆ T ∧ (∀ s ∈ S, 0 ≤ c s) ∧
        (S.card : ℝ) ≤ Real.exp (C / ε ^ 2) ∧
        eLpNorm (fun g => processSup T g - shiftedMax S hS c g) 2 (gaussian n) ≤
          ENNReal.ofReal (ε * (gaussianWidth T).toReal) := by
  obtain ⟨c0, hc0, hSud⟩ := F6.sudakov_count
  refine ⟨16 / c0 ^ 2, by positivity, ?_⟩
  intro n T hT hb ε hε
  by_cases hsing : ∃ t, T = {t}
  · obtain ⟨t, rfl⟩ := hsing
    refine ⟨{t}, Finset.singleton_nonempty t, 0, by simp, by simp, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    · have h0 : (fun g => processSup {t} g - shiftedMax {t} (Finset.singleton_nonempty t) 0 g) =
          fun _ => (0 : ℝ) := by
        funext g; simp [processSup, shiftedMax]
      rw [h0]
      simp
  · set W := (gaussianWidth T).toReal with hWdef
    have hWtop := F6.width_ne_top T hb
    have hW : 0 < W := by
      obtain ⟨h0, hiff⟩ := width_nonnegative_zero_iff T hT
      exact EReal.toReal_pos (lt_of_le_of_ne h0 (fun h => hsing (hiff.1 h.symm))) hWtop
    set K2 := (eLpNorm (fun g : Vec n => ‖g‖) 2 (gaussian n)).toReal with hK2def
    have hK2 : 0 ≤ K2 := ENNReal.toReal_nonneg
    set δ := ε * W / (2 * (K2 + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    set r := ε * W / 4 with hrdef
    have hr : 0 < r := by positivity
    obtain ⟨N, hN, hNT, hcovN⟩ := F6.exists_net T hT hb δ hδ
    obtain ⟨S, hSN, hS, hsep, hcovS⟩ := F6.exists_sep N hN r hr
    obtain ⟨c, hc, hL⟩ := F6.finite_core N hN S hS hSN r hr hcovS
    have hST : (↑S : Set (Vec n)) ⊆ T := fun x hx => hNT (hSN hx)
    refine ⟨S, hS, c, hST, hc, ?_, ?_⟩
    · have h1 := hSud n S hS r hr.le hsep
      have h2 := F6.emax_le_width T hWtop S hS hST
      have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
      have hlog := F6.log_card_bound c0 r W ε (Real.log S.card) hc0 hε hW hrdef
        (Real.log_nonneg (by exact_mod_cast hS.card_pos)) (h1.trans h2)
      calc (S.card : ℝ) = Real.exp (Real.log S.card) := (Real.exp_log hcard).symm
        _ ≤ Real.exp (16 / c0 ^ 2 / ε ^ 2) := Real.exp_le_exp.2 hlog
    · have hpt : ∀ g, ‖processSup T g - shiftedMax S hS c g‖ ≤
          δ * ‖g‖ + ‖N.sup' hN (fun t => inner ℝ g t) - shiftedMax S hS c g‖ := by
        intro g
        obtain ⟨h1, h2⟩ := F6.processSup_bounds T hb N hN hNT δ hcovN g
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have h3 := abs_sub_le (processSup T g) (N.sup' hN (fun t => inner ℝ g t))
          (shiftedMax S hS c g)
        have h4 : |processSup T g - N.sup' hN (fun t => inner ℝ g t)| =
            processSup T g - N.sup' hN (fun t => inner ℝ g t) := abs_of_nonneg (sub_nonneg.2 h1)
        linarith
      have hmA : Measurable (fun g : Vec n => N.sup' hN (fun t => inner ℝ g t)) := by
        have := Finset.measurable_sup' hN (f := fun t (g : Vec n) => inner ℝ g t)
          (fun t _ => F6.measurable_inner_left t)
        convert this using 1
        funext g; simp [Finset.sup'_apply]
      have hmB : Measurable (fun g : Vec n => shiftedMax S hS c g) := by
        unfold shiftedMax
        have := Finset.measurable_sup' hS (f := fun s (g : Vec n) => inner ℝ g s + c s)
          (fun s _ => (F6.measurable_inner_left s).add_const _)
        convert this using 1
        funext g; simp [Finset.sup'_apply]
      have hnorm_ne : eLpNorm (fun g : Vec n => ‖g‖) 2 (gaussian n) ≠ ⊤ :=
        (F6.memLp_norm n).eLpNorm_ne_top
      calc eLpNorm (fun g => processSup T g - shiftedMax S hS c g) 2 (gaussian n)
          ≤ eLpNorm ((δ • fun g : Vec n => ‖g‖) +
              fun g => ‖N.sup' hN (fun t => inner ℝ g t) - shiftedMax S hS c g‖)
              2 (gaussian n) := eLpNorm_mono_real (fun g => by simpa using hpt g)
        _ ≤ eLpNorm (δ • fun g : Vec n => ‖g‖) 2 (gaussian n) +
              eLpNorm (fun g => ‖N.sup' hN (fun t => inner ℝ g t) - shiftedMax S hS c g‖)
                2 (gaussian n) :=
            eLpNorm_add_le (by fun_prop) ((hmA.sub hmB).norm.aestronglyMeasurable) (by norm_num)
        _ ≤ ENNReal.ofReal (δ * K2) + ENNReal.ofReal (2 * r) := by
            gcongr
            · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hδ.le, ← ENNReal.ofReal_toReal hnorm_ne,
                ← ENNReal.ofReal_mul hδ.le]
            · rw [eLpNorm_norm]; exact hL
        _ ≤ ENNReal.ofReal (ε * W) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := F6.err_split (ε * W) 0 K2 δ hK2 hδdef (by positivity)
            linarith
