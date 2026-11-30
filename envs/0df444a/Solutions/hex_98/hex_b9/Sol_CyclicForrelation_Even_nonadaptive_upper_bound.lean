-- Prove2me | solution 1 for CyclicForrelation.Even.nonadaptive_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:23:58.782656+00:00
-- url     : https://prove2.me/submissions/00682787-ce25-4c25-b963-c071f3aabfd0

import Theorems.hex_b3.hex_6e.Thm_CyclicForrelation_Even_single_run_sampling_estimate
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity
import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling


namespace CyclicForrelation.Even.Aux_T10

/-- Lower median of finitely many values `e : Fin r → ℝ`. -/
noncomputable def lowMedian {r : ℕ} (e : Fin r → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.filter (fun i : Fin r =>
      r < 2 * (Finset.univ.filter (fun j => e j ≤ e i)).card)).Nonempty then
    ((Finset.univ.filter (fun i : Fin r =>
      r < 2 * (Finset.univ.filter (fun j => e j ≤ e i)).card)).image e).min'
      (h.image e)
  else 0

theorem lowMedian_close {r : ℕ} (e : Fin r → ℝ) (T ε : ℝ)
    (h : r < 2 * (Finset.univ.filter (fun j => |e j - T| ≤ ε)).card) :
    |lowMedian e - T| ≤ ε := by
  classical
  set G := Finset.univ.filter (fun j : Fin r => |e j - T| ≤ ε) with hG
  have hGne : G.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0; rw [h0] at h; simp at h
  set C := Finset.univ.filter (fun i : Fin r =>
      r < 2 * (Finset.univ.filter (fun j => e j ≤ e i)).card) with hC
  -- u = max of good values is a candidate
  obtain ⟨j0, hj0G, hj0max⟩ := G.exists_max_image e hGne
  have hj0C : j0 ∈ C := by
    rw [hC, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, lt_of_lt_of_le h ?_⟩
    have : G ⊆ Finset.univ.filter (fun j => e j ≤ e j0) := by
      intro j hj
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj0max j hj⟩
    have := Finset.card_le_card this
    omega
  have hCne : C.Nonempty := ⟨j0, hj0C⟩
  have hmed : lowMedian e = (C.image e).min' (hCne.image e) := by
    unfold lowMedian; rw [dif_pos hCne]
  have hj0 := (Finset.mem_filter.mp hj0G).2
  rw [abs_le] at hj0 ⊢
  constructor
  · -- lower side
    by_contra hlt
    push Not at hlt
    obtain ⟨i, hiC, hi⟩ := Finset.mem_image.mp ((C.image e).min'_mem (hCne.image e))
    rw [← hmed] at hi
    have hiC' := (Finset.mem_filter.mp hiC).2
    have hdisj : Disjoint G (Finset.univ.filter (fun j => e j ≤ e i)) := by
      rw [Finset.disjoint_left]
      intro j hjG hjL
      have h1 := (Finset.mem_filter.mp hjG).2
      have h2 := (Finset.mem_filter.mp hjL).2
      rw [abs_le] at h1
      linarith
    have hu := Finset.card_union_of_disjoint hdisj
    have hle : (G ∪ Finset.univ.filter (fun j => e j ≤ e i)).card ≤ r := by
      calc _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
        _ = r := by simp
    omega
  · have hle : lowMedian e ≤ e j0 := by
      rw [hmed]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem e hj0C)
    linarith [hj0.2]

/-- Chernoff-type count: if at most a quarter of `α` is bad, then the number of `r`-tuples
with at least half of the coordinates bad is at most `(√3/2)^r |α|^r`. -/
theorem many_bad_count {α : Type} [Fintype α] [DecidableEq α] (F : Finset α)
    (hF : 4 * F.card ≤ Fintype.card α) (r : ℕ) :
    ((Finset.univ.filter (fun x : Fin r → α =>
        r ≤ 2 * (Finset.univ.filter (fun i => x i ∈ F)).card)).card : ℝ) ≤
      (Real.sqrt 3 / 2) ^ r * (Fintype.card α : ℝ) ^ r := by
  classical
  set E := Finset.univ.filter (fun x : Fin r → α =>
        r ≤ 2 * (Finset.univ.filter (fun i => x i ∈ F)).card)
  have hg : ∑ a : α, (if a ∈ F then (3 : ℝ) else 1) = (Fintype.card α : ℝ) + 2 * F.card := by
    have h1 : ∀ a : α, (if a ∈ F then (3 : ℝ) else 1) = 1 + 2 * (if a ∈ F then (1 : ℝ) else 0) := by
      intro a; split_ifs <;> norm_num
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  have hsum : ∑ x : Fin r → α, ∏ i, (if x i ∈ F then (3 : ℝ) else 1) =
      ((Fintype.card α : ℝ) + 2 * F.card) ^ r := by
    rw [← hg, Fintype.sum_pow]
  have hcount : ∀ x : Fin r → α, ∏ i, (if x i ∈ F then (3 : ℝ) else 1) =
      (3 : ℝ) ^ (Finset.univ.filter (fun i => x i ∈ F)).card := by
    intro x
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hA : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have hF' : (2 * F.card : ℝ) ≤ (Fintype.card α : ℝ) / 2 := by
    have : (4 * F.card : ℝ) ≤ Fintype.card α := by exact_mod_cast hF
    linarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  -- on E, 3^{count} ≥ (√3)^r
  have hlow : ∀ x ∈ E, Real.sqrt 3 ^ r ≤ ∏ i, (if x i ∈ F then (3 : ℝ) else 1) := by
    intro x hx
    rw [hcount]
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc Real.sqrt 3 ^ r ≤ Real.sqrt 3 ^ (2 * (Finset.univ.filter (fun i => x i ∈ F)).card) :=
          pow_le_pow_right₀ h1 (Finset.mem_filter.mp hx).2
      _ = _ := by rw [pow_mul, hs3]
  have hmain : (E.card : ℝ) * Real.sqrt 3 ^ r ≤ ((Fintype.card α : ℝ) * (3 / 2)) ^ r := by
    calc (E.card : ℝ) * Real.sqrt 3 ^ r = ∑ x ∈ E, Real.sqrt 3 ^ r := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ E, ∏ i, (if x i ∈ F then (3 : ℝ) else 1) := Finset.sum_le_sum hlow
      _ ≤ ∑ x : Fin r → α, ∏ i, (if x i ∈ F then (3 : ℝ) else 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro x _ _; apply Finset.prod_nonneg; intro i _; split_ifs <;> norm_num
      _ = ((Fintype.card α : ℝ) + 2 * F.card) ^ r := hsum
      _ ≤ ((Fintype.card α : ℝ) * (3 / 2)) ^ r := by
          apply pow_le_pow_left₀ (by positivity); linarith
  have hpos : 0 < Real.sqrt 3 ^ r := pow_pos (by positivity) r
  rw [div_pow, mul_comm (Real.sqrt 3 ^ r / 2 ^ r)]
  rw [← le_div_iff₀ hpos] at hmain
  calc (E.card : ℝ) ≤ ((Fintype.card α : ℝ) * (3 / 2)) ^ r / Real.sqrt 3 ^ r := hmain
    _ = (Fintype.card α : ℝ) ^ r * (Real.sqrt 3 ^ r / 2 ^ r) := by
        rw [mul_pow, div_pow]
        have h3 : (3 : ℝ) ^ r = Real.sqrt 3 ^ r * Real.sqrt 3 ^ r := by
          rw [← mul_pow, ← sq, hs3]
        rw [h3]; field_simp

end CyclicForrelation.Even.Aux_T10

namespace CyclicForrelation.Even.Aux_T10
open CyclicForrelation.Even MeasureTheory

theorem flatMap_block {γ : Type} (L : ℕ) : ∀ (r : ℕ) (G : Fin r → List γ),
    (∀ i, (G i).length = L) → ∀ i : Fin r,
      (((List.finRange r).flatMap G).drop (i.val * L)).take L = G i := by
  intro r
  induction r with
  | zero => intro G _ i; exact i.elim0
  | succ r ih =>
    intro G hG i
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, List.drop_zero]
      rw [List.take_append_of_le_length (by rw [hG 0])]
      rw [List.take_of_length_le (by rw [hG 0])]
    | succ i =>
      rw [show ((i.succ : Fin (r + 1)) : ℕ) * L = (G 0).length + i.val * L by
        rw [hG 0, Fin.val_succ]; ring, List.drop_length_add_append]
      exact ih (fun j => G j.succ) (fun j => hG j.succ) i

/-- `r` independent runs of the Cartesian estimator with `q` samples per oracle,
aggregated by the lower median. -/
noncomputable def ampAlg (n k q r : ℕ) : NonadaptiveAlgorithm (Fin k × Cube n) where
  Seed := Fin r → SampleArray n k q
  seedMeasurable := inferInstance
  law := (PMF.uniformOfFintype (Fin r → SampleArray n k q)).toMeasure
  probability := inferInstance
  queries := fun s => (List.finRange r).flatMap (fun i => sampleQueries (s i))
  queries_measurable := by
    let : MeasurableSpace (List (Fin k × Cube n)) := ⊤
    exact measurable_of_countable _
  output := fun s a => lowMedian (fun i : Fin r =>
    samplePostprocess (s i) ((a.drop (i.val * (k * q))).take (k * q)))
  output_measurable := fun _ => measurable_of_countable _

theorem ampAlg_run (n k q r : ℕ) (f : Fin k × Cube n → Bool) (s : Fin r → SampleArray n k q) :
    runAlgorithm (ampAlg n k q r) f s =
      lowMedian (fun i => runAlgorithm (samplingAlgorithm n k q) f (s i)) := by
  unfold runAlgorithm
  show lowMedian _ = lowMedian _
  congr 1
  funext i
  show samplePostprocess (s i) _ = samplePostprocess (s i) _
  congr 1
  show List.take (k * q) (List.drop (i.val * (k * q)) (List.map f
    ((List.finRange r).flatMap (fun i => sampleQueries (s i))))) = List.map f (sampleQueries (s i))
  rw [List.map_flatMap]
  exact flatMap_block (k * q) r (fun i => (sampleQueries (s i)).map f)
    (fun i => by rw [List.length_map, sampleQueries_length]) i

theorem ampAlg_cost (n k q r : ℕ) : CostAtMost (ampAlg n k q r) (r * (k * q)) := by
  intro s
  show ((List.finRange r).flatMap (fun i => sampleQueries (s i))).length ≤ _
  rw [List.length_flatMap]
  simp [sampleQueries_length]

end CyclicForrelation.Even.Aux_T10

namespace CyclicForrelation.Even.Aux_T10
open CyclicForrelation.Even MeasureTheory

theorem uniform_measure_filter {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (P : α → Prop) [DecidablePred P] (hS : MeasurableSet {x | P x}) :
    (PMF.uniformOfFintype α).toMeasure {x | P x} =
      ((Finset.univ.filter P).card : ENNReal) / (Fintype.card α : ENNReal) := by
  classical
  have he : {x | P x} = ((Finset.univ.filter P : Finset α) : Set α) := by
    ext x; simp
  rw [he] at hS ⊢
  rw [PMF.toMeasure_uniformOfFintype_apply _ hS]
  congr 2
  simp

theorem ennreal_le_div_card {a c : ℕ} {p : ℝ} (hc : 0 < c) (h : p * c ≤ a) :
    ENNReal.ofReal p ≤ (a : ENNReal) / (c : ENNReal) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast c,
    ← ENNReal.ofReal_div_of_pos hc']
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hc']; exact h

theorem le_of_ennreal_le_div_card {a c : ℕ} {p : ℝ} (hc : 0 < c)
    (h : ENNReal.ofReal p ≤ (a : ENNReal) / (c : ENNReal)) : p * c ≤ a := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast c,
    ← ENNReal.ofReal_div_of_pos hc'] at h
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  rw [le_div_iff₀ hc'] at h2; exact h2

/-- Amplification: if one run succeeds with probability ≥ 3/4 on every input, the median of
`r` runs fails with probability at most (√3/2)^r. -/
theorem ampAlg_estimates (n k q r : ℕ) (ε : ℝ) (p : ℝ)
    (hp : (Real.sqrt 3 / 2) ^ r ≤ 1 - p)
    (h1 : Estimates (samplingAlgorithm n k q) (traceTarget n k) ε (3 / 4)) :
    Estimates (ampAlg n k q r) (traceTarget n k) ε p := by
  classical
  intro f
  set T := traceTarget n k f
  set e : SampleArray n k q → ℝ := fun X => runAlgorithm (samplingAlgorithm n k q) f X with he
  have hmeasAll : ∀ S : Set (Fin r → SampleArray n k q), MeasurableSet S :=
    fun S => S.toFinite.measurableSet
  have hmeas1 : ∀ S : Set (SampleArray n k q), MeasurableSet S :=
    fun S => S.toFinite.measurableSet
  refine ⟨hmeasAll _, ?_⟩
  set Bd : Finset (SampleArray n k q) := Finset.univ.filter (fun X => ¬ |e X - T| ≤ ε) with hBd
  have hcpos : 0 < Fintype.card (SampleArray n k q) := Fintype.card_pos
  have hBd4 : 4 * Bd.card ≤ Fintype.card (SampleArray n k q) := by
    have h := (h1 f).2
    have hm : (samplingAlgorithm n k q).law {s | |runAlgorithm (samplingAlgorithm n k q) f s -
        traceTarget n k f| ≤ ε} = ((Finset.univ.filter (fun X => |e X - T| ≤ ε)).card : ENNReal) /
          (Fintype.card (SampleArray n k q)) := by
      show (sampleLaw n k q).toMeasure _ = _
      unfold sampleLaw
      exact uniform_measure_filter (fun X => |e X - T| ≤ ε) (hmeas1 _)
    rw [hm] at h
    have h2 := le_of_ennreal_le_div_card hcpos h
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (SampleArray n k q)))
      (fun X => |e X - T| ≤ ε)
    rw [Finset.card_univ] at hsplit
    have h3 : (Bd.card : ℝ) + (Finset.univ.filter (fun X => |e X - T| ≤ ε)).card =
        Fintype.card (SampleArray n k q) := by
      rw [hBd]; exact_mod_cast (by omega : _)
    have : (4 * Bd.card : ℝ) ≤ Fintype.card (SampleArray n k q) := by linarith
    exact_mod_cast this
  -- many-bad count
  have hcnt := many_bad_count Bd hBd4 r
  -- success set contains the majority-good set
  set Bad : Finset (Fin r → SampleArray n k q) := Finset.univ.filter (fun x =>
      r ≤ 2 * (Finset.univ.filter (fun i => x i ∈ Bd)).card) with hBad
  have hsucc : ∀ x : Fin r → SampleArray n k q, x ∉ Bad →
      |runAlgorithm (ampAlg n k q r) f x - T| ≤ ε := by
    intro x hx
    rw [ampAlg_run]
    apply lowMedian_close
    have hx' : ¬ r ≤ 2 * (Finset.univ.filter (fun i => x i ∈ Bd)).card := by
      intro h; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (fun i => x i ∈ Bd)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have heq : Finset.univ.filter (fun i => ¬ x i ∈ Bd) =
        Finset.univ.filter (fun j => |runAlgorithm (samplingAlgorithm n k q) f (x j) - T| ≤ ε) := by
      ext j; simp [hBd, he]
    rw [heq] at hsplit
    omega
  have hWpos : 0 < Fintype.card (Fin r → SampleArray n k q) := Fintype.card_pos
  have hcardW : (Fintype.card (Fin r → SampleArray n k q) : ℝ) = (Fintype.card (SampleArray n k q) : ℝ) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have hm2 : (ampAlg n k q r).law {s | |runAlgorithm (ampAlg n k q r) f s - traceTarget n k f| ≤ ε} =
      ((Finset.univ.filter (fun s : (Fin r → SampleArray n k q) => |runAlgorithm (ampAlg n k q r) f s - T| ≤ ε)).card : ENNReal) /
        (Fintype.card (Fin r → SampleArray n k q)) := by
    show (PMF.uniformOfFintype (Fin r → SampleArray n k q)).toMeasure _ = _
    exact uniform_measure_filter (fun s : (Fin r → SampleArray n k q) => |runAlgorithm (ampAlg n k q r) f s - T| ≤ ε) (hmeasAll _)
  rw [hm2]
  apply ennreal_le_div_card hWpos
  have hsub : Finset.univ.filter (fun s : (Fin r → SampleArray n k q) => s ∉ Bad) ⊆
      Finset.univ.filter (fun s : (Fin r → SampleArray n k q) => |runAlgorithm (ampAlg n k q r) f s - T| ≤ ε) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_univ _, hsucc s hs.2⟩
  have h1' := Finset.card_le_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → SampleArray n k q))) (fun s => s ∈ Bad)
  rw [Finset.card_univ] at hsplit
  have hBadeq : Finset.univ.filter (fun s : (Fin r → SampleArray n k q) => s ∈ Bad) = Bad := by
    ext s; simp
  rw [hBadeq] at hsplit
  have hR : (Bad.card : ℝ) + (Finset.univ.filter (fun s : (Fin r → SampleArray n k q) => s ∉ Bad)).card = Fintype.card (Fin r → SampleArray n k q) := by
    exact_mod_cast hsplit
  have hR2 : ((Finset.univ.filter (fun s : (Fin r → SampleArray n k q) => s ∉ Bad)).card : ℝ) ≤
      (Finset.univ.filter (fun s : (Fin r → SampleArray n k q) => |runAlgorithm (ampAlg n k q r) f s - T| ≤ ε)).card := by
    exact_mod_cast h1'
  have hcnt' : (Bad.card : ℝ) ≤ (1 - p) * Fintype.card (Fin r → SampleArray n k q) := by
    rw [hcardW]
    refine hcnt.trans ?_
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  nlinarith

end CyclicForrelation.Even.Aux_T10

open CyclicForrelation.Even CyclicForrelation.Even.Aux_T10 MeasureTheory

theorem solution (n k : ℕ) (hk : 4 ≤ k) (heven : Even k)
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ (q : ℕ) (A : NonadaptiveAlgorithm (Fin k × Cube n)),
      CostAtMost A q ∧ Estimates A (traceTarget n k) ε (1 - δ) ∧
      (q : ℝ) ≤ 187 * (k : ℝ) *
        min (cubeSize n : ℝ) (samplingScale n k ε * Real.log (1 / δ)) := by
  classical
  set N : ℝ := (cubeSize n : ℝ) with hN
  set S : ℝ := samplingScale n k ε with hS
  set L : ℝ := Real.log (1 / δ) with hL
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hN1 : (1 : ℝ) ≤ N := by
    have h : 1 ≤ cubeSize n := by unfold cubeSize; exact Nat.one_le_two_pow
    rw [hN]; exact_mod_cast h
  have hS1 : (1 : ℝ) ≤ S := by
    have e1 : (0 : ℝ) ≤ 1 - 2 / (k : ℝ) := by
      have : 2 / (k : ℝ) ≤ 1 := by rw [div_le_iff₀ hk0]; linarith
      linarith
    have e2 : (-4 : ℝ) / (k : ℝ) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith
    have hA : (1 : ℝ) ≤ N ^ (1 - 2 / (k : ℝ)) := Real.one_le_rpow hN1 e1
    have hB : (1 : ℝ) ≤ ε ^ (-4 / (k : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le e2
    rw [hS]; unfold samplingScale
    exact one_le_mul_of_one_le_of_one_le hA hB
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL2 : Real.log 2 ≤ L := by
    rw [hL]; apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hLpos : 0 < L := by linarith
  -- number of repetitions
  set r : ℕ := ⌈8 * L⌉₊ with hr
  have hr_lo : 8 * L ≤ (r : ℝ) := Nat.le_ceil _
  have hr_hi : (r : ℝ) < 8 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  -- (√3/2)^r ≤ δ
  have hpow : (Real.sqrt 3 / 2) ^ r ≤ δ := by
    set x : ℝ := Real.sqrt 3 / 2 with hx
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hx0 : 0 < x := by rw [hx]; positivity
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one (by norm_num)]
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hx8 : x ^ 8 = 81 / 256 := by
      rw [hx, div_pow]
      have : Real.sqrt 3 ^ 8 = (Real.sqrt 3 ^ 2) ^ 4 := by ring
      rw [this, hs3]; norm_num
    have he : x ^ 8 ≤ Real.exp (-1) := by
      rw [hx8, Real.exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
      have := Real.exp_one_lt_d9
      linarith
    -- x^r ≤ x^(8L) = (x^8)^L ≤ exp(-1)^L = exp(-L) = δ
    have h1 : x ^ r = x ^ (r : ℝ) := (Real.rpow_natCast x r).symm
    have h2 : x ^ (r : ℝ) ≤ x ^ (8 * L) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hr_lo
    have h3 : x ^ (8 * L) = (x ^ 8) ^ L := by
      rw [Real.rpow_mul hx0.le]; norm_cast
    have h4 : (x ^ 8) ^ L ≤ (Real.exp (-1)) ^ L := Real.rpow_le_rpow (by positivity) he hLpos.le
    have h5 : (Real.exp (-1)) ^ L = δ := by
      rw [← Real.exp_mul, hL, neg_one_mul, Real.exp_neg, Real.exp_log (by positivity)]
      simp
    rw [h1]; linarith [h2, h3 ▸ h4, h5]
  set q0 : ℕ := ⌈16 * samplingScale n k ε⌉₊ with hq0
  have hq0hi : (q0 : ℝ) ≤ 17 * S := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 * samplingScale n k ε by rw [← hS]; linarith)
    rw [← hS] at this; rw [hq0]; linarith
  have hr' : (r : ℝ) ≤ 9.45 * L := by nlinarith
  have hrq : (r : ℝ) * q0 ≤ 160.65 * (S * L) := by
    have := mul_le_mul hr' hq0hi (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hSL : 0 ≤ S * L := by positivity
  have hmin : ∀ x : ℝ, x ≤ 187 * (k : ℝ) * N → x ≤ 187 * (k : ℝ) * (S * L) →
      x ≤ 187 * (k : ℝ) * min N (S * L) := by
    intro x h1 h2
    rcases min_choice N (S * L) with h | h <;> rw [h] <;> assumption
  by_cases hA : q0 < cubeSize n ∧ r * (k * q0) ≤ k * cubeSize n
  · refine ⟨r * (k * q0), ampAlg n k q0 r, ampAlg_cost n k q0 r,
      ampAlg_estimates n k q0 r ε (1 - δ) (by linarith)
        (single_run_sampling_estimate n k hk heven ε hε hε1 hA.1), ?_⟩
    have hcast : ((r * (k * q0) : ℕ) : ℝ) ≤ (k : ℝ) * N := by
      rw [hN]; exact_mod_cast hA.2
    apply hmin
    · nlinarith
    · push_cast
      have : (r : ℝ) * ((k : ℝ) * q0) = (k : ℝ) * ((r : ℝ) * q0) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hrq hk0.le
      nlinarith
  · have hcard : Fintype.card (Fin k × Cube n) = k * cubeSize n := by
      simp [Fintype.card_prod, ZMod.card, cubeSize]
    have hex := exhaustive_feasible (traceTarget n k) ε (1 - δ) hε.le (by linarith)
    refine ⟨Fintype.card (Fin k × Cube n), exhaustiveAlgorithm (traceTarget n k), hex.1, hex.2, ?_⟩
    rw [hcard]; push_cast; rw [← hN]
    apply hmin
    · nlinarith
    · rw [not_and_or] at hA
      rcases hA with h | h
      · push Not at h
        have hNq : N ≤ (q0 : ℝ) := by rw [hN]; exact_mod_cast h
        have h17 : 17 * S ≤ 187 * (S * L) := by nlinarith
        have : N ≤ 187 * (S * L) := by linarith
        have := mul_le_mul_of_nonneg_left this hk0.le
        nlinarith
      · push Not at h
        have h' : (k : ℝ) * N < (r : ℝ) * ((k : ℝ) * q0) := by
          rw [hN]; exact_mod_cast h
        have : (r : ℝ) * ((k : ℝ) * q0) = (k : ℝ) * ((r : ℝ) * q0) := by ring
        rw [this] at h'
        have := mul_le_mul_of_nonneg_left hrq hk0.le
        nlinarith
