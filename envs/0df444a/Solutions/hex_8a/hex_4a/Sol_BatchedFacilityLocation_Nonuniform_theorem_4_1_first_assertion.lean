-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.theorem_4_1_first_assertion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:10.401125+00:00
-- url     : https://prove2.me/submissions/74f8c668-c853-4a88-aff7-b94455c994a6

import Mathlib
import Definitions.hex_fb.hex_9c.Def_BFL_Run
import Theorems.hex_a8.hex_10.Thm_BatchedFacilityLocation_Nonuniform_proposition_4_8
import Theorems.hex_3f.hex_16.Thm_BatchedFacilityLocation_Nonuniform_proposition_4_9
open MeasureTheory
open scoped ENNReal
open BatchedFacilityLocation.Nonuniform
namespace BFLG41
open Classical
theorem sum_range_half (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * (1 / 2 : ℝ) ^ j + 2 * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N = 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast
    linear_combination ih
theorem sum_finset_half (J : Finset ℕ) : ∑ j ∈ J, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hsub : J ⊆ Finset.range (J.sup id + 1) := by
    intro j hj
    rw [Finset.mem_range]
    have : j ≤ J.sup id := Finset.le_sup (f := id) hj
    omega
  calc ∑ j ∈ J, (j : ℝ) * (1 / 2 : ℝ) ^ j
      ≤ ∑ j ∈ Finset.range (J.sup id + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 := by
        have := sum_range_half (J.sup id + 1)
        have : 0 ≤ 2 * (((J.sup id + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (J.sup id + 1) := by
          positivity
        linarith
theorem log_term (t T K M : ℝ) (ht : 0 < t) (htT : t ≤ T) (hK : 0 ≤ K) (hM : 1 ≤ M) :
    Real.log (1 + 2 * (Real.exp M - 1) * K / t) ≤ M + Real.log (T / t) + 2 * K / T := by
  have hT : 0 < T := lt_of_lt_of_le ht htT
  have hρ : 1 ≤ Real.exp M := Real.one_le_exp (by linarith)
  have hnn : 0 ≤ 2 * (Real.exp M - 1) * K / t := by
    apply div_nonneg _ ht.le
    have : 0 ≤ Real.exp M - 1 := by linarith
    positivity
  have h1 : 0 < 1 + 2 * (Real.exp M - 1) * K / t := by linarith
  have hTt : 1 ≤ T / t := (one_le_div ht).2 htT
  have hRHS : Real.exp M * (T / t) * (1 + 2 * K / T) =
      Real.exp M * (T / t) + 2 * Real.exp M * K / t := by
    field_simp
  have key : 1 + 2 * (Real.exp M - 1) * K / t ≤ Real.exp M * (T / t) * (1 + 2 * K / T) := by
    rw [hRHS]
    have h2 : 1 ≤ Real.exp M * (T / t) := one_le_mul_of_one_le_of_one_le hρ hTt
    have h3 : 2 * (Real.exp M - 1) * K / t ≤ 2 * Real.exp M * K / t := by
      apply div_le_div_of_nonneg_right _ ht.le
      nlinarith
    linarith
  have hpos2 : 0 < 1 + 2 * K / T := by positivity
  calc Real.log (1 + 2 * (Real.exp M - 1) * K / t)
      ≤ Real.log (Real.exp M * (T / t) * (1 + 2 * K / T)) := Real.log_le_log h1 key
    _ = M + Real.log (T / t) + Real.log (1 + 2 * K / T) := by
        rw [Real.log_mul (by positivity) hpos2.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_exp]
    _ ≤ M + Real.log (T / t) + 2 * K / T := by
        have := Real.log_le_sub_one_of_pos hpos2
        linarith
variable {S : Type*} [Fintype S] [MetricSpace S]
noncomputable def kexp (f : S → ℝ) (t : Lev f) : ℤ := Classical.choose (Lib.lev_pow_two f t)
theorem kexp_spec (f : S → ℝ) (t : Lev f) : (t : ℝ) = (2 : ℝ) ^ (kexp f t) :=
  Classical.choose_spec (Lib.lev_pow_two f t)
theorem sum_lev_log (f : S → ℝ) (c : S) :
    ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c),
      (t : ℝ) * Real.log (fhat f c / t) ≤ 2 * Real.log 2 * fhat f c := by
  classical
  set k0 : ℤ := ⌈Real.logb 2 (f c)⌉ with hk0
  have hT : fhat f c = (2 : ℝ) ^ k0 := rfl
  set LevT := Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c)
  have hk : ∀ t ∈ LevT, kexp f t ≤ k0 := by
    intro t ht
    have h := (Finset.mem_filter.1 ht).2
    rw [kexp_spec f t, hT] at h
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  let j : Lev f → ℕ := fun t => (k0 - kexp f t).toNat
  have hj : ∀ t ∈ LevT, ((j t : ℕ) : ℤ) = k0 - kexp f t := by
    intro t ht
    exact Int.toNat_of_nonneg (by linarith [hk t ht])
  have hterm : ∀ t ∈ LevT, (t : ℝ) * Real.log (fhat f c / t) =
      fhat f c * Real.log 2 * ((j t : ℝ) * (1 / 2 : ℝ) ^ (j t)) := by
    intro t ht
    have h2 : fhat f c = (t : ℝ) * (2 : ℝ) ^ (j t) := by
      rw [hT, kexp_spec f t, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hj t ht]
      ring_nf
    have htpos : 0 < (t : ℝ) := Lib.lev_pos f t
    have hdiv : fhat f c / t = (2 : ℝ) ^ (j t) := by
      rw [h2]; field_simp
    rw [hdiv, Real.log_pow, h2]
    have : (2 : ℝ) ^ (j t) * (1 / 2 : ℝ) ^ (j t) = 1 := by
      rw [← mul_pow]; norm_num
    calc (t : ℝ) * ((j t : ℝ) * Real.log 2)
        = (t : ℝ) * ((2 : ℝ) ^ (j t) * (1 / 2 : ℝ) ^ (j t)) * ((j t : ℝ) * Real.log 2) := by
          rw [this, mul_one]
      _ = _ := by ring
  have hinj : Set.InjOn j LevT := by
    intro t1 h1 t2 h2 h
    have : kexp f t1 = kexp f t2 := by
      have e1 := hj t1 h1; have e2 := hj t2 h2
      have : ((j t1 : ℕ) : ℤ) = ((j t2 : ℕ) : ℤ) := by rw [h]
      linarith
    apply Subtype.ext
    rw [kexp_spec f t1, kexp_spec f t2, this]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ t ∈ LevT, ((j t : ℝ) * (1 / 2 : ℝ) ^ (j t)) =
      ∑ m ∈ LevT.image j, ((m : ℝ) * (1 / 2 : ℝ) ^ m) := (Finset.sum_image (f := fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ m) hinj).symm
  rw [hsum]
  have hle := sum_finset_half (LevT.image j)
  have hTpos : 0 < fhat f c := Lib.fhat_pos f c
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := mul_le_mul_of_nonneg_left hle (le_of_lt (mul_pos hTpos hl2))
  linarith
theorem meas_exists {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι]
    (p q : ι → Prop) (Q : ι → X → Prop) (hQ : ∀ i, MeasurableSet {x | Q i x}) :
    MeasurableSet {x | ∃ i, p i ∧ q i ∧ Q i x} := by
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases h : p i ∧ q i
  · simpa [h.1, h.2] using hQ i
  · have : {x | p i ∧ q i ∧ Q i x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨hx.1, hx.2.1⟩
    rw [this]; exact MeasurableSet.empty
theorem meas_card {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (P : ι → X → Prop) (hP : ∀ b, MeasurableSet {x | P b x}) :
    Measurable (fun x => ((Finset.univ.filter (fun b => P b x)).card : ℝ≥0∞)) := by
  classical
  simp_rw [Finset.natCast_card_filter]
  exact Finset.measurable_sum _ (fun b _ => Measurable.ite (hP b) measurable_const measurable_const)
theorem meas_KC (tb : TieBreak S) (f : S → ℝ) (I : Instance S) (c : S) (C : Finset (Fin I.n))
    (t : Lev f) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) :
    Measurable (fun U => KC tb f I c C t σ τ U) := by
  unfold KC
  convert meas_card (fun b U => ∃ i ∈ C, I.batch i = b ∧ certified tb f I c σ τ U i t)
    (fun b => meas_exists _ _ _ (fun i => Lib.measurableSet_certified tb f I c σ τ i t))
theorem meas_LC (tb : TieBreak S) (f : S → ℝ) (I : Instance S) (c : S) (C : Finset (Fin I.n))
    (t : Lev f) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) :
    Measurable (fun U => LC tb f I c C t σ τ U) := by
  unfold LC
  convert meas_card (fun b U => ∃ i ∈ C, I.batch i = b ∧ regCertified tb f I c σ τ U i t)
    (fun b => meas_exists _ _ _ (fun i => Lib.measurableSet_regCertified tb f I c σ τ i t))
theorem WC_eq (tb : TieBreak S) (f : S → ℝ) (I : Instance S) (c : S) (C : Finset (Fin I.n))
    (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) (U : Fin I.n → Lev f → ℝ) :
    WC tb f I c C σ τ U =
      ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c),
        ENNReal.ofReal (t : ℝ) * KC tb f I c C t σ τ U := by
  classical
  unfold WC Wb KC
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_boole]
theorem later_regular (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S)
    (c : S) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) (U : Fin I.n → Lev f → ℝ)
    (hU : ∀ i t, 0 < U i t) (t : Lev f) (i1 i2 : Fin I.n)
    (hlt : arrivalKey I σ τ i1 < arrivalKey I σ τ i2)
    (h1 : certified tb f I c σ τ U i1 t) (hxi : xi f c (I.loc i1) t < (t : ℝ))
    (h2 : certified tb f I c σ τ U i2 t) : regCertified tb f I c σ τ U i2 t := by
  unfold certified at h1 h2
  unfold regCertified
  have hsub := Lib.Fplus_subset_Fpre tb f I σ τ U hlt
  have hq1 := Lib.qexc_Fplus_le tb f c (I.loc i1) t _ _ h1
  have hq2 := Lib.qexc_anti f c t hsub
  obtain ⟨hk, hle⟩ := (Lib.certStep_iff f hf c (I.loc i2) t _ (U i2) (hU i2 t)).1 h2
  refine (Lib.regCertStep_iff f hf c (I.loc i2) t _ (U i2) (hU i2 t)).2 ⟨hk, ?_⟩
  refine le_min ?_ hle
  calc ENNReal.ofReal (xi f c (I.loc i2) t + (t : ℝ) * U i2 t)
      ≤ ENNReal.ofReal (xi f c (I.loc i1) t) := hle.trans (hq2.trans hq1)
    _ ≤ ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_le_ofReal hxi.le
theorem card_level_le (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S)
    (c : S) (C : Finset (Fin I.n)) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) (hU : ∀ i t, 0 < U i t) (t : Lev f) :
    (Finset.univ.filter (fun b : Fin I.B =>
        ∃ i ∈ C, I.batch i = b ∧ certified tb f I c σ τ U i t)).card ≤
      (Finset.univ.filter (fun b : Fin I.B =>
        ∃ i ∈ C, I.batch i = b ∧ regCertified tb f I c σ τ U i t)).card +
      (C.filter (fun i => (t : ℝ) ≤ 2 * dist c (I.loc i))).card + 1 := by
  classical
  set E := Finset.univ.filter (fun b : Fin I.B =>
        ∃ i ∈ C, I.batch i = b ∧ certified tb f I c σ τ U i t)
  set R := Finset.univ.filter (fun b : Fin I.B =>
        ∃ i ∈ C, I.batch i = b ∧ regCertified tb f I c σ τ U i t)
  set G := (C.filter (fun i => (t : ℝ) ≤ 2 * dist c (I.loc i))).image I.batch
  set Sm := (E \ R) \ G
  have hsub : E ⊆ R ∪ G ∪ Sm := by
    intro b hb
    by_cases hR : b ∈ R
    · simp [hR]
    by_cases hG : b ∈ G
    · simp [hG]
    · have : b ∈ Sm := Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hb, hR⟩, hG⟩
      simp [this]
  have hSm : Sm.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro b1 hb1 b2 hb2
    obtain ⟨⟨hE1, hR1⟩, hG1⟩ := Finset.mem_sdiff.1 hb1 |>.imp_left Finset.mem_sdiff.1
    obtain ⟨⟨hE2, hR2⟩, hG2⟩ := Finset.mem_sdiff.1 hb2 |>.imp_left Finset.mem_sdiff.1
    obtain ⟨i1, hi1C, hb1', hc1⟩ := (Finset.mem_filter.1 hE1).2
    obtain ⟨i2, hi2C, hb2', hc2⟩ := (Finset.mem_filter.1 hE2).2
    have hxi : ∀ i ∈ C, ∀ b, I.batch i = b → b ∉ G → xi f c (I.loc i) t < (t : ℝ) := by
      intro i hiC b hb hbG
      have : ¬ (t : ℝ) ≤ 2 * dist c (I.loc i) := by
        intro h
        exact hbG (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hiC, h⟩, hb⟩)
      have := Lib.xi_le f c (I.loc i) t
      linarith
    by_contra hne
    have hi : i1 ≠ i2 := by
      intro h; apply hne; rw [← hb1', ← hb2', h]
    rcases lt_or_gt_of_ne (fun h => hi (Lib.arrivalKey_injective I σ τ h)) with hlt | hlt
    · have := later_regular tb f hf I c σ τ U hU t i1 i2 hlt hc1
        (hxi i1 hi1C b1 hb1' hG1) hc2
      exact hR2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, i2, hi2C, hb2', this⟩)
    · have := later_regular tb f hf I c σ τ U hU t i2 i1 hlt hc2
        (hxi i2 hi2C b2 hb2' hG2) hc1
      exact hR1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, i1, hi1C, hb1', this⟩)
  calc E.card ≤ (R ∪ G ∪ Sm).card := Finset.card_le_card hsub
    _ ≤ (R ∪ G).card + Sm.card := Finset.card_union_le _ _
    _ ≤ R.card + G.card + Sm.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ R.card + (C.filter (fun i => (t : ℝ) ≤ 2 * dist c (I.loc i))).card + 1 := by
        gcongr; exact Finset.card_image_le
theorem WC_le (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S)
    (c : S) (C : Finset (Fin I.n)) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) (hU : ∀ i t, 0 < U i t) :
    WC tb f I c C σ τ U ≤
      ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c),
        ENNReal.ofReal (t : ℝ) * LC tb f I c C t σ τ U +
      ENNReal.ofReal (4 * connC I.loc c C + 2 * fhat f c) := by
  classical
  set LevT := Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c)
  rw [WC_eq]
  have hstep : ∀ t ∈ LevT, ENNReal.ofReal (t : ℝ) * KC tb f I c C t σ τ U ≤
      ENNReal.ofReal (t : ℝ) * LC tb f I c C t σ τ U +
        ENNReal.ofReal ((t : ℝ) * ((C.filter (fun i => (t : ℝ) ≤ 2 * dist c (I.loc i))).card + 1)) := by
    intro t _
    have htpos : 0 ≤ (t : ℝ) := (Lib.lev_pos f t).le
    rw [ENNReal.ofReal_mul htpos, ← mul_add]
    gcongr
    unfold KC LC
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ← add_assoc]
    exact_mod_cast card_level_le tb f hf I c C σ τ U hU t
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by
    have := (Lib.lev_pos f t).le; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsplit : ∑ t ∈ LevT, (t : ℝ) * (((C.filter (fun i => (t : ℝ) ≤ 2 * dist c (I.loc i))).card : ℝ) + 1)
      = ∑ i ∈ C, ∑ t ∈ LevT.filter (fun t : Lev f => (t : ℝ) ≤ 2 * dist c (I.loc i)), (t : ℝ) +
        ∑ t ∈ LevT, (t : ℝ) := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.natCast_card_filter, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_filter (p := fun t : Lev f => (t : ℝ) ≤ 2 * dist c (I.loc i)) (s := LevT)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs <;> simp
  rw [hsplit]
  have h1 : ∀ i ∈ C, ∑ t ∈ LevT.filter (fun t : Lev f => (t : ℝ) ≤ 2 * dist c (I.loc i)), (t : ℝ)
      ≤ 4 * dist c (I.loc i) := by
    intro i _
    calc ∑ t ∈ LevT.filter (fun t : Lev f => (t : ℝ) ≤ 2 * dist c (I.loc i)), (t : ℝ)
        ≤ ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ 2 * dist c (I.loc i)), (t : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht
            simp only [Finset.mem_filter] at ht ⊢
            exact ⟨Finset.mem_univ _, ht.2⟩
          · intro t _ _; exact (Lib.lev_pos f t).le
      _ ≤ 2 * (2 * dist c (I.loc i)) := Lib.sum_levels_le f _ (by positivity)
      _ = 4 * dist c (I.loc i) := by ring
  have h2 := Lib.sum_levels_le f (fhat f c) (Lib.fhat_pos f c).le
  have h3 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum] at h3
  unfold connC
  linarith
theorem cluster_bound (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S)
    (hI : I.Valid) (c : S) (C : Finset (Fin I.n)) :
    Ex f I (ALGC tb f I C) ≤
      ENNReal.ofReal (130 * connC I.loc c C +
        48 * min ((harmonic I.B : ℚ) : ℝ) (8 * max 1 (Real.sqrt (Real.log (I.n + 1)))) * f c) := by
  classical
  set T := fhat f c with hTdef
  set K := connC I.loc c C with hKdef
  set M := max 1 (Real.sqrt (Real.log (I.n + 1))) with hMdef
  set Hb : ℝ := ((harmonic I.B : ℚ) : ℝ) with hHbdef
  set LevT := Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c) with hLevT
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => dist_nonneg)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hHb : 0 ≤ Hb := by
    rw [hHbdef]
    have : (0 : ℚ) ≤ harmonic I.B := by
      unfold harmonic; exact Finset.sum_nonneg (fun i _ => by positivity)
    exact_mod_cast this
  have hfc : 0 < f c := hf c
  have hT2 : T < 2 * f c := Lib.fhat_lt f hf c
  have hTpos : 0 < T := Lib.fhat_pos f c
  have hsumT : ∑ t ∈ LevT, (t : ℝ) ≤ 2 * T := Lib.sum_levels_le f T hTpos.le
  have htnn : ∀ t : Lev f, 0 ≤ (t : ℝ) := fun t => (Lib.lev_pos f t).le
  have E1 : Ex f I (WC tb f I c C) ≤ ENNReal.ofReal (Hb * (2 * T)) := by
    have heq : Ex f I (WC tb f I c C) =
        ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * Ex f I (KC tb f I c C t) := by
      rw [show WC tb f I c C = fun σ τ U => ∑ t ∈ LevT,
          ENNReal.ofReal (t : ℝ) * KC tb f I c C t σ τ U from by
        funext σ τ U; exact WC_eq tb f I c C σ τ U]
      rw [Lib.Ex_sum]
      · refine Finset.sum_congr rfl (fun t _ => ?_)
        exact Lib.Ex_const_mul _ _ (fun σ τ => meas_KC tb f I c C t σ τ)
      · intro t σ τ; exact (meas_KC tb f I c C t σ τ).const_mul _
    rw [heq]
    calc ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * Ex f I (KC tb f I c C t)
        ≤ ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * ENNReal.ofReal Hb := by
          gcongr with t ht
          exact ((proposition_4_9 tb f hf I hI c C t (Finset.mem_filter.1 ht).2 2
            (by norm_num)).1)
      _ = ENNReal.ofReal (∑ t ∈ LevT, (t : ℝ) * Hb) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (htnn t) hHb)]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [ENNReal.ofReal_mul (htnn t)]
      _ ≤ ENNReal.ofReal (Hb * (2 * T)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hsumT hHb
  have E2 : Ex f I (WC tb f I c C) ≤ ENNReal.ofReal (8 * K + 16 * M * T) := by
    set ρ := Real.exp M with hρdef
    have hρ : 1 < ρ := Real.one_lt_exp_iff.2 (by linarith)
    have hlogρ : Real.log ρ = M := Real.log_exp M
    set b : Lev f → ℝ := fun t => 3 + Real.log I.n / Real.log ρ +
      Real.log (1 + 2 * (ρ - 1) * K / (t : ℝ)) with hbdef
    have hb0 : ∀ t : Lev f, 0 ≤ b t := by
      intro t
      have h1 : 0 ≤ Real.log I.n / Real.log ρ := by
        rw [hlogρ]; exact div_nonneg (Real.log_natCast_nonneg _) (by linarith)
      have h2 : 0 ≤ Real.log (1 + 2 * (ρ - 1) * K / (t : ℝ)) := by
        apply Real.log_nonneg
        have : 0 ≤ 2 * (ρ - 1) * K / (t : ℝ) := by
          apply div_nonneg _ (htnn t)
          have : 0 ≤ ρ - 1 := by linarith
          positivity
        linarith
      simp only [hbdef]; linarith
    have hmono : Ex f I (WC tb f I c C) ≤ Ex f I (fun σ τ U =>
        ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * LC tb f I c C t σ τ U +
          ENNReal.ofReal (4 * K + 2 * T)) := by
      apply Lib.Ex_mono_ae
      intro σ τ
      filter_upwards [Lib.lotteryLaw_pos_ae f (Fin I.n)] with U hU
      exact WC_le tb f hf I c C σ τ U hU
    have hlin : Ex f I (fun σ τ U =>
        ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * LC tb f I c C t σ τ U +
          ENNReal.ofReal (4 * K + 2 * T)) =
        ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * Ex f I (LC tb f I c C t) +
          ENNReal.ofReal (4 * K + 2 * T) := by
      rw [Lib.Ex_add (X := fun σ τ U => ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * LC tb f I c C t σ τ U)]
      · rw [Lib.Ex_const, Lib.Ex_sum]
        · congr 1
          refine Finset.sum_congr rfl (fun t _ => ?_)
          exact Lib.Ex_const_mul _ _ (fun σ τ => meas_LC tb f I c C t σ τ)
        · intro t σ τ; exact (meas_LC tb f I c C t σ τ).const_mul _
      · intro σ τ
        exact Finset.measurable_sum _ (fun t _ => (meas_LC tb f I c C t σ τ).const_mul _)
    refine hmono.trans (hlin ▸ ?_)
    calc ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * Ex f I (LC tb f I c C t) +
          ENNReal.ofReal (4 * K + 2 * T)
        ≤ ∑ t ∈ LevT, ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (b t) +
          ENNReal.ofReal (4 * K + 2 * T) := by
          gcongr with t ht
          exact ((proposition_4_9 tb f hf I hI c C t (Finset.mem_filter.1 ht).2 ρ hρ).2)
      _ = ENNReal.ofReal (∑ t ∈ LevT, (t : ℝ) * b t + (4 * K + 2 * T)) := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun t _ => mul_nonneg (htnn t) (hb0 t)))
            (by positivity)]
          rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (htnn t) (hb0 t))]
          congr 1
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [ENNReal.ofReal_mul (htnn t)]
      _ ≤ ENNReal.ofReal (8 * K + 16 * M * T) := by
          apply ENNReal.ofReal_le_ofReal
          set L := Real.log I.n
          have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
          have hLM : L / M ≤ M := by
            rw [div_le_iff₀ (by linarith)]
            have hlog1 : 0 ≤ Real.log (I.n + 1) := Real.log_nonneg (by
              have : (0 : ℝ) ≤ I.n := Nat.cast_nonneg _
              linarith)
            have hsq : Real.log (I.n + 1) ≤ M * M := by
              have hs : Real.sqrt (Real.log (I.n + 1)) ≤ M := le_max_right _ _
              have := Real.sq_sqrt hlog1
              nlinarith [Real.sqrt_nonneg (Real.log (↑I.n + 1))]
            have hLle : L ≤ Real.log (I.n + 1) := by
              rcases Nat.eq_zero_or_pos I.n with h0 | hpos
              · rw [show L = 0 by simp [L, h0]]; exact hlog1
              · apply Real.log_le_log (by exact_mod_cast hpos) (by linarith)
            linarith
          have hterm : ∀ t ∈ LevT, (t : ℝ) * b t ≤
              (t : ℝ) * (3 + L / M + M) + (t : ℝ) * Real.log (T / t) + (2 * K / T) * (t : ℝ) := by
            intro t ht
            have htp : 0 < (t : ℝ) := Lib.lev_pos f t
            have htT : (t : ℝ) ≤ T := (Finset.mem_filter.1 ht).2
            have hlt := log_term (t : ℝ) T K M htp htT hK hM1
            simp only [hbdef, hlogρ]
            have := mul_le_mul_of_nonneg_left hlt htp.le
            have e : (t : ℝ) * (2 * K / T) = (2 * K / T) * (t : ℝ) := by ring
            nlinarith
          have hsum1 := Finset.sum_le_sum hterm
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            at hsum1
          have hlogsum := sum_lev_log f c
          have hl2 : Real.log 2 < 1 := by
            have := Real.log_two_lt_d9; norm_num at this; linarith
          have hcoef : 0 ≤ 3 + L / M + M := by
            have : 0 ≤ L / M := div_nonneg hL0 (by linarith)
            linarith
          have hA : (∑ t ∈ LevT, (t : ℝ)) * (3 + L / M + M) ≤ (2 * T) * (3 + L / M + M) :=
            mul_le_mul_of_nonneg_right hsumT hcoef
          have hB : (2 * K / T) * ∑ t ∈ LevT, (t : ℝ) ≤ (2 * K / T) * (2 * T) :=
            mul_le_mul_of_nonneg_left hsumT (by positivity)
          have hC : (2 * K / T) * (2 * T) = 4 * K := by field_simp; ring
          have hD : 2 * Real.log 2 * T ≤ 2 * T := by nlinarith
          nlinarith
  have hm : 0 ≤ min Hb (8 * M) := le_min hHb (by linarith)
  have EW : Ex f I (WC tb f I c C) ≤ ENNReal.ofReal (8 * K + 4 * f c * min Hb (8 * M)) := by
    rcases le_total Hb (8 * M) with h | h
    · rw [min_eq_left h]
      refine E1.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith
    · rw [min_eq_right h]
      refine E2.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith
  calc Ex f I (ALGC tb f I C)
      ≤ 34 * ENNReal.ofReal K + 12 * Ex f I (WC tb f I c C) :=
        proposition_4_8 tb f hf I hI c C
    _ ≤ 34 * ENNReal.ofReal K + 12 * ENNReal.ofReal (8 * K + 4 * f c * min Hb (8 * M)) := by
        gcongr
    _ = ENNReal.ofReal (130 * K + 48 * min Hb (8 * M) * f c) := by
        have h1 : (34 : ℝ≥0∞) * ENNReal.ofReal K = ENNReal.ofReal (34 * K) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        have h2 : (12 : ℝ≥0∞) * ENNReal.ofReal (8 * K + 4 * f c * min Hb (8 * M)) =
            ENNReal.ofReal (12 * (8 * K + 4 * f c * min Hb (8 * M))) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
end BFLG41
open BFLG41 in
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S)
    (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (a : Fin I.n → S) :
    Ex f I (ALG tb f I) ≤
      ENNReal.ofReal (130 * connCost I.loc a +
        48 * min ((harmonic I.B : ℚ) : ℝ) (8 * max 1 (Real.sqrt (Real.log (I.n + 1)))) *
          openCost f a) := by
  classical
  set m := min ((harmonic I.B : ℚ) : ℝ) (8 * max 1 (Real.sqrt (Real.log (I.n + 1)))) with hmdef
  set A := Finset.univ.image a
  have hm : 0 ≤ m := by
    have h1 : (0 : ℚ) ≤ harmonic I.B := by
      unfold harmonic; exact Finset.sum_nonneg (fun i _ => by positivity)
    have h2 : (0 : ℝ) ≤ 8 * max 1 (Real.sqrt (Real.log (I.n + 1))) := by
      have := le_max_left (1 : ℝ) (Real.sqrt (Real.log (I.n + 1))); linarith
    exact le_min (by exact_mod_cast h1) h2
  have hALG : ALG tb f I = fun σ τ U =>
      ∑ c ∈ A, ALGC tb f I (Finset.univ.filter (fun i => a i = c)) σ τ U := by
    funext σ τ U
    unfold ALG ALGC
    exact (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem a
      (Finset.mem_univ i)) _).symm
  rw [hALG, Lib.Ex_sum]
  · have hb : ∀ c ∈ A, Ex f I (ALGC tb f I (Finset.univ.filter (fun i => a i = c))) ≤
        ENNReal.ofReal (130 * connC I.loc c (Finset.univ.filter (fun i => a i = c)) +
          48 * m * f c) := fun c _ => cluster_bound tb f hf I hI c _
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => by
      have : 0 ≤ connC I.loc c (Finset.univ.filter (fun i => a i = c)) :=
        Finset.sum_nonneg (fun i _ => dist_nonneg)
      have := (hf c).le
      positivity)]
    apply le_of_eq
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    · unfold connCost connC
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := A) (g := a)
        (fun i _ => Finset.mem_image_of_mem a (Finset.mem_univ i))]
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun i hi => ?_))
      rw [(Finset.mem_filter.1 hi).2, dist_comm]
  · intro c σ τ
    exact Finset.measurable_sum _ (fun i _ => Lib.measurable_cost tb f I σ τ i)
