-- Prove2me | solution 1 for DeepQOperator.eq_49_budget
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T13:44:50.018162+00:00
-- url     : https://prove2.me/submissions/d7963e9d-0a1a-4f91-97db-3c18e4e62bfd

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family
import Definitions.hex_c3.hex_7d.Def_DeepQOperator_Quantizer
import Definitions.hex_88.hex_99.Def_DeepQOperator_ReplyProtocol
import Definitions.hex_7c.hex_1a.Def_DeepQOperator_Sampling


open MeasureTheory ProbabilityTheory

namespace Sol_DQ_eq_47
open DeepQOperator

lemma walsh_abs (r i : ℕ) (v : Fin (2 ^ r)) : |walsh r i v| = 1 := by
  unfold walsh; simp

instance (m : ℕ) : DiscreteMeasurableSpace (Fin sampleSize → Addr m) := inferInstance

lemma uniform_pi (m : ℕ) :
    (uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
      Measure.pi (fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m))) := by
  rw [Measure.ext_iff_singleton]
  intro a
  rw [Measure.pi_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one]
  push_cast
  rw [ENNReal.inv_pow]

lemma integral_uniform (m : ℕ) (f : Addr m → ℝ) :
    ∫ x, f x ∂(uniformOn (Set.univ : Set (Addr m))) = (∑ x, f x) / (nn m : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, smul_eq_mul,
    Fintype.card_fin]
  rw [Finset.sum_div, Finset.sum_congr rfl]
  intro x _
  rw [ENNReal.toReal_div]; simp; ring


instance addrNonempty (m : ℕ) : Nonempty (Addr m) := ⟨⟨0, Nat.two_pow_pos _⟩⟩

instance probU (m : ℕ) : IsProbabilityMeasure (uniformOn (Set.univ : Set (Addr m))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- the summand `f(x) = c_i(x) a_x` -/
noncomputable def fS (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (x : Addr m) : ℝ :=
  walsh (rr m) i x * θ (Sum.inl x)

lemma fS_sq_le (m : ℕ) (θ : Coord m → ℝ)
    (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) (i : Fin m) (x : Addr m) :
    fS m θ i x ^ 2 ≤ 1 := by
  have h1 : |fS m θ i x| ≤ 1 := by
    unfold fS; rw [abs_mul, walsh_abs, one_mul]; exact abs_le.2 (ha x)
  have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  simpa using this

lemma expect_k (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (k : Fin sampleSize) (g : ℝ → ℝ) :
    ∫ V, g (fS m θ i (V k)) ∂(uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
      (∑ x, g (fS m θ i x)) / (nn m : ℝ) := by
  rw [uniform_pi, integral_comp_eval (μ := fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m))) (i := k) (f := fun x => g (fS m θ i x))
    (Measurable.of_discrete.aestronglyMeasurable), integral_uniform]

lemma bScore_eq (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) :
    bScore m i θ = (∑ x, fS m θ i x) / (nn m : ℝ) / 2 := by
  unfold bScore fS; rw [div_div, mul_comm (2:ℝ)]

lemma sampleMean_eq (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (V : Fin sampleSize → Addr m) :
    sampleMean i V (fun w => θ (Sum.inl w)) =
      (1 / 2048 : ℝ) * ∑ k, fS m θ i (V k) := by
  unfold sampleMean fS; norm_num

theorem main (m : ℕ) (θ : Coord m → ℝ)
    (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) (i : Fin m) :
    (∀ k : Fin sampleSize,
      ∫ V, walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2
        ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
        bScore m i θ) ∧
    ∫ V, sampleMean i V (fun w => θ (Sum.inl w))
        ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) = bScore m i θ ∧
    ProbabilityTheory.variance (fun V => sampleMean i V (fun w => θ (Sum.inl w)))
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) ≤
      1 / (4 * (sampleSize : ℝ)) ∧
    1 / (4 * (sampleSize : ℝ)) = 1 / 4096 ∧
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m)))
        {V | 3 / 64 < |sampleMean i V (fun w => θ (Sum.inl w)) - bScore m i θ|} ≤
      ENNReal.ofReal (1 / 9) := by
  set μ := (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) with hμ
  have : IsProbabilityMeasure μ := by rw [hμ, uniform_pi]; infer_instance
  have hE1 : ∀ k : Fin sampleSize,
      ∫ V, walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2 ∂μ = bScore m i θ := by
    intro k
    have := expect_k m θ i k (fun t => t / 2)
    rw [show (fun V : Fin sampleSize → Addr m => walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2)
      = fun V => fS m θ i (V k) / 2 from rfl, this, bScore_eq, ← Finset.sum_div]
    ring
  have hE2 : ∫ V, sampleMean i V (fun w => θ (Sum.inl w)) ∂μ = bScore m i θ := by
    simp_rw [sampleMean_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have : ∀ k : Fin sampleSize, ∫ V, fS m θ i (V k) ∂μ = (∑ x, fS m θ i x) / (nn m : ℝ) :=
      fun k => expect_k m θ i k id
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, bScore_eq]
    simp; ring
  have hV : ProbabilityTheory.variance (fun V => sampleMean i V (fun w => θ (Sum.inl w))) μ ≤
      1 / 4096 := by
    simp_rw [sampleMean_eq]
    rw [variance_const_mul]
    have hsum : (fun V : Fin sampleSize → Addr m => ∑ k, fS m θ i (V k)) =
        ∑ k : Fin sampleSize, (fun V : Fin sampleSize → Addr m => fS m θ i (V k)) := by
      ext V; simp
    rw [hsum, IndepFun.variance_sum (fun _ _ => MemLp.of_discrete)]
    · have hb : ∀ k : Fin sampleSize,
          variance (fun V : Fin sampleSize → Addr m => fS m θ i (V k)) μ ≤ 1 := by
        intro k
        refine (variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable).trans ?_
        have := expect_k m θ i k (fun t => t ^ 2)
        rw [show ((fun V : Fin sampleSize → Addr m => fS m θ i (V k)) ^ 2) =
          fun V => fS m θ i (V k) ^ 2 from rfl, this]
        rw [div_le_one (by positivity)]
        calc ∑ x, fS m θ i x ^ 2 ≤ ∑ _x : Addr m, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => fS_sq_le m θ ha i x
          _ = (nn m : ℝ) := by simp
      calc (1 / 2048 : ℝ) ^ 2 * ∑ k, variance (fun V => fS m θ i (V k)) μ
          ≤ (1 / 2048 : ℝ) ^ 2 * ∑ _k : Fin sampleSize, (1 : ℝ) := by
            gcongr with k; exact hb k
        _ = 1 / 4096 := by simp; norm_num
    · intro k _ l _ hkl
      have hind := iIndepFun_pi (μ := fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m)))
        (X := fun _ => fS m θ i) (fun _ => Measurable.of_discrete.aemeasurable)
      rw [hμ, uniform_pi]
      exact hind.indepFun hkl
  refine ⟨hE1, hE2, ?_, by norm_num, ?_⟩
  · refine hV.trans (le_of_eq ?_); norm_num
  · calc μ {V | 3 / 64 < |sampleMean i V (fun w => θ (Sum.inl w)) - bScore m i θ|}
        ≤ μ {V | 3 / 64 ≤ |sampleMean i V (fun w => θ (Sum.inl w)) - μ[fun V =>
            sampleMean i V (fun w => θ (Sum.inl w))]|} := by
          apply measure_mono; intro V hV'; simp only [Set.mem_ofPred_eq] at hV' ⊢
          rw [hE2]; exact hV'.le
      _ ≤ ENNReal.ofReal (variance (fun V => sampleMean i V (fun w => θ (Sum.inl w))) μ /
            (3 / 64) ^ 2) := meas_ge_le_variance_div_sq MemLp.of_discrete (by norm_num)
      _ ≤ ENNReal.ofReal (1 / 9) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by norm_num)]
          linarith


/-! ## Order statistics of the odd median -/

noncomputable def srt {R : ℕ} (x : Fin R → ℝ) : List ℝ :=
  (List.ofFn x).mergeSort (fun a b => decide (a ≤ b))

lemma srt_len {R : ℕ} (x : Fin R → ℝ) : (srt x).length = R := by simp [srt]

lemma srt_pw {R : ℕ} (x : Fin R → ℝ) : (srt x).Pairwise (fun a b => decide (a ≤ b) = true) :=
  List.pairwise_mergeSort (fun a b c hab hbc => by simp at *; linarith)
    (fun a b => by simpa using le_total a b) _

lemma med_eq {R : ℕ} (x : Fin R → ℝ) (h : R / 2 < R) :
    oddMedian x = (srt x)[R / 2]'(by rw [srt_len]; exact h) := by
  unfold oddMedian
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  rfl

lemma cnt_eq {R : ℕ} (x : Fin R → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun t => p (x t))).card = (srt x).countP (fun a => decide (p a)) := by
  rw [srt, (List.mergeSort_perm _ _).countP_eq, List.ofFn_eq_map, List.countP_map, Fin.univ_def]
  simp [Finset.filter, List.countP_eq_length_filter, Function.comp_def]

lemma count_le {R : ℕ} (x : Fin R → ℝ) (h : R / 2 < R) :
    R / 2 + 1 ≤ (Finset.univ.filter (fun t => x t ≤ oddMedian x)).card := by
  rw [cnt_eq x (fun a => a ≤ oddMedian x)]
  have hL := srt_len x
  have hpw := srt_pw x
  have hall : ∀ a ∈ (srt x).take (R / 2 + 1), a ≤ oddMedian x := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_take, med_eq x h]
    simp only [List.length_take] at hj
    rcases lt_or_eq_of_le (show j ≤ R / 2 by omega) with hlt | heq
    · have := List.pairwise_iff_getElem.1 hpw j (R / 2) (by omega) (by omega) hlt
      simpa using this
    · subst heq; exact le_refl _
  calc R / 2 + 1 = ((srt x).take (R / 2 + 1)).countP (fun a => decide (a ≤ oddMedian x)) := by
        rw [List.countP_eq_length.2 (fun a ha => by simpa using hall a ha), List.length_take]
        omega
    _ ≤ _ := (List.take_sublist _ _).countP_le

lemma count_ge {R : ℕ} (x : Fin R → ℝ) (h : R / 2 < R) :
    R - R / 2 ≤ (Finset.univ.filter (fun t => oddMedian x ≤ x t)).card := by
  rw [cnt_eq x (fun a => oddMedian x ≤ a)]
  have hL := srt_len x
  have hpw := srt_pw x
  have hall : ∀ a ∈ (srt x).drop (R / 2), oddMedian x ≤ a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_drop, med_eq x h]
    simp only [List.length_drop] at hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have := List.pairwise_iff_getElem.1 hpw (R / 2) (R / 2 + j) (by omega) (by omega) (by omega)
      simpa using this
  calc R - R / 2 = ((srt x).drop (R / 2)).countP (fun a => decide (oddMedian x ≤ a)) := by
        rw [List.countP_eq_length.2 (fun a ha => by simpa using hall a ha), List.length_drop]
        omega
    _ ≤ _ := (List.drop_sublist _ _).countP_le

lemma med_le {R : ℕ} (hR : 0 < R) (x y : Fin R → ℝ) (ρ : ℝ) (h : ∀ t, |x t - y t| ≤ ρ) :
    oddMedian x ≤ oddMedian y + ρ := by
  by_contra hc
  push Not at hc
  have hk : R / 2 < R := by omega
  have hA := count_ge x hk
  have hB := count_le y hk
  have hdis : Disjoint (Finset.univ.filter (fun t => oddMedian x ≤ x t))
      (Finset.univ.filter (fun t => y t ≤ oddMedian y)) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    have := (abs_le.1 (h t)).2
    linarith
  have := Finset.card_union_of_disjoint hdis
  have := Finset.card_le_univ (Finset.univ.filter (fun t => oddMedian x ≤ x t) ∪
      Finset.univ.filter (fun t => y t ≤ oddMedian y))
  simp only [Fintype.card_fin] at this
  omega

theorem med_lip {R : ℕ} (hR : Odd R) (x y : Fin R → ℝ) (ρ : ℝ) (h : ∀ t, |x t - y t| ≤ ρ) :
    |oddMedian x - oddMedian y| ≤ ρ := by
  have hR0 : 0 < R := hR.pos
  rw [abs_sub_le_iff]
  constructor
  · linarith [med_le hR0 x y ρ h]
  · linarith [med_le hR0 y x ρ (fun t => by rw [abs_sub_comm]; exact h t)]

lemma med_bad {R : ℕ} (hR : Odd R) (x : Fin R → ℝ) (b c : ℝ) (hc : c < |oddMedian x - b|) :
    R / 2 + 1 ≤ (Finset.univ.filter (fun t => c < |x t - b|)).card := by
  have hk : R / 2 < R := by have := hR.pos; omega
  obtain ⟨r, rfl⟩ := hR
  rcases lt_abs.1 hc with h1 | h1
  · refine le_trans ?_ (le_trans (count_ge x hk) (Finset.card_le_card ?_))
    · omega
    · intro t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro ht; rw [lt_abs]; left; linarith
  · refine le_trans (count_le x hk) (Finset.card_le_card ?_)
    intro t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro ht; rw [lt_abs]; right; linarith

/-! ## The five-bit quantizer -/

lemma q5 (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |qRound 5 x - x| ≤ 1 / 32 := by
  obtain ⟨hx1, hx2⟩ := hx
  unfold qRound recon jEnc
  have h16 : (2 : ℝ) ^ (5 - 1) = 16 := by norm_num
  rw [h16]
  have hf1 := Int.floor_le (16 * (x + 1))
  have hf2 := Int.lt_floor_add_one (16 * (x + 1))
  have h0 : 0 ≤ ⌊16 * (x + 1)⌋ := Int.floor_nonneg.2 (by linarith)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hn] at hf1 hf2 ⊢
  simp only [Int.toNat_natCast, Int.cast_natCast] at hf1 hf2 ⊢
  have hn32 : (n : ℝ) ≤ 32 := by linarith
  rw [abs_le]
  rcases le_or_gt n 31 with h | h
  · rw [Nat.min_eq_right (by norm_num; omega)]
    constructor <;> norm_num <;> linarith
  · have hn' : n = 32 := by
      have : n ≤ 32 := by exact_mod_cast hn32
      omega
    subst hn'
    rw [Nat.min_eq_left (by norm_num)]
    norm_num at hf1 ⊢
    constructor <;> linarith

lemma part2 (m : ℕ) (θ : Coord m → ℝ) (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1)
    (V : Fin sampleSize → Addr m) (i : Fin m) :
    |sampleMean i V (fun w => qRound 5 (θ (Sum.inl w))) - sampleMean i V (fun w => θ (Sum.inl w))|
      ≤ 1 / 64 := by
  unfold sampleMean
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hs : |∑ k, (walsh (rr m) i (V k) * qRound 5 (θ (Sum.inl (V k))) -
      walsh (rr m) i (V k) * θ (Sum.inl (V k)))| ≤ ∑ _k : Fin sampleSize, (1 / 32 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul, walsh_abs, one_mul]
    exact q5 _ (ha _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
  rw [abs_of_pos (by norm_num)]
  calc _ ≤ (1 / (2 * (sampleSize : ℝ))) * ((1024 : ℕ) • (1 / 32 : ℝ)) := by gcongr
    _ = 1 / 64 := by norm_num

/-! ## Repetitions -/

instance (m : ℕ) : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

lemma seed_pi (m R : ℕ) :
    samplingSeedLaw m R =
      Measure.pi (fun _ : Fin R => uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) := by
  unfold samplingSeedLaw
  rw [Measure.ext_iff_singleton]
  intro a
  rw [Measure.pi_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one]
  push_cast
  rw [ENNReal.inv_pow]

lemma real_bound (L : ℕ) :
    (2 : ℝ) ^ (2 * L + 1) * (1 / 9) ^ (L + 1) ≤ (2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2) := by
  have e : (-((2 * L + 1 : ℕ) : ℝ) / 2) = -(L : ℝ) + (-1 / 2) := by push_cast; ring
  rw [e, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have h12 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
    rw [Real.rpow_neg_one] at this; simpa using this
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  have h89 : (8 : ℝ) ^ L ≤ 9 ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
  have ha3 : ((2 : ℝ) ^ L) ^ 3 = 8 ^ L := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h9 : (0 : ℝ) < 9 ^ L := by positivity
  calc (2 : ℝ) ^ (2 * L + 1) * (1 / 9) ^ (L + 1) = 2 * (2 ^ L) ^ 2 / (9 * 9 ^ L) := by
        rw [pow_succ, pow_mul', one_div_pow, pow_succ (9:ℝ)]; field_simp
    _ ≤ (2 ^ L)⁻¹ * (1 / 2) := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
    _ ≤ _ := by gcongr

theorem part1 (m L : ℕ) (θ : Coord m → ℝ) (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1)
    (i : Fin m) :
    samplingSeedLaw m (2 * L + 1)
        {ω | 3 / 64 < |oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) -
          bScore m i θ|} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2)) := by
  set B : Set (Fin sampleSize → Addr m) :=
    {V | 3 / 64 < |sampleMean i V (fun w => θ (Sum.inl w)) - bScore m i θ|} with hB
  have hμB : uniformOn (Set.univ : Set (Fin sampleSize → Addr m)) B ≤ ENNReal.ofReal (1 / 9) :=
    (main m θ ha i).2.2.2.2
  set 𝒮 := (Finset.univ : Finset (Finset (Fin (2 * L + 1)))).filter (fun S => L + 1 ≤ S.card)
  have hsub : {ω : Fin (2 * L + 1) → Fin sampleSize → Addr m |
      3 / 64 < |oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) - bScore m i θ|} ⊆
      ⋃ S ∈ 𝒮, {ω | ∀ t ∈ S, ω t ∈ B} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have := med_bad (odd_two_mul_add_one L) _ _ _ hω
    rw [show (2 * L + 1) / 2 = L by omega] at this
    simp only [Set.mem_iUnion]
    refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩, ?_⟩
    intro t ht
    simpa [hB] using ht
  have hone : ∀ S : Finset (Fin (2 * L + 1)), S ∈ 𝒮 →
      samplingSeedLaw m (2 * L + 1) {ω | ∀ t ∈ S, ω t ∈ B} ≤ ENNReal.ofReal (1 / 9) ^ (L + 1) := by
    intro S hS
    have hS' := (Finset.mem_filter.1 hS).2
    have hset : {ω : Fin (2 * L + 1) → Fin sampleSize → Addr m | ∀ t ∈ S, ω t ∈ B} =
        Set.univ.pi (fun t => if t ∈ S then B else Set.univ) := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
      constructor
      · intro h t; split_ifs with ht
        · exact h t ht
        · trivial
      · intro h t ht; simpa [ht] using h t
    rw [hset, seed_pi, Measure.pi_pi]
    calc ∏ t, uniformOn (Set.univ : Set (Fin sampleSize → Addr m)) (if t ∈ S then B else Set.univ)
        ≤ ∏ t : Fin (2 * L + 1), (if t ∈ S then ENNReal.ofReal (1 / 9) else 1) := by
          refine Finset.prod_le_prod' fun t _ => ?_
          split_ifs
          · exact hμB
          · exact prob_le_one
      _ = ENNReal.ofReal (1 / 9) ^ S.card := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      _ ≤ ENNReal.ofReal (1 / 9) ^ (L + 1) :=
          pow_le_pow_right_of_le_one' (by rw [ENNReal.ofReal_le_one]; norm_num) hS'
  calc _ ≤ samplingSeedLaw m (2 * L + 1) (⋃ S ∈ 𝒮, {ω | ∀ t ∈ S, ω t ∈ B}) := measure_mono hsub
    _ ≤ ∑ S ∈ 𝒮, samplingSeedLaw m (2 * L + 1) {ω | ∀ t ∈ S, ω t ∈ B} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ 𝒮, ENNReal.ofReal (1 / 9) ^ (L + 1) := Finset.sum_le_sum hone
    _ = (𝒮.card : ENNReal) * ENNReal.ofReal (1 / 9) ^ (L + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ (2 * L + 1) : ℕ) : ENNReal) * ENNReal.ofReal (1 / 9) ^ (L + 1) := by
        gcongr
        calc 𝒮.card ≤ (Finset.univ : Finset (Finset (Fin (2 * L + 1)))).card :=
              Finset.card_filter_le _ _
          _ = 2 ^ (2 * L + 1) := by simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * L + 1) * (1 / 9) ^ (L + 1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (real_bound L)

lemma part1b (m : ℕ) (hm : 2 ≤ m) (δ : ℝ) (hδ0 : 0 < δ) :
    (2 : ℝ) ^ (-((2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1 : ℕ) : ℝ) / 2) ≤ δ / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpos : (0 : ℝ) < m / δ := by positivity
  have hc := Nat.le_ceil (Real.logb 2 ((m : ℝ) / δ))
  calc (2 : ℝ) ^ (-((2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1 : ℕ) : ℝ) / 2)
      ≤ (2 : ℝ) ^ (-Real.logb 2 ((m : ℝ) / δ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
    _ = δ / m := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos, inv_div]

theorem part4 (m L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hm0 : 0 < m) (θ : Coord m → ℝ)
    (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1)
    (hc : (2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2) ≤ δ / m) :
    ENNReal.ofReal (1 - δ) ≤
      samplingSeedLaw m (2 * L + 1)
        {ω | ∀ i : Fin m,
          |oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) -
            bScore m i θ| ≤ 1 / 16} := by
  set μ := samplingSeedLaw m (2 * L + 1)
  have : IsProbabilityMeasure μ := by simp only [μ]; rw [seed_pi]; infer_instance
  set G := {ω : Fin (2 * L + 1) → Fin sampleSize → Addr m | ∀ i : Fin m,
          |oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) -
            bScore m i θ| ≤ 1 / 16}
  set Bad := fun i : Fin m => {ω : Fin (2 * L + 1) → Fin sampleSize → Addr m |
      3 / 64 < |oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) - bScore m i θ|}
  have hsub : Gᶜ ⊆ ⋃ i, Bad i := by
    intro ω hω
    simp only [G, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hω
    obtain ⟨i, hi⟩ := hω
    simp only [Set.mem_iUnion, Bad, Set.mem_setOf_eq]
    refine ⟨i, ?_⟩
    have hl := med_lip (odd_two_mul_add_one L)
      (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w))))
      (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) (1 / 64)
      (fun t => part2 m θ ha (ω t) i)
    have := abs_sub_le (oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))))
      (oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w)))) (bScore m i θ)
    linarith
  have hGc : μ Gᶜ ≤ ENNReal.ofReal δ := by
    calc μ Gᶜ ≤ μ (⋃ i, Bad i) := measure_mono hsub
      _ ≤ ∑ i, μ (Bad i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin m, ENNReal.ofReal ((2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2)) :=
          Finset.sum_le_sum fun i _ => part1 m L θ ha i
      _ = ENNReal.ofReal (m * (2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal δ := by
          apply ENNReal.ofReal_le_ofReal
          have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
          calc (m : ℝ) * _ ≤ m * (δ / m) := by gcongr
            _ = δ := by field_simp
  have hG : μ G = 1 - μ Gᶜ := by
    rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, ENNReal.sub_sub_cancel ENNReal.one_ne_top
      prob_le_one]
  rw [hG, ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hGc 1

end Sol_DQ_eq_47

open MeasureTheory DeepQOperator in
theorem DQ47_sol (m : ℕ) (hm : 2 ≤ m) (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2)
    (θ : Coord m → ℝ) (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ i : Fin m,
      samplingSeedLaw m (2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1)
          {ω | 3 / 64 < |oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) -
            bScore m i θ|} ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1 : ℕ) : ℝ) / 2))) ∧
    (2 : ℝ) ^ (-((2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1 : ℕ) : ℝ) / 2) ≤ δ / m ∧
    (∀ (ω : Fin (2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1) → Fin sampleSize → Addr m) t (i : Fin m),
      |sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w))) -
        sampleMean i (ω t) (fun w => θ (Sum.inl w))| ≤ 1 / 64) ∧
    (∀ (R : ℕ), Odd R → ∀ (x y : Fin R → ℝ) (ρ : ℝ), (∀ t, |x t - y t| ≤ ρ) →
      |oddMedian x - oddMedian y| ≤ ρ) ∧
    ENNReal.ofReal (1 - δ) ≤
      samplingSeedLaw m (2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1)
        {ω | ∀ i : Fin m,
          |oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) -
            bScore m i θ| ≤ 1 / 16} :=
  ⟨fun i => Sol_DQ_eq_47.part1 m _ θ ha i, Sol_DQ_eq_47.part1b m hm δ hδ0,
    fun ω t i => Sol_DQ_eq_47.part2 m θ ha (ω t) i,
    fun _ hR x y ρ h => Sol_DQ_eq_47.med_lip hR x y ρ h,
    Sol_DQ_eq_47.part4 m _ δ hδ0 (by omega) θ ha (Sol_DQ_eq_47.part1b m hm δ hδ0)⟩


open Finset

namespace Sol_DQ_candidate_event
open DeepQOperator

/-- Walsh word on naturals. -/
noncomputable def W (r i v : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((Finset.range r).filter (fun k => (i.testBit k && v.testBit k) = true)).card

lemma walsh_eq (r i : ℕ) (v : Fin (2 ^ r)) : walsh r i v = W r i v := rfl

lemma W_sq (r i v : ℕ) : W r i v * W r i v = 1 := by
  unfold W; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma W_cases (r i v : ℕ) : W r i v = 1 ∨ W r i v = -1 := by
  unfold W; exact neg_one_pow_eq_or ℝ _

lemma W_succ (r i v : ℕ) :
    W (r + 1) i v = W r i v * (if (i.testBit r && v.testBit r) = true then -1 else 1) := by
  unfold W
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), pow_succ]
  · simp

lemma W_low (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i v = W r i v := by
  rw [W_succ, Nat.testBit_eq_false_of_lt hv]; simp

lemma W_high (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i (2 ^ r + v) = W r i v * (if i.testBit r = true then -1 else 1) := by
  rw [W_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hv]
  congr 1
  · unfold W
    congr 2
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.testBit_two_pow_add_gt hk]
  · simp

lemma sum_W (r i j : ℕ) :
    ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v =
      if (∀ k < r, i.testBit k = j.testBit k) then (2 ^ r : ℝ) else 0 := by
  induction r with
  | zero => simp [W]
  | succ r ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i v * W (r + 1) j v
        = ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v := by
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_low _ _ _ hv, W_low _ _ _ hv]
    have h2 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i (2 ^ r + v) * W (r + 1) j (2 ^ r + v)
        = (∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v) *
          ((if i.testBit r = true then -1 else 1) * (if j.testBit r = true then -1 else 1)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_high _ _ _ hv, W_high _ _ _ hv]; ring
    rw [h1, h2, ih]
    have key : (∀ k < r + 1, i.testBit k = j.testBit k) ↔
        ((∀ k < r, i.testBit k = j.testBit k) ∧ i.testBit r = j.testBit r) := by
      constructor
      · intro h; exact ⟨fun k hk => h k (by omega), h r (by omega)⟩
      · rintro ⟨h, h'⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact h k hk
        · subst hk; exact h'
    by_cases hA : ∀ k < r, i.testBit k = j.testBit k
    · by_cases hB : i.testBit r = j.testBit r
      · rw [if_pos hA, if_pos (key.mpr ⟨hA, hB⟩), hB]; split_ifs <;> ring
      · rw [if_pos hA, if_neg (fun h => hB (key.mp h).2)]
        cases hi : i.testBit r <;> cases hj : j.testBit r <;> simp_all
    · rw [if_neg hA, if_neg (fun h => hA (key.mp h).1)]; ring

lemma exists_bit_ne (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ¬ ∀ k < r, i.testBit k = j.testBit k := by
  intro h
  apply hij
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < r
  · exact h k hk
  · have h2 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem orth (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ∑ v : Fin (2 ^ r), walsh r i v * walsh r j v = 0 := by
  simp only [walsh_eq]
  rw [Fin.sum_univ_eq_sum_range (fun v => W r i v * W r j v), sum_W,
    if_neg (exists_bit_ne r i j hi hj hij)]

theorem norm_sq (r i : ℕ) : ∑ v : Fin (2 ^ r), walsh r i v * walsh r i v = (2 ^ r : ℝ) := by
  simp only [walsh_eq, W_sq]; simp


/-- Orthogonality for payload indices `i, j : Fin m` (both `< n = 2^r`). -/
lemma orth_fin (m : ℕ) (i j : Fin m) :
    ∑ v : Addr m, walsh (rr m) i v * walsh (rr m) j v = if i = j then (nn m : ℝ) else 0 := by
  have hm : m ≤ 2 ^ rr m := Nat.le_pow_clog (by norm_num) m
  split_ifs with h
  · subst h; rw [norm_sq]; simp
  · exact orth _ _ _ (by omega) (by omega) (fun e => h (Fin.ext e))

/-- Bessel: `Σ_i (c_iᵀa)² ≤ n Σ_v a_v²`. -/
lemma bessel (m : ℕ) (a : Addr m → ℝ) :
    ∑ i : Fin m, (∑ v : Addr m, walsh (rr m) i v * a v) ^ 2 ≤ (nn m : ℝ) * ∑ v : Addr m, a v ^ 2 := by
  set n : ℝ := (nn m : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; positivity
  set s : Fin m → ℝ := fun i => ∑ v : Addr m, walsh (rr m) i v * a v with hs
  have hquad : ∑ v : Addr m, (∑ i : Fin m, s i * walsh (rr m) i v) ^ 2 = n * ∑ i : Fin m, s i ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i : Fin m, ∑ v : Addr m, ∑ j : Fin m, s i * walsh (rr m) i v * (s j * walsh (rr m) j v)
        = n * (s i * s i) := by
      intro i
      rw [Finset.sum_comm]
      have : ∀ j : Fin m, ∑ v : Addr m, s i * walsh (rr m) i v * (s j * walsh (rr m) j v)
          = s i * s j * (if i = j then n else 0) := by
        intro j; rw [← orth_fin, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; ring
      simp_rw [this]
      simp [Finset.sum_ite_eq]; ring
    simp_rw [this, ← Finset.mul_sum]
  have hcross : ∑ v : Addr m, a v * (∑ i : Fin m, s i * walsh (rr m) i v) = ∑ i : Fin m, s i ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [sq, hs, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _; ring
  have h0 : 0 ≤ ∑ v : Addr m, (n * a v - ∑ i : Fin m, s i * walsh (rr m) i v) ^ 2 :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hexp : ∑ v : Addr m, (n * a v - ∑ i : Fin m, s i * walsh (rr m) i v) ^ 2
      = n ^ 2 * ∑ v : Addr m, a v ^ 2 - 2 * n * ∑ v : Addr m, a v * (∑ i : Fin m, s i * walsh (rr m) i v)
        + ∑ v : Addr m, (∑ i : Fin m, s i * walsh (rr m) i v) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  rw [hexp, hcross, hquad] at h0
  have : n * ∑ i : Fin m, s i ^ 2 ≤ n * (n * ∑ v : Addr m, a v ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this hnpos

lemma sum_b_sq (m : ℕ) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    ∑ i : Fin m, bScore m i θ ^ 2 ≤ 1 / 4 := by
  have hnpos : (0 : ℝ) < (nn m : ℝ) := by positivity
  have hb := bessel m (fun v => θ (Sum.inl v))
  have ha : ∑ v : Addr m, θ (Sum.inl v) ^ 2 ≤ (nn m : ℝ) := by
    calc ∑ v : Addr m, θ (Sum.inl v) ^ 2 ≤ ∑ _v : Addr m, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro v _
          have := hθ.1 v
          rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨this.1, this.2⟩
      _ = (nn m : ℝ) := by simp
  unfold bScore
  simp_rw [div_pow, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma fold_eq_of_low {ι : Type*} [DecidableEq ι] (J K : Finset ι) (hJK : J ⊆ K) (c : ℝ) (f : ι → ℝ)
    (hlow : ∀ i ∈ K, i ∉ J → f i ≤ c) : J.fold max c f = K.fold max c f := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun x hx => ?_⟩
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨x, hJK hx, le_rfl⟩)
  · rw [Finset.fold_max_le]
    have hc : c ≤ J.fold max c f := (Finset.le_fold_max _).mpr (Or.inl le_rfl)
    refine ⟨hc, fun x hx => ?_⟩
    by_cases hxJ : x ∈ J
    · exact (Finset.le_fold_max _).mpr (Or.inr ⟨x, hxJ, le_rfl⟩)
    · exact (hlow x hx hxJ).trans hc

end Sol_DQ_candidate_event

open Finset in
open DeepQOperator in
theorem DQCE_sol (m : ℕ) (hm : 2 ≤ m) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m)
    (bt : Fin m → ℝ) (hbt : ∀ i, |bt i - bScore m i θ| ≤ 1 / 16) :
    (∀ i, 3 / 16 < bScore m i θ → i ∈ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)) ∧
    (∀ i ∈ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i), 1 / 16 ≤ bScore m i θ) ∧
    ((univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)).card : ℝ) / 256 ≤
      ∑ i ∈ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i), bScore m i θ ^ 2 ∧
    ∑ i ∈ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i), bScore m i θ ^ 2 ≤ 1 / 4 ∧
    (univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)).card ≤ 64 ∧
    (∀ i, i ∉ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i) → bScore m i θ < 3 / 16) ∧
    rowAOn m (univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)) θ = rowA m θ ∧
    rowBOn m (univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)) θ = rowB m θ := by
  set J := univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i) with hJ
  have hb : ∀ i, bt i - 1 / 16 ≤ bScore m i θ ∧ bScore m i θ ≤ bt i + 1 / 16 := by
    intro i; have := abs_le.mp (hbt i); constructor <;> linarith [this.1, this.2]
  have h1 : ∀ i, 3 / 16 < bScore m i θ → i ∈ J := by
    intro i hi; rw [hJ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by linarith [hb i]⟩
  have h2 : ∀ i ∈ J, 1 / 16 ≤ bScore m i θ := by
    intro i hi; rw [hJ, Finset.mem_filter] at hi; linarith [hb i, hi.2]
  have h3 : (J.card : ℝ) / 256 ≤ ∑ i ∈ J, bScore m i θ ^ 2 := by
    have : ∑ _i ∈ J, (1 / 256 : ℝ) ≤ ∑ i ∈ J, bScore m i θ ^ 2 := by
      apply Finset.sum_le_sum; intro i hi
      have := h2 i hi; nlinarith
    simpa [div_eq_mul_inv] using this
  have h4 : ∑ i ∈ J, bScore m i θ ^ 2 ≤ 1 / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun i _ _ => sq_nonneg _)).trans
      (Sol_DQ_candidate_event.sum_b_sq m θ hθ)
  have h5 : J.card ≤ 64 := by
    have : (J.card : ℝ) ≤ 64 := by linarith
    exact_mod_cast this
  have h6 : ∀ i, i ∉ J → bScore m i θ < 3 / 16 := by
    intro i hi
    rw [hJ, Finset.mem_filter, not_and] at hi
    have := hi (Finset.mem_univ _); push Not at this; linarith [hb i]
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · unfold rowA rowAOn
    apply Sol_DQ_candidate_event.fold_eq_of_low _ _ (Finset.subset_univ _)
    intro i _ hi
    have := h6 i hi
    have hz := (hθ.2 i).2
    linarith
  · unfold rowB rowBOn
    apply Sol_DQ_candidate_event.fold_eq_of_low _ _ (Finset.subset_univ _)
    intro i _ hi
    have := h6 i hi
    linarith


open Finset

namespace Sol_DQ_eq_48
open DeepQOperator

lemma fold_lip {ι : Type*} [DecidableEq ι] (J : Finset ι) (c δ : ℝ) (hδ : 0 ≤ δ) (f g : ι → ℝ)
    (h : ∀ i ∈ J, |f i - g i| ≤ δ) : |J.fold max c f - J.fold max c g| ≤ δ := by
  induction J using Finset.induction_on with
  | empty => simp [hδ]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha]
    refine le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self _ _)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma q_err (d : ℕ) (hd : 1 ≤ d) (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |qRound d x - x| ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
  set y : ℝ := (2 : ℝ) ^ (d - 1) * (x + 1) with hy
  have h2d : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (d - 1) := by positivity
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hyt : y ≤ 2 ^ (d - 1) * 2 := by rw [hy]; nlinarith
  have hfl0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
  have hcast : ((Int.toNat ⌊y⌋ : ℕ) : ℝ) = (⌊y⌋ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
  -- j ≤ y ≤ j + 1
  have hj : ((jEnc d x : ℕ) : ℝ) ≤ y ∧ y ≤ (jEnc d x : ℝ) + 1 := by
    unfold jEnc
    rw [← hy]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rcases le_total (2 ^ d - 1) (Int.toNat ⌊y⌋) with hle | hle
    · rw [min_eq_left hle]
      have : ((2 ^ d - 1 : ℕ) : ℝ) = 2 ^ d - 1 := by
        rw [Nat.cast_sub h1]; simp
      rw [this]
      have hle' : ((2 ^ d - 1 : ℕ) : ℝ) ≤ (Int.toNat ⌊y⌋ : ℝ) := by exact_mod_cast hle
      rw [this, hcast] at hle'
      constructor
      · linarith [Int.floor_le y]
      · linarith
    · rw [min_eq_right hle, hcast]
      exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
  unfold qRound recon
  have key : -1 + (2 * (jEnc d x : ℝ) + 1) / 2 ^ d - x
      = ((jEnc d x : ℝ) + 1 / 2 - y) / 2 ^ (d - 1) := by
    rw [hy, h2d]; field_simp; ring
  rw [key, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, zpow_neg, zpow_natCast, h2d]
  rw [abs_le]
  have : (2 * 2 ^ (d - 1) : ℝ)⁻¹ * 2 ^ (d - 1) = 1 / 2 := by field_simp
  rw [this]
  constructor <;> linarith [hj.1, hj.2]

lemma walsh_abs (r i : ℕ) (v : Fin (2 ^ r)) : |walsh r i v| = 1 := by
  unfold walsh; simp

lemma bScore_abs (m : ℕ) (i : Fin m) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    |bScore m i θ| ≤ 1 / 2 := by
  unfold bScore
  have hn : (0 : ℝ) < (nn m : ℝ) := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (nn m : ℝ)), div_le_iff₀ (by positivity)]
  calc |∑ v : Addr m, walsh (rr m) i v * θ (Sum.inl v)|
      ≤ ∑ v : Addr m, |walsh (rr m) i v * θ (Sum.inl v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Addr m, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro v _
        rw [abs_mul, walsh_abs, one_mul, abs_le]
        exact ⟨(hθ.1 v).1, (hθ.1 v).2⟩
    _ = 1 / 2 * (2 * (nn m : ℝ)) := by simp

end Sol_DQ_eq_48

open Finset in
open DeepQOperator in
theorem DQ48_sol (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) (v : ℕ) (hv : 1 ≤ v) (J : Finset (Fin m))
    (hA : rowAOn m J θ = rowA m θ) (hB : rowBOn m J θ = rowB m θ) :
    |J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) -
        rowA m θ| ≤ (1 + 1 / 16) * (2 : ℝ) ^ (-(v : ℤ)) ∧
    |J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) - rowB m θ| ≤ (2 : ℝ) ^ (-(v : ℤ)) ∧
    |γ * (J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) -
          J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) - 1 / 32) - contrast m γ θ| ≤
      (33 / 16) * γ * (2 : ℝ) ^ (-(v : ℤ)) ∧
    (∀ ε : ℝ, 0 < ε → ⌈Real.logb 2 (8 * γ / ε)⌉ ≤ (v : ℤ) →
      (33 / 16) * γ * (2 : ℝ) ^ (-(v : ℤ)) ≤ 33 * ε / 128) ∧
    (∀ (θ' : Coord m → ℝ) (gt : ℝ), loss m γ (decide (0 ≤ gt)) θ' ≤ |contrast m γ θ' - gt|) := by
  have he : (0 : ℝ) ≤ (2 : ℝ) ^ (-(v : ℤ)) := by positivity
  have hb : ∀ i, |qRound v (bScore m i θ) - bScore m i θ| ≤ (2 : ℝ) ^ (-(v : ℤ)) := by
    intro i
    have := Sol_DQ_eq_48.bScore_abs m i θ hθ
    rw [abs_le] at this
    exact Sol_DQ_eq_48.q_err v hv _ (by linarith) (by linarith)
  have hz : ∀ i, |qRound v (θ (Sum.inr i)) - θ (Sum.inr i)| ≤ (2 : ℝ) ^ (-(v : ℤ)) := by
    intro i
    exact Sol_DQ_eq_48.q_err v hv _ (by linarith [(hθ.2 i).1]) (hθ.2 i).2
  have h1 : |J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) -
        rowA m θ| ≤ (1 + 1 / 16) * (2 : ℝ) ^ (-(v : ℤ)) := by
    rw [← hA]; unfold rowAOn
    apply Sol_DQ_eq_48.fold_lip _ _ _ (by positivity)
    intro i _
    have e : qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16 - (bScore m i θ + θ (Sum.inr i) / 16)
      = (qRound v (bScore m i θ) - bScore m i θ) + (qRound v (θ (Sum.inr i)) - θ (Sum.inr i)) / 16 := by ring
    rw [e]
    calc _ ≤ |qRound v (bScore m i θ) - bScore m i θ| + |(qRound v (θ (Sum.inr i)) - θ (Sum.inr i)) / 16| :=
          abs_add_le _ _
      _ ≤ _ := by
          rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16)]
          linarith [hb i, hz i]
  have h2 : |J.fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) - rowB m θ| ≤ (2 : ℝ) ^ (-(v : ℤ)) := by
    rw [← hB]; unfold rowBOn
    exact Sol_DQ_eq_48.fold_lip _ _ _ he _ _ (fun i _ => hb i)
  have hc : ∀ θ', contrast m γ θ' = γ * (rowA m θ' - rowB m θ' - 1 / 32) := by
    intro θ'
    simp [contrast, tPlus, tMinus, bellmanScore, rows, Fin.sum_univ_three]; ring
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [hc, ← mul_sub, abs_mul, abs_of_pos hγ0]
    have e : ∀ a b c d : ℝ, a - b - 1 / 32 - (c - d - 1 / 32) = (a - c) - (b - d) := by intros; ring
    rw [e]
    have := abs_sub _ _ |>.trans (add_le_add h1 h2)
    calc γ * |_| ≤ γ * ((1 + 1 / 16) * (2 : ℝ) ^ (-(v : ℤ)) + (2 : ℝ) ^ (-(v : ℤ))) :=
          mul_le_mul_of_nonneg_left this hγ0.le
      _ = _ := by ring
  · intro ε hε hv'
    have hpos : 0 < 8 * γ / ε := by positivity
    have hlog : Real.logb 2 (8 * γ / ε) ≤ (v : ℝ) := by
      have := (Int.le_ceil (Real.logb 2 (8 * γ / ε))).trans (by exact_mod_cast hv' : ((⌈Real.logb 2 (8 * γ / ε)⌉ : ℤ) : ℝ) ≤ ((v : ℤ) : ℝ))
      simpa using this
    have h8 : 8 * γ / ε ≤ (2 : ℝ) ^ v := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hpos] at hlog
      simpa using hlog
    have hp : (0 : ℝ) < 2 ^ v := by positivity
    rw [zpow_neg, zpow_natCast]
    rw [div_le_iff₀ hε] at h8
    have : γ * ((2 : ℝ) ^ v)⁻¹ ≤ ε / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hp]; linarith
    nlinarith
  · intro θ' gt
    unfold loss actScore
    have hc' := hc θ'
    unfold contrast at hc' ⊢
    by_cases h : 0 ≤ gt
    · simp only [h, decide_true, if_true]
      rcases le_total (tPlus m γ θ') (tMinus m γ θ') with h' | h'
      · rw [max_eq_right h']; exact le_trans (by linarith) (neg_le_abs _)
      · rw [max_eq_left h']; simp
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rcases le_total (tPlus m γ θ') (tMinus m γ θ') with h' | h'
      · rw [max_eq_right h']; simp
      · rw [max_eq_left h']; exact le_trans (by linarith) (le_abs_self _)


open Finset

namespace Sol_DQ_floor_facts
open DeepQOperator

lemma walsh_abs (r i : ℕ) (v : Fin (2 ^ r)) : |walsh r i v| = 1 := by
  unfold walsh; simp

lemma fold_eq {ι : Type*} [DecidableEq ι] (s t : Finset ι) (b : ℝ) (f : ι → ℝ) (hst : s ⊆ t)
    (h : ∀ x ∈ t, x ∉ s → f x ≤ b) : s.fold max b f = t.fold max b f := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun x hx => ?_⟩
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨x, hst hx, le_rfl⟩)
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun x hx => ?_⟩
    by_cases hxs : x ∈ s
    · exact (Finset.le_fold_max _).mpr (Or.inr ⟨x, hxs, le_rfl⟩)
    · exact (Finset.le_fold_max _).mpr (Or.inl (h x hx hxs))

lemma floor_le_fold {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) : b ≤ s.fold max b f :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

lemma f_le_fold {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) (x : ι) (hx : x ∈ s) :
    f x ≤ s.fold max b f :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨x, hx, le_rfl⟩)

lemma b_bound (m : ℕ) (i : Fin m) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    |bScore m i θ| ≤ 1 / 2 := by
  have hN : (0 : ℝ) < (nn m : ℝ) := by positivity
  unfold bScore
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (nn m : ℝ)), div_le_iff₀ (by positivity)]
  calc |∑ v : Addr m, walsh (rr m) i v * θ (Sum.inl v)|
      ≤ ∑ v : Addr m, |walsh (rr m) i v * θ (Sum.inl v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Addr m, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro v _
        rw [abs_mul, walsh_abs, one_mul, abs_le]
        exact ⟨(hθ.1 v).1, (hθ.1 v).2⟩
    _ = 1 / 2 * (2 * (nn m : ℝ)) := by simp

lemma coef (m : ℕ) (i : Fin m) : ∑ c : Coord m, |(siteB m i).1 c| = 1 / 2 := by
  have hN : (0 : ℝ) < (nn m : ℝ) := by positivity
  rw [Fintype.sum_sum_type]
  simp only [siteB, Sum.elim_inl, Sum.elim_inr, abs_zero, Finset.sum_const_zero, add_zero,
    abs_div, walsh_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * (nn m : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp


end Sol_DQ_floor_facts

open Finset in
open DeepQOperator Sol_DQ_floor_facts in
theorem DQFF_sol (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    (∀ i : Fin m, bScore m i θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
      ∑ c : Coord m, |(siteB m i).1 c| = 1 / 2) ∧
    0 ≤ rowA m θ - rowB m θ ∧ rowA m θ - rowB m θ ≤ 1 / 16 ∧
    |contrast m γ θ| ≤ γ / 32 ∧
    (∀ i : Fin m, bScore m i θ ≤ 3 / 16 → bScore m i θ + θ (Sum.inr i) / 16 ≤ 1 / 4) ∧
    (∀ J : Finset (Fin m), (∀ i, 3 / 16 < bScore m i θ → i ∈ J) →
      rowAOn m J θ = rowA m θ ∧ rowBOn m J θ = rowB m θ) := by

  have hz : ∀ i : Fin m, 0 ≤ θ (Sum.inr i) ∧ θ (Sum.inr i) ≤ 1 := fun i => hθ.2 i
  have hBA : rowB m θ ≤ rowA m θ := by
    unfold rowA rowB rowAOn rowBOn
    rw [Finset.fold_max_le]
    refine ⟨floor_le_fold _ _ _, fun i hi => le_trans ?_ (f_le_fold _ _ _ i hi)⟩
    linarith [(hz i).1]
  have hAB : rowA m θ ≤ rowB m θ + 1 / 16 := by
    unfold rowA rowB rowAOn rowBOn
    rw [Finset.fold_max_le]
    have h0 := floor_le_fold (Finset.univ : Finset (Fin m)) (1 / 4 : ℝ) (fun i => bScore m i θ)
    refine ⟨by linarith, fun i hi => ?_⟩
    have := f_le_fold (Finset.univ : Finset (Fin m)) (1 / 4 : ℝ) (fun i => bScore m i θ) i hi

    linarith [(hz i).2]
  have hcon : contrast m γ θ = γ * (rowA m θ - rowB m θ) - γ / 32 := by
    simp [contrast, tPlus, tMinus, bellmanScore, rows, Fin.sum_univ_three]; ring
  refine ⟨fun i => ⟨by have := abs_le.mp (b_bound m i θ hθ); constructor <;> linarith [this.1, this.2], coef m i⟩, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hcon, abs_le]
    constructor <;> nlinarith
  · intro i hi; linarith [(hz i).2]
  · intro J hJ
    have hout : ∀ i, i ∉ J → bScore m i θ ≤ 3 / 16 := fun i hi => by
      by_contra h; exact hi (hJ i (lt_of_not_ge h))
    constructor
    · apply fold_eq _ _ _ _ (Finset.subset_univ J)
      intro x _ hx; have := hout x hx; linarith [(hz x).2]
    · apply fold_eq _ _ _ _ (Finset.subset_univ J)
      intro x _ hx; have := hout x hx; linarith


open MeasureTheory

namespace Sol_DQ_eq_49
open DeepQOperator

section generic
variable {ι : Type} [Fintype ι] {Ω : Type*}

lemma run_stop (P : ReplyProtocol ι Ω) (θ : ι → ℝ) (ω : Ω) (F : List ℕ)
    (hs : P.ask ω F = false) : ∀ k, P.runFrom θ ω k F = F := by
  intro k; cases k <;> simp [ReplyProtocol.runFrom, hs]

lemma run_take (P : ReplyProtocol ι Ω) (θ : ι → ℝ) (ω : Ω) (F : List ℕ)
    (hF : ∀ j (hj : j < F.length), P.ask ω (F.take j) = true ∧ P.reply ω (F.take j) θ = F[j]) :
    ∀ n a, a + n ≤ F.length → P.runFrom θ ω n (F.take a) = F.take (a + n) := by
  intro n
  induction n with
  | zero => intro a _; simp [ReplyProtocol.runFrom]
  | succ n ih =>
    intro a ha
    have hlt : a < F.length := by omega
    obtain ⟨h1, h2⟩ := hF a hlt
    simp only [ReplyProtocol.runFrom, h1, if_true, h2]
    rw [List.take_concat_get', ih (a + 1) (by omega)]
    congr 1; omega

lemma run_comp (P : ReplyProtocol ι Ω) (θ : ι → ℝ) (ω : Ω) :
    ∀ a b h, P.runFrom θ ω (a + b) h = P.runFrom θ ω b (P.runFrom θ ω a h) := by
  intro a
  induction a with
  | zero => intro b h; simp [ReplyProtocol.runFrom]
  | succ a ih =>
    intro b h
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [ReplyProtocol.runFrom]
    split_ifs with hh
    · exact ih b _
    · exact (run_stop P θ ω h (by simpa using hh) b).symm

lemma run_full (P : ReplyProtocol ι Ω) (θ : ι → ℝ) (ω : Ω) (F : List ℕ)
    (hF : ∀ j (hj : j < F.length), P.ask ω (F.take j) = true ∧ P.reply ω (F.take j) θ = F[j])
    (hs : P.ask ω F = false) : ∀ k, P.runFrom θ ω k [] = F.take k := by
  intro k
  by_cases hk : k ≤ F.length
  · simpa using run_take P θ ω F hF k 0 (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, k = F.length + d := ⟨k - F.length, by omega⟩
    rw [run_comp]
    have := run_take P θ ω F hF F.length 0 (by omega)
    simp only [List.take_zero, zero_add, List.take_length] at this
    rw [this, run_stop P θ ω F hs, List.take_of_length_le (by omega)]

lemma pathCost_take (P : ReplyProtocol ι Ω) (ω : Ω) (F : List ℕ) (k : ℕ) :
    P.pathCost ω (F.take k) ≤ P.pathCost ω F := by
  unfold ReplyProtocol.pathCost
  rw [List.length_take]
  have : ∀ j ∈ Finset.range (min k F.length), P.len ω ((F.take k).take j) = P.len ω (F.take j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [List.take_take]; congr 2; omega
  rw [Finset.sum_congr rfl this]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (min_le_right _ _))

end generic

lemma eval_siteB (m : ℕ) (i : Fin m) (θ : Coord m → ℝ) :
    ∑ c, (siteB m i).1 c * θ c + (siteB m i).2 = bScore m i θ := by
  simp only [siteB, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, bScore, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => by ring

lemma eval_siteC (m : ℕ) (c : Coord m) (θ : Coord m → ℝ) :
    ∑ c', (siteC m c).1 c' * θ c' + (siteC m c).2 = θ c := by
  simp [siteC]

lemma ceil_le_v (γ ε : ℝ) : ⌈Real.logb 2 (8 * γ / ε)⌉ ≤ ((vParam γ ε : ℕ) : ℤ) := by
  rw [Int.ceil_le]
  have h1 := Nat.le_ceil (Real.logb 2 (8 * γ / ε))
  have h2 : (⌈Real.logb 2 (8 * γ / ε)⌉₊ : ℝ) ≤ (vParam γ ε : ℝ) := by
    exact_mod_cast le_max_right _ _
  push_cast; linarith

lemma loss_le_contrast (m : ℕ) (γ : ℝ) (a : Bool) (θ : Coord m → ℝ) :
    loss m γ a θ ≤ |contrast m γ θ| := by
  unfold loss actScore contrast
  cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    rcases le_total (tPlus m γ θ) (tMinus m γ θ) with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]; exact le_trans (by linarith) (le_abs_self _)
  · rw [max_eq_right h]; exact le_trans (by linarith) (neg_le_abs _)
  · rw [max_eq_left h]; simp

lemma loss_le_gamma (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (a : Bool)
    (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) : loss m γ a θ ≤ γ / 32 :=
  (loss_le_contrast m γ a θ).trans (DQFF_sol m hm γ hγ0 hγ1 θ hθ).2.2.2.1

lemma loss_good (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε)
    (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) (J : Finset (Fin m))
    (hA : rowAOn m J θ = rowA m θ) (hB : rowBOn m J θ = rowB m θ) :
    loss m γ (decide (0 ≤ γ *
      (J.fold max (1 / 4 : ℝ) (fun i => qRound (vParam γ ε) (bScore m i θ) +
          qRound (vParam γ ε) (θ (Sum.inr i)) / 16) -
        J.fold max (1 / 4 : ℝ) (fun i => qRound (vParam γ ε) (bScore m i θ)) - 1 / 32))) θ ≤
      33 * ε / 128 := by
  have H := DQ48_sol m hm γ hγ0 hγ1 θ hθ (vParam γ ε) (one_le_vParam γ ε) J hA hB
  refine (H.2.2.2.2 θ _).trans ?_
  rw [abs_sub_comm]
  exact H.2.2.1.trans (H.2.2.2.1 ε hε (ceil_le_v γ ε))

/-! ## The direct protocol -/

noncomputable def fd (m : ℕ) (v : ℕ) (θ : Coord m → ℝ) (j : Fin (2 * m)) : ℕ :=
  if (j : ℕ) % 2 = 0 then jEnc v (bScore m ⟨j / 2, by omega⟩ θ)
  else jEnc v (θ (Sum.inr ⟨j / 2, by omega⟩))

noncomputable def Fd (m : ℕ) (v : ℕ) (θ : Coord m → ℝ) : List ℕ := List.ofFn (fd m v θ)

lemma Fd_hF (m : ℕ) (γ : ℝ) (v : ℕ) (hv : 1 ≤ v) (θ : Coord m → ℝ) (ω : Unit) :
    ∀ j (hj : j < (Fd m v θ).length), (directProtocolV m γ v hv).ask ω ((Fd m v θ).take j) = true ∧
      (directProtocolV m γ v hv).reply ω ((Fd m v θ).take j) θ = (Fd m v θ)[j] := by
  intro j hj
  simp only [Fd, List.length_ofFn] at hj
  have hl : ((Fd m v θ).take j).length = j := by simp [Fd]; omega
  refine ⟨by simp [directProtocolV, hl, hj], ?_⟩
  simp only [ReplyProtocol.reply, directProtocolV, Fd, List.getElem_ofFn, fd]
  rw [show (List.take j (List.ofFn (fd m v θ))) = (Fd m v θ).take j from rfl]
  unfold directQuery
  rw [hl, dif_pos (by omega)]
  split_ifs with h2
  · rw [eval_siteB]
  · rw [eval_siteC]

lemma Fd_stop (m : ℕ) (γ : ℝ) (v : ℕ) (hv : 1 ≤ v) (θ : Coord m → ℝ) (ω : Unit) :
    (directProtocolV m γ v hv).ask ω (Fd m v θ) = false := by
  simp [directProtocolV, Fd]

lemma Fd_getD (m : ℕ) (v : ℕ) (θ : Coord m → ℝ) (i : Fin m) :
    (Fd m v θ).getD (2 * (i : ℕ)) 0 = jEnc v (bScore m i θ) ∧
    (Fd m v θ).getD (2 * (i : ℕ) + 1) 0 = jEnc v (θ (Sum.inr i)) := by
  have h1 : 2 * (i : ℕ) < (Fd m v θ).length := by simp only [Fd, List.length_ofFn]; omega
  have h2 : 2 * (i : ℕ) + 1 < (Fd m v θ).length := by simp only [Fd, List.length_ofFn]; omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  simp only [Fd, List.getElem_ofFn, fd]
  constructor
  · rw [if_pos (by omega)]
    have : (⟨2 * (i : ℕ) / 2, by omega⟩ : Fin m) = i := Fin.ext (by simp only; omega)
    rw [this]
  · rw [if_neg (by omega)]
    have : (⟨(2 * (i : ℕ) + 1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by simp only; omega)
    rw [this]


lemma jEnc_meas (d : ℕ) : Measurable (jEnc d) := by
  unfold jEnc
  exact (measurable_of_countable (fun z : ℤ => min (2 ^ d - 1) z.toNat)).comp
    (Int.measurable_floor.comp (measurable_const.mul (measurable_id.add_const 1)))

lemma mem_dict_B (m : ℕ) (i : Fin m) : siteB m i ∈ rawDictionary m :=
  Or.inl (Or.inr ⟨i, rfl⟩)

lemma mem_dict_C (m : ℕ) (c : Coord m) : siteC m c ∈ rawDictionary m := Or.inr ⟨c, rfl⟩

lemma mem_dict_const (m : ℕ) : constSite m ∈ rawDictionary m := Or.inl (Or.inl (Or.inl rfl))

theorem direct_part (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ε : ℝ)
    (hε : 0 < ε) :
    IsRaw (directProtocol m γ ε) ∧ (directProtocol m γ ε).IsFixed ∧
      UsesUniformQuantizers (directProtocol m γ ε) ∧ (directProtocol m γ ε).IsMeasurable ∧
      (directProtocol m γ ε).HardBudgetOn (Pcb m) (2 * m * vParam γ ε) ∧
      ∀ θ ∈ Pcb m, ∀ ω : Unit,
        loss m γ ((directProtocol m γ ε).decision (2 * m * vParam γ ε) θ ω) θ ≤ 33 * ε / 128 := by
  set v := vParam γ ε with hvdef
  have hv : 1 ≤ v := one_le_vParam γ ε
  have hP : directProtocol m γ ε = directProtocolV m γ v hv := rfl
  rw [hP]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω h _
    show directQuery m h ∈ rawDictionary m
    unfold directQuery
    split_ifs
    · exact mem_dict_B m _
    · exact mem_dict_C m _
    · exact mem_dict_const m
  · intro ω h h' hl
    simp only [directProtocolV, hl, true_and, and_true]
    unfold directQuery
    simp only [hl]
    exact ⟨trivial, trivial⟩
  · intro ω h _ x; rfl
  · intro h
    refine ⟨measurable_of_countable _, measurable_of_countable _, measurable_of_countable _,
      measurable_of_countable _, (jEnc_meas v).comp measurable_snd, measurable_of_countable _⟩
  · intro θ _ ω k
    rw [run_full _ θ ω (Fd m v θ) (Fd_hF m γ v hv θ ω) (Fd_stop m γ v hv θ ω) k]
    refine (pathCost_take _ ω _ k).trans (le_of_eq ?_)
    simp [ReplyProtocol.pathCost, directProtocolV, Fd]
  · intro θ hθ ω
    have hT : (directProtocolV m γ v hv).transcript (2 * m * v) θ ω = Fd m v θ := by
      unfold ReplyProtocol.transcript
      rw [run_full _ θ ω (Fd m v θ) (Fd_hF m γ v hv θ ω) (Fd_stop m γ v hv θ ω),
        List.take_of_length_le]
      simp only [Fd, List.length_ofFn]
      nlinarith
    unfold ReplyProtocol.decision
    rw [hT]
    simp only [directProtocolV, directDecide]
    have e1 : (Finset.univ : Finset (Fin m)).fold max (1 / 4 : ℝ)
        (fun i : Fin m => recon v ((Fd m v θ).getD (2 * (i : ℕ)) 0) +
          recon v ((Fd m v θ).getD (2 * (i : ℕ) + 1) 0) / 16) =
        (Finset.univ : Finset (Fin m)).fold max (1 / 4 : ℝ)
          (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) :=
      Finset.fold_congr (fun i _ => by rw [(Fd_getD m v θ i).1, (Fd_getD m v θ i).2]; rfl)
    have e2 : (Finset.univ : Finset (Fin m)).fold max (1 / 4 : ℝ)
        (fun i : Fin m => recon v ((Fd m v θ).getD (2 * (i : ℕ)) 0)) =
        (Finset.univ : Finset (Fin m)).fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) :=
      Finset.fold_congr (fun i _ => by rw [(Fd_getD m v θ i).1]; rfl)
    rw [e1, e2]
    exact loss_good m hm γ hγ0 hγ1 ε hε θ hθ Finset.univ rfl rfl

/-! ## The sampling protocol -/

lemma getD_take (l : List ℕ) (j i : ℕ) (h : i < j) : (l.take j).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]

lemma sampleAt_eq {m R : ℕ} (ω : Fin R → Fin sampleSize → Addr m) (t : Fin R) (k : Fin sampleSize) :
    sampleAt ω ((t : ℕ) * sampleSize + k) = ω t k := by
  have h1 : ((t : ℕ) * sampleSize + k) / sampleSize = t := by
    have := k.2; simp only [sampleSize] at *; omega
  have h2 : ((t : ℕ) * sampleSize + k) % sampleSize = k := by
    have := k.2; simp only [sampleSize] at *; omega
  unfold sampleAt
  rw [dif_pos (by rw [h1]; exact t.2)]
  congr 1 <;> ext <;> simp [h1, h2]

lemma idx_lt {R : ℕ} (t : Fin R) (k : Fin sampleSize) :
    (t : ℕ) * sampleSize + k < sampleSize * R := by
  have := k.2; have := t.2; simp only [sampleSize] at *; nlinarith

lemma cand_dep {m R : ℕ} (ω : Fin R → Fin sampleSize → Addr m) (h h' : List ℕ)
    (hh : ∀ i < sampleSize * R, h.getD i 0 = h'.getD i 0) :
    candidates ω h = candidates ω h' ∧ candList ω h = candList ω h' := by
  have hs : stageOneEstimate ω h = stageOneEstimate ω h' := by
    funext i
    unfold stageOneEstimate
    have e : (fun t : Fin R => stageOneMean ω h t i) = (fun t => stageOneMean ω h' t i) := by
      funext t; unfold stageOneMean
      rw [Finset.sum_congr rfl fun k _ => by rw [hh _ (idx_lt t k)]]
    rw [e]
  unfold candList candidates
  rw [hs]; exact ⟨rfl, rfl⟩

section sampling
variable (m R v : ℕ) (θ : Coord m → ℝ) (ω : Fin R → Fin sampleSize → Addr m)

noncomputable def s1 : List ℕ :=
  List.ofFn (fun j : Fin (sampleSize * R) => jEnc 5 (θ (Sum.inl (sampleAt ω j))))

noncomputable def J0 : Finset (Fin m) := candidates ω (s1 m R θ ω)

noncomputable def L0 : List (Fin m) := candList ω (s1 m R θ ω)

noncomputable def c0 : ℕ := if (J0 m R θ ω).card ≤ 64 then (J0 m R θ ω).card else 0

noncomputable def g0 (q : ℕ) : ℕ :=
  match (L0 m R θ ω)[q / 2]? with
  | some i => if q % 2 = 0 then jEnc v (bScore m i θ) else jEnc v (θ (Sum.inr i))
  | none => 0

noncomputable def f0 (j : ℕ) : ℕ :=
  if j < sampleSize * R then jEnc 5 (θ (Sum.inl (sampleAt ω j)))
  else g0 m R v θ ω (j - sampleSize * R)

noncomputable def F0 : List ℕ :=
  List.ofFn (fun j : Fin (sampleSize * R + 2 * c0 m R θ ω) => f0 m R v θ ω j)

lemma F0_length : (F0 m R v θ ω).length = sampleSize * R + 2 * c0 m R θ ω := by simp [F0]

lemma F0_getD (j : ℕ) (hj : j < sampleSize * R + 2 * c0 m R θ ω) :
    (F0 m R v θ ω).getD j 0 = f0 m R v θ ω j := by
  rw [List.getD_eq_getElem _ _ (by rw [F0_length]; exact hj)]
  simp [F0]

lemma s1_getD (i : ℕ) (hi : i < sampleSize * R) :
    (s1 m R θ ω).getD i 0 = jEnc 5 (θ (Sum.inl (sampleAt ω i))) := by
  rw [List.getD_eq_getElem _ _ (by simp [s1]; exact hi)]
  simp [s1]

lemma cand_of_prefix (h : List ℕ)
    (hh : ∀ i < sampleSize * R, h.getD i 0 = jEnc 5 (θ (Sum.inl (sampleAt ω i)))) :
    candidates ω h = J0 m R θ ω ∧ candList ω h = L0 m R θ ω :=
  cand_dep ω h _ (fun i hi => by rw [hh i hi, s1_getD m R θ ω i hi])

lemma F0_prefix (j : ℕ) (hj : sampleSize * R ≤ j) :
    ∀ i < sampleSize * R, ((F0 m R v θ ω).take j).getD i 0 = jEnc 5 (θ (Sum.inl (sampleAt ω i))) := by
  intro i hi
  rw [getD_take _ _ _ (by omega), F0_getD _ _ _ _ _ _ (by omega), f0, if_pos hi]

lemma L0_length : (L0 m R θ ω).length = (J0 m R θ ω).card := by
  simp [L0, J0, candList]

lemma c0_le : c0 m R θ ω ≤ min m 64 := by
  unfold c0
  split_ifs with h
  · refine le_min ?_ h
    simpa using Finset.card_le_univ (J0 m R θ ω)
  · exact Nat.zero_le _

lemma F0_hF (γ : ℝ) (hv : 1 ≤ v) :
    ∀ j (hj : j < (F0 m R v θ ω).length),
      (samplingProtocolRV m γ R v hv).ask ω ((F0 m R v θ ω).take j) = true ∧
      (samplingProtocolRV m γ R v hv).reply ω ((F0 m R v θ ω).take j) θ = (F0 m R v θ ω)[j] := by
  intro j hj
  have hj' := hj
  rw [F0_length] at hj'
  have hl : ((F0 m R v θ ω).take j).length = j := by
    rw [List.length_take]; omega
  have hFj : (F0 m R v θ ω)[j] = f0 m R v θ ω j := by simp [F0]
  rw [hFj]
  by_cases hjN : j < sampleSize * R
  · refine ⟨by simp [samplingProtocolRV, hl, hjN], ?_⟩
    simp only [ReplyProtocol.reply, samplingProtocolRV, samplingQuery, samplingLen, hl,
      if_pos hjN, eval_siteC, f0]
  · have hc0 : 0 < c0 m R θ ω := by omega
    have hcard : (J0 m R θ ω).card ≤ 64 := by
      by_contra hh; unfold c0 at hc0; rw [if_neg hh] at hc0; exact lt_irrefl _ hc0
    have hceq : c0 m R θ ω = (J0 m R θ ω).card := by unfold c0; rw [if_pos hcard]
    obtain ⟨hJ, hL⟩ := cand_of_prefix m R θ ω _ (F0_prefix m R v θ ω j (by omega))
    refine ⟨by simp [samplingProtocolRV, hl, hJ, hcard]; omega, ?_⟩
    have hq : (j - sampleSize * R) / 2 < (L0 m R θ ω).length := by
      rw [L0_length]; omega
    simp only [ReplyProtocol.reply, samplingProtocolRV, samplingQuery, samplingLen, hl,
      if_neg hjN, hL, f0, g0, List.getElem?_eq_getElem hq]
    split_ifs
    · rw [eval_siteB]
    · rw [eval_siteC]

lemma F0_stop (γ : ℝ) (hv : 1 ≤ v) :
    (samplingProtocolRV m γ R v hv).ask ω (F0 m R v θ ω) = false := by
  obtain ⟨hJ, _⟩ := cand_of_prefix m R θ ω _ (fun i hi => by
    rw [F0_getD m R v θ ω i (by omega), f0, if_pos hi])
  simp only [samplingProtocolRV, F0_length, hJ, decide_eq_false_iff_not, not_or, not_and, not_lt]
  refine ⟨by omega, fun h => ?_⟩
  unfold c0; rw [if_pos h]

lemma F0_cost (γ : ℝ) (hv : 1 ≤ v) :
    (samplingProtocolRV m γ R v hv).pathCost ω (F0 m R v θ ω) ≤
      5120 * R + 2 * min m 64 * v := by
  unfold ReplyProtocol.pathCost
  rw [F0_length]
  have e : ∀ j ∈ Finset.range (sampleSize * R + 2 * c0 m R θ ω),
      (samplingProtocolRV m γ R v hv).len ω ((F0 m R v θ ω).take j) =
        if j < sampleSize * R then 5 else v := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [samplingProtocolRV, samplingLen, List.length_take, F0_length]
    rw [min_eq_left hj.le]
  rw [Finset.sum_congr rfl e, Finset.sum_range_add]
  have e1 : ∑ x ∈ Finset.range (sampleSize * R), (if x < sampleSize * R then 5 else v) =
      ∑ _x ∈ Finset.range (sampleSize * R), 5 :=
    Finset.sum_congr rfl fun x hx => by rw [if_pos (Finset.mem_range.mp hx)]
  have e2 : ∑ x ∈ Finset.range (2 * c0 m R θ ω),
      (if sampleSize * R + x < sampleSize * R then 5 else v) =
      ∑ _x ∈ Finset.range (2 * c0 m R θ ω), v :=
    Finset.sum_congr rfl fun x _ => by rw [if_neg (by omega)]
  rw [e1, e2]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have := c0_le m R θ ω
  have : 2 * c0 m R θ ω * v ≤ 2 * min m 64 * v := Nat.mul_le_mul_right _ (by omega)
  simp only [sampleSize]
  omega

lemma F0_decide (γ : ℝ) (hcard : (J0 m R θ ω).card ≤ 64) :
    samplingDecide m γ R v ω (F0 m R v θ ω) =
      decide (0 ≤ γ * ((J0 m R θ ω).fold max (1 / 4 : ℝ)
          (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) -
        (J0 m R θ ω).fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) - 1 / 32)) := by
  have hceq : c0 m R θ ω = (J0 m R θ ω).card := by unfold c0; rw [if_pos hcard]
  obtain ⟨hJ, hL⟩ := cand_of_prefix m R θ ω _ (fun i hi => by
    rw [F0_getD m R v θ ω i (by omega), f0, if_pos hi])
  have key : ∀ i ∈ J0 m R θ ω,
      (F0 m R v θ ω).getD (sampleSize * R + 2 * (L0 m R θ ω).idxOf i) 0 = jEnc v (bScore m i θ) ∧
      (F0 m R v θ ω).getD (sampleSize * R + 2 * (L0 m R θ ω).idxOf i + 1) 0 =
        jEnc v (θ (Sum.inr i)) := by
    intro i hi
    have hmem : i ∈ L0 m R θ ω := by simp [L0, candList, J0] at hi ⊢; exact hi
    have hp : (L0 m R θ ω).idxOf i < (L0 m R θ ω).length := List.idxOf_lt_length_of_mem hmem
    have hp' := hp; rw [L0_length] at hp'
    rw [F0_getD _ _ _ _ _ _ (by omega), F0_getD _ _ _ _ _ _ (by omega)]
    simp only [f0, if_neg (show ¬ (sampleSize * R + 2 * (L0 m R θ ω).idxOf i < sampleSize * R) by omega),
      if_neg (show ¬ (sampleSize * R + 2 * (L0 m R θ ω).idxOf i + 1 < sampleSize * R) by omega), g0]
    rw [show sampleSize * R + 2 * (L0 m R θ ω).idxOf i - sampleSize * R =
        2 * (L0 m R θ ω).idxOf i by omega,
      show sampleSize * R + 2 * (L0 m R θ ω).idxOf i + 1 - sampleSize * R =
        2 * (L0 m R θ ω).idxOf i + 1 by omega,
      show 2 * (L0 m R θ ω).idxOf i / 2 = (L0 m R θ ω).idxOf i by omega,
      show (2 * (L0 m R θ ω).idxOf i + 1) / 2 = (L0 m R θ ω).idxOf i by omega,
      List.getElem?_eq_getElem hp, List.getElem_idxOf]
    simp
  unfold samplingDecide
  rw [hJ, hL, if_neg (by omega)]
  dsimp only
  have e1 : (J0 m R θ ω).fold max (1 / 4 : ℝ)
      (fun i : Fin m => recon v ((F0 m R v θ ω).getD (sampleSize * R + 2 * (L0 m R θ ω).idxOf i) 0) +
        recon v ((F0 m R v θ ω).getD (sampleSize * R + 2 * (L0 m R θ ω).idxOf i + 1) 0) / 16) =
      (J0 m R θ ω).fold max (1 / 4 : ℝ)
        (fun i => qRound v (bScore m i θ) + qRound v (θ (Sum.inr i)) / 16) :=
    Finset.fold_congr (fun i hi => by rw [(key i hi).1, (key i hi).2]; rfl)
  have e2 : (J0 m R θ ω).fold max (1 / 4 : ℝ)
      (fun i : Fin m => recon v ((F0 m R v θ ω).getD (sampleSize * R + 2 * (L0 m R θ ω).idxOf i) 0)) =
      (J0 m R θ ω).fold max (1 / 4 : ℝ) (fun i => qRound v (bScore m i θ)) :=
    Finset.fold_congr (fun i hi => by rw [(key i hi).1]; rfl)
  rw [e1, e2]

end sampling

theorem sampling_struct (m : ℕ) (γ : ℝ) (R v : ℕ) (hv : 1 ≤ v) :
    IsRaw (samplingProtocolRV m γ R v hv) ∧ (samplingProtocolRV m γ R v hv).IsAtMostTwoStage ∧
      UsesUniformQuantizers (samplingProtocolRV m γ R v hv) ∧
      (samplingProtocolRV m γ R v hv).IsMeasurable ∧
      (samplingProtocolRV m γ R v hv).HardBudgetOn (Pcb m) (5120 * R + 2 * min m 64 * v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω h _
    show samplingQuery m R ω h ∈ rawDictionary m
    unfold samplingQuery
    split
    · exact mem_dict_C m _
    · split
      · split
        · exact mem_dict_B m _
        · exact mem_dict_C m _
      · exact mem_dict_const m
  · refine ⟨fun _ => sampleSize * R, fun ω h h' hl hk => ?_⟩
    rcases hk with hk | hk
    · have hk' : h'.length < sampleSize * R := hl ▸ hk
      simp [ReplyProtocol.SameField, samplingProtocolRV, samplingQuery, samplingLen, hk, hk', hl]
    · obtain ⟨hJ, hL⟩ := cand_dep ω h h' (fun i hi => by
        rw [← getD_take h (sampleSize * R) i hi, ← getD_take h' (sampleSize * R) i hi, hk])
      simp only [ReplyProtocol.SameField, samplingProtocolRV, samplingQuery, samplingLen, hl, hJ, hL]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · intro ω h _ x; rfl
  · intro h
    exact ⟨measurable_of_countable _, measurable_of_countable _, measurable_of_countable _,
      measurable_of_countable _, (jEnc_meas _).comp measurable_snd, measurable_of_countable _⟩
  · intro θ _ ω k
    rw [run_full _ θ ω _ (F0_hF m R v θ ω γ hv) (F0_stop m R v θ ω γ hv) k]
    exact (pathCost_take _ ω _ k).trans (F0_cost m R v θ ω γ hv)

lemma est_eq (m R : ℕ) (θ : Coord m → ℝ) (ω : Fin R → Fin sampleSize → Addr m) (i : Fin m) :
    stageOneEstimate ω (s1 m R θ ω) i =
      oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) := by
  unfold stageOneEstimate
  have e : (fun t : Fin R => stageOneMean ω (s1 m R θ ω) t i) =
      (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) := by
    funext t
    unfold stageOneMean sampleMean
    rw [Finset.sum_congr rfl fun k _ => by rw [s1_getD m R θ ω _ (idx_lt t k), sampleAt_eq]]
    rfl
  rw [e]

theorem sampling_loss (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ε : ℝ)
    (hε : 0 < ε) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    ∫⁻ ω, ENNReal.ofReal (loss m γ ((samplingProtocol m γ ε).decision
        (5120 * RParam m γ ε + 2 * min m 64 * vParam γ ε) θ ω) θ)
      ∂(samplingSeedLaw m (RParam m γ ε)) ≤ ENNReal.ofReal (97 * ε / 128) := by
  set R := RParam m γ ε with hRdef
  set v := vParam γ ε with hvdef
  have hv : 1 ≤ v := one_le_vParam γ ε
  set δ := deltaParam γ ε with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ 16 * ε / γ := min_le_right _ _
  set μ := samplingSeedLaw m R with hμ
  have hprob : IsProbabilityMeasure μ := by
    simp only [μ]; rw [Sol_DQ_eq_47.seed_pi]; infer_instance
  set G := {ω : Fin R → Fin sampleSize → Addr m | ∀ i : Fin m,
      |oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) -
        bScore m i θ| ≤ 1 / 16} with hGdef
  have hG : ENNReal.ofReal (1 - δ) ≤ μ G := (DQ47_sol m hm δ hδ0 hδ1 θ hθ.1).2.2.2.2
  have hGc : μ Gᶜ ≤ ENNReal.ofReal δ := by
    rw [prob_compl_eq_one_sub MeasurableSet.of_discrete]
    refine (tsub_le_tsub_left hG 1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring
  have hP : samplingProtocol m γ ε = samplingProtocolRV m γ R v hv := rfl
  have hpt : ∀ ω, ENNReal.ofReal (loss m γ ((samplingProtocol m γ ε).decision
        (5120 * R + 2 * min m 64 * v) θ ω) θ) ≤
      ENNReal.ofReal (33 * ε / 128) + Gᶜ.indicator (fun _ => ENNReal.ofReal (γ / 32)) ω := by
    intro ω
    by_cases hω : ω ∈ G
    · refine le_trans ?_ le_self_add
      apply ENNReal.ofReal_le_ofReal
      have hbt : ∀ i, |stageOneEstimate ω (s1 m R θ ω) i - bScore m i θ| ≤ 1 / 16 := by
        intro i; rw [est_eq]; exact hω i
      have CE := DQCE_sol m hm θ hθ _ hbt
      have hJ : J0 m R θ ω = Finset.univ.filter
          (fun i => (1 / 8 : ℝ) ≤ stageOneEstimate ω (s1 m R θ ω) i) := by
        ext i; simp [J0, candidates]
      have hcard : (J0 m R θ ω).card ≤ 64 := by rw [hJ]; exact CE.2.2.2.2.1
      have hT : (samplingProtocolRV m γ R v hv).transcript (5120 * R + 2 * min m 64 * v) θ ω =
          F0 m R v θ ω := by
        unfold ReplyProtocol.transcript
        rw [run_full _ θ ω _ (F0_hF m R v θ ω γ hv) (F0_stop m R v θ ω γ hv),
          List.take_of_length_le]
        rw [F0_length]
        have := c0_le m R θ ω
        have : 2 * c0 m R θ ω ≤ 2 * min m 64 * v := by nlinarith
        simp only [sampleSize]; omega
      rw [hP]
      unfold ReplyProtocol.decision
      rw [hT]
      show loss m γ (samplingDecide m γ R v ω (F0 m R v θ ω)) θ ≤ _
      rw [F0_decide m R v θ ω γ hcard]
      exact loss_good m hm γ hγ0 hγ1 ε hε θ hθ _ (by rw [hJ]; exact CE.2.2.2.2.2.2.1)
        (by rw [hJ]; exact CE.2.2.2.2.2.2.2)
    · refine le_trans ?_ le_add_self
      rw [Set.indicator_of_mem (Set.mem_compl hω)]
      exact ENNReal.ofReal_le_ofReal (loss_le_gamma m hm γ hγ0 hγ1 _ θ hθ)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const MeasurableSet.of_discrete]
  calc ENNReal.ofReal (33 * ε / 128) + ENNReal.ofReal (γ / 32) * μ Gᶜ
      ≤ ENNReal.ofReal (33 * ε / 128) + ENNReal.ofReal (γ / 32) * ENNReal.ofReal δ := by
        gcongr
    _ = ENNReal.ofReal (33 * ε / 128 + γ / 32 * δ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (97 * ε / 128) := by
        apply ENNReal.ofReal_le_ofReal
        have : γ / 32 * δ ≤ γ / 32 * (16 * ε / γ) := by gcongr
        have e : γ / 32 * (16 * ε / γ) = ε / 2 := by field_simp; ring
        linarith

end Sol_DQ_eq_49

open MeasureTheory DeepQOperator in
theorem solution (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ε : ℝ)
    (hε : 0 < ε) :
    (IsRaw (samplingProtocol m γ ε) ∧ (samplingProtocol m γ ε).IsAtMostTwoStage ∧
      UsesUniformQuantizers (samplingProtocol m γ ε) ∧ (samplingProtocol m γ ε).IsMeasurable ∧
      (samplingProtocol m γ ε).HardBudgetOn (Pcb m)
        (5120 * RParam m γ ε + 2 * min m 64 * vParam γ ε) ∧
      ∀ θ ∈ Pcb m,
        ∫⁻ ω, ENNReal.ofReal (loss m γ ((samplingProtocol m γ ε).decision
            (5120 * RParam m γ ε + 2 * min m 64 * vParam γ ε) θ ω) θ)
          ∂(samplingSeedLaw m (RParam m γ ε)) ≤ ENNReal.ofReal (97 * ε / 128)) ∧
    (IsRaw (directProtocol m γ ε) ∧ (directProtocol m γ ε).IsFixed ∧
      UsesUniformQuantizers (directProtocol m γ ε) ∧ (directProtocol m γ ε).IsMeasurable ∧
      (directProtocol m γ ε).HardBudgetOn (Pcb m) (2 * m * vParam γ ε) ∧
      ∀ θ ∈ Pcb m, ∀ ω : Unit,
        loss m γ ((directProtocol m γ ε).decision (2 * m * vParam γ ε) θ ω) θ ≤ 33 * ε / 128) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    Sol_DQ_eq_49.sampling_struct m γ (RParam m γ ε) (vParam γ ε) (one_le_vParam γ ε)
  exact ⟨⟨h1, h2, h3, h4, h5, fun θ hθ => Sol_DQ_eq_49.sampling_loss m hm γ hγ0 hγ1 ε hε θ hθ⟩,
    Sol_DQ_eq_49.direct_part m hm γ hγ0 hγ1 ε hε⟩
