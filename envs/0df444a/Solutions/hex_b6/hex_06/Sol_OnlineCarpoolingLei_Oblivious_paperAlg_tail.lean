-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.paperAlg_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:45:08.076099+00:00
-- url     : https://prove2.me/submissions/f7d399e7-4506-4580-8556-1af8f8260eb3

import Mathlib
import Definitions.hex_c6.hex_af.Def_OnlineCarpoolingLei_Oblivious_Algorithm
import Definitions.hex_53.hex_50.Def_OnlineCarpoolingLei_Oblivious_Threshold
import Theorems.hex_d3.hex_dc.Thm_OnlineCarpoolingLei_Oblivious_receiving_gap_and_law
import Theorems.hex_b7.hex_26.Thm_OnlineCarpoolingLei_Oblivious_backward_witness_family
import Theorems.hex_f1.hex_2f.Thm_OnlineCarpoolingLei_Oblivious_paperAlg_measurable
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace ATAux
lemma ip_indicator {n : ℕ} (S : Finset (Fin n)) (c : ℝ) (x : Fin n → ℤ) :
    ip (fun i => if i ∈ S then c else 0) (fun i => (x i : ℝ)) = c * (setSum x S : ℝ) := by
  unfold ip setSum
  push_cast
  rw [Finset.mul_sum]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
lemma sqNorm_indicator {n : ℕ} (S : Finset (Fin n)) (c : ℝ) :
    sqNorm (fun i : Fin n => if i ∈ S then c else 0) = S.card * c ^ 2 := by
  unfold sqNorm
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
lemma one_side {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Fin n → ℤ)
    (hX : Measurable X)
    (hmgf : ∀ θ : Fin n → ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (ip θ (fun i => (X ω i : ℝ)))) ∂P ≤
      ENNReal.ofReal (Real.exp (25 * sqNorm θ)))
    (S : Finset (Fin n)) (hS : S.Nonempty) (h : ℝ) (hh : 0 < h) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    P {ω | h ≤ σ * (setSum (X ω) S : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-h ^ 2 / (100 * S.card))) := by
  have hk : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  set lam : ℝ := h / (50 * S.card) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set θ : Fin n → ℝ := fun i => if i ∈ S then σ * lam else 0 with hθ
  set f : Ω → ENNReal := fun ω => ENNReal.ofReal (Real.exp (ip θ (fun i => (X ω i : ℝ))))
    with hf
  have hfm : Measurable f := by
    have : f = (fun x : Fin n → ℤ => ENNReal.ofReal (Real.exp (ip θ (fun i => (x i : ℝ))))) ∘ X :=
      rfl
    rw [this]
    exact (measurable_of_countable _).comp hX
  have hsub : {ω | h ≤ σ * (setSum (X ω) S : ℝ)} ⊆
      {ω | ENNReal.ofReal (Real.exp (lam * h)) ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hf]
    simp only
    rw [hθ, ip_indicator]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hω hlam0
    linarith
  have hmk : ENNReal.ofReal (Real.exp (lam * h)) * P {ω | h ≤ σ * (setSum (X ω) S : ℝ)} ≤
      ENNReal.ofReal (Real.exp (25 * (S.card * lam ^ 2))) := by
    calc _ ≤ ENNReal.ofReal (Real.exp (lam * h)) *
          P {ω | ENNReal.ofReal (Real.exp (lam * h)) ≤ f ω} := by gcongr
      _ ≤ ∫⁻ ω, f ω ∂P := mul_meas_ge_le_lintegral₀ hfm.aemeasurable _
      _ ≤ _ := by
          have := hmgf θ
          rw [hθ, sqNorm_indicator, mul_pow, hσ, one_mul] at this
          exact this
  have hone : ENNReal.ofReal (Real.exp (-(lam * h))) * ENNReal.ofReal (Real.exp (lam * h)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc P {ω | h ≤ σ * (setSum (X ω) S : ℝ)}
      = ENNReal.ofReal (Real.exp (-(lam * h))) * (ENNReal.ofReal (Real.exp (lam * h)) *
          P {ω | h ≤ σ * (setSum (X ω) S : ℝ)}) := by rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(lam * h))) *
          ENNReal.ofReal (Real.exp (25 * (S.card * lam ^ 2))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-h ^ 2 / (100 * S.card))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [hlam]; field_simp; ring
lemma chernoff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Fin n → ℤ)
    (hX : Measurable X)
    (hmgf : ∀ θ : Fin n → ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (ip θ (fun i => (X ω i : ℝ)))) ∂P ≤
      ENNReal.ofReal (Real.exp (25 * sqNorm θ)))
    (S : Finset (Fin n)) (hS : S.Nonempty) (h : ℝ) (hh : 0 < h) :
    P {ω | h ≤ |(setSum (X ω) S : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-h ^ 2 / (100 * S.card))) := by
  have hsub : {ω | h ≤ |(setSum (X ω) S : ℝ)|} ⊆
      {ω | h ≤ (1 : ℝ) * (setSum (X ω) S : ℝ)} ∪ {ω | h ≤ (-1 : ℝ) * (setSum (X ω) S : ℝ)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.mp hω with h1 | h1
    · right; linarith
    · left; linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-h ^ 2 / (100 * S.card))) +
          ENNReal.ofReal (Real.exp (-h ^ 2 / (100 * S.card))) :=
        add_le_add (one_side P X hX hmgf S hS h hh 1 (by norm_num))
          (one_side P X hX hmgf S hS h hh (-1) (by norm_num))
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf
lemma traj_meas {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (E : ℕ → Edge n)
    (ε : Ω → ℕ → ℤ) (hε : ∀ t, Measurable (fun ω => ε ω t)) :
    ∀ t, Measurable (fun ω => traj E (ε ω) t) := by
  intro t
  induction t with
  | zero => simp only [traj]; exact measurable_const
  | succ t ih =>
    simp only [traj]
    rw [measurable_pi_iff]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : Measurable (fun ω => traj E (ε ω) t i) := (measurable_pi_iff.mp ih) i
    exact h1.add ((hε t).mul measurable_const)
lemma disc_meas {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (U : ℕ → Ω → ℝ)
    (hU : ∀ t, Measurable (U t)) (E : ℕ → Edge n) (t : ℕ) :
    Measurable (fun ω => (paperAlg n).disc E (fun s => U s ω) t) := by
  apply traj_meas
  intro s
  have hb : Measurable (fun ω => (paperAlg n).sign s (fun i => E i.1) (fun i => U i.1 ω)) :=
    (paperAlg_measurable n s _).comp (measurable_pi_lambda _ (fun i => hU i.1))
  have : (fun ω => (paperAlg n).signs E (fun s => U s ω) s) =
      (fun b : Bool => if b then (1 : ℤ) else -1) ∘
        (fun ω => (paperAlg n).sign s (fun i => E i.1) (fun i => U i.1 ω)) := rfl
  rw [this]
  exact (measurable_of_countable _).comp hb
lemma log3_lt : Real.log 3 < 9 / 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h9 : (3 : ℝ) ^ 8 < Real.exp (9 / 8) ^ 8 := by
    have : Real.exp (9 / 8) ^ 8 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (3 : ℝ) ^ 8 < 2.7182818283 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) he.le 9
  exact lt_of_pow_lt_pow_left₀ 8 (Real.exp_pos _).le h9
end ATAux
open ATAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → Ω → ℝ) (hU : IsUniformTape P U) (E : ℕ → Edge n)
    (T : ℕ) (hT : 1 ≤ T) (D : ℕ) (hD : 300 ≤ D) :
    P {ω | D ≤ maxDisc ((paperAlg n).disc E fun t => U t ω) T} ≤
      ENNReal.ofReal (12 * T * Real.exp (-((D : ℝ) / 40) ^ 3)) := by
  obtain ⟨hgap, hprob⟩ := receiving_gap_and_law n hn E
  obtain ⟨-, hmgf⟩ := hprob P U hU
  obtain ⟨W, -, hW⟩ := backward_witness_family (n := n) T D hD
  obtain ⟨hcard, hmem, hwit⟩ := hW E
  have hD0 : (300 : ℝ) ≤ D := by exact_mod_cast hD
  set B : Set Ω := ⋃ t, U t ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ with hBdef
  have hB : P B = 0 := by
    apply measure_iUnion_null
    intro t
    rw [← Measure.map_apply (hU.1 t) measurableSet_Ico.compl, hU.2.2 t,
      Measure.restrict_apply measurableSet_Ico.compl]
    simp
  set h : ℝ := (D : ℝ) ^ 2 / 80 with hh
  have hh0 : 0 < h := by positivity
  set F : (ℕ × Finset (Fin n)) → Set Ω :=
    fun w => {ω | h ≤ |(setSum ((paperAlg n).disc E (fun s => U s ω) w.1) w.2 : ℝ)|} with hF
  have hsub : {ω | D ≤ maxDisc ((paperAlg n).disc E fun t => U t ω) T} ⊆
      B ∪ ⋃ w ∈ W E, F w := by
    intro ω hω
    by_cases hωB : ω ∈ B
    · exact Or.inl hωB
    · right
      have hu : ∀ t, U t ω ∈ Set.Ico (0 : ℝ) 1 := by
        intro t
        by_contra hc
        exact hωB (Set.mem_iUnion.mpr ⟨t, hc⟩)
      have hs : IsSignSeq ((paperAlg n).signs E fun s => U s ω) := by
        intro t; unfold OnlineAlgorithm.signs; split_ifs <;> simp
      obtain ⟨w, hw, hwh⟩ := hwit _ hs (hgap _ hu T) hω
      exact Set.mem_biUnion hw hwh
  have hK : ((Kc D : ℕ) : ℝ) ≤ (D : ℝ) / 40 := by
    unfold Kc; exact Nat.cast_div_le
  have hw_bound : ∀ w ∈ W E, P (F w) ≤ ENNReal.ofReal (2 * Real.exp (-(D : ℝ) ^ 3 / 16000)) := by
    intro w hw
    obtain ⟨-, h1, h2⟩ := hmem w hw
    have hSne : w.2.Nonempty := Finset.card_pos.mp (by omega)
    refine (chernoff P (fun ω => (paperAlg n).disc E (fun s => U s ω) w.1)
      (disc_meas U hU.1 E w.1) (hmgf w.1) w.2 hSne h hh0).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hk1 : (1 : ℝ) ≤ w.2.card := by exact_mod_cast h1
    have hkK : (w.2.card : ℝ) ≤ (D : ℝ) / 40 :=
      le_trans (by exact_mod_cast h2) hK
    have hpos : (0 : ℝ) < 100 * w.2.card := by linarith
    rw [neg_div, neg_div, neg_le_neg_iff, le_div_iff₀ hpos, hh]
    have hD3 : (0 : ℝ) ≤ (D : ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hkK hD3]
  have hell : (3 : ℝ) ^ ellc D ≤ 3 * Real.exp (9 * (D : ℝ) ^ 2 / 640) := by
    have hl : (ellc D : ℝ) ≤ (D : ℝ) ^ 2 / 80 + 1 := by
      unfold ellc; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hlog := log3_lt
    have hlog0 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    calc (3 : ℝ) ^ ellc D = Real.exp (ellc D * Real.log 3) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (Real.log 3 + 9 * (D : ℝ) ^ 2 / 640) := by
          apply Real.exp_le_exp.mpr
          have hD2 : (0 : ℝ) ≤ (D : ℝ) ^ 2 / 80 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hl hlog0.le, mul_le_mul_of_nonneg_left hlog.le hD2]
      _ = 3 * Real.exp (9 * (D : ℝ) ^ 2 / 640) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hT0 : (0 : ℝ) ≤ T := by positivity
  calc P {ω | D ≤ maxDisc ((paperAlg n).disc E fun t => U t ω) T}
      ≤ P (B ∪ ⋃ w ∈ W E, F w) := measure_mono hsub
    _ ≤ P B + P (⋃ w ∈ W E, F w) := measure_union_le _ _
    _ ≤ 0 + ∑ w ∈ W E, P (F w) := by rw [hB]; gcongr; exact measure_biUnion_finset_le _ _
    _ ≤ ∑ w ∈ W E, ENNReal.ofReal (2 * Real.exp (-(D : ℝ) ^ 3 / 16000)) := by
        rw [zero_add]; exact Finset.sum_le_sum hw_bound
    _ = ENNReal.ofReal ((W E).card * (2 * Real.exp (-(D : ℝ) ^ 3 / 16000))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (12 * T * Real.exp (-((D : ℝ) / 40) ^ 3)) := by
        apply ENNReal.ofReal_le_ofReal
        have hc : ((W E).card : ℝ) ≤ 2 * T * 3 ^ ellc D := by exact_mod_cast hcard
        have he : (0 : ℝ) ≤ 2 * Real.exp (-(D : ℝ) ^ 3 / 16000) := by positivity
        calc ((W E).card : ℝ) * (2 * Real.exp (-(D : ℝ) ^ 3 / 16000))
            ≤ (2 * T * (3 * Real.exp (9 * (D : ℝ) ^ 2 / 640))) *
                (2 * Real.exp (-(D : ℝ) ^ 3 / 16000)) := by
              apply mul_le_mul_of_nonneg_right _ he
              exact hc.trans (by gcongr)
          _ = 12 * T * Real.exp (9 * (D : ℝ) ^ 2 / 640 + -(D : ℝ) ^ 3 / 16000) := by
              rw [Real.exp_add]; ring
          _ ≤ 12 * T * Real.exp (-((D : ℝ) / 40) ^ 3) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              have : (0 : ℝ) ≤ (D : ℝ) ^ 2 * ((D : ℝ) - 300) :=
                mul_nonneg (by positivity) (by linarith)
              nlinarith
