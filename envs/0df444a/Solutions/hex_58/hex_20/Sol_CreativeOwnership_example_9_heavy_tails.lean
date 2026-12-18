-- Prove2me | solution 1 for CreativeOwnership.example_9_heavy_tails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:14:13.734466+00:00
-- url     : https://prove2.me/submissions/92a86708-ceb7-4206-a131-18894b9d2639

import Mathlib
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio

open MeasureTheory ProbabilityTheory Filter Topology CreativeOwnership


namespace Ex9

lemma fin_le_sup {k : ℕ} (x : ℕ → ℝ) (i : ℕ) (hi : i < k) : x i ≤ ⨆ j : Fin k, x j :=
  le_ciSup (f := fun j : Fin k => x j) (Set.finite_range _).bddAbove ⟨i, hi⟩

lemma fin_sup_le {k : ℕ} (hk : 0 < k) (x : ℕ → ℝ) (b : ℝ) (h : ∀ i < k, x i ≤ b) :
    (⨆ j : Fin k, x j) ≤ b := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ciSup_le fun j => h j j.2

lemma fin_sup_exists {k : ℕ} (hk : 0 < k) (x : ℕ → ℝ) :
    ∃ i < k, x i = ⨆ j : Fin k, x j := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin k => x j)
  exact ⟨j, j.2, hj⟩

lemma gConv_real (S : Set ℝ) : gConv ℝ S = convexHull ℝ S := rfl

lemma det_ratio (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (n : ℕ) (hn : 2 ≤ n) :
    permissibleRatio (gConv ℝ) ((fun i => x i) '' Set.Iio n) ≤
      ENNReal.ofReal ((⨆ i : Fin (n - 1), x i) / (⨆ i : Fin n, x i)) := by
  set C := (fun i => x i) '' Set.Iio n with hC
  set M' := ⨆ i : Fin (n - 1), x i with hM'
  set M := ⨆ i : Fin n, x i with hM
  have hn1 : 0 < n - 1 := by omega
  have hle' : ∀ i < n - 1, x i ≤ M' := fun i hi => fin_le_sup x i hi
  have hle : ∀ i < n, x i ≤ M := fun i hi => fin_le_sup x i hi
  obtain ⟨j', hj'n, hj'⟩ := fin_sup_exists hn1 x
  have hM'pos : 0 < M' := by rw [hM', ← hj']; exact hx j'
  have hsub : permissibleSet (gConv ℝ) C ⊆ gConv ℝ C := Set.inter_subset_left
  have hratio1 : permissibleRatio (gConv ℝ) C ≤ 1 := by
    unfold permissibleRatio
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono hsub)
  by_cases hrec : x (n - 1) ≤ M'
  · have hMM : M = M' := by
      apply le_antisymm
      · apply fin_sup_le (by omega) x
        intro i hi
        rcases Nat.lt_or_ge i (n - 1) with h | h
        · exact hle' i h
        · have : i = n - 1 := by omega
          rw [this]; exact hrec
      · exact fin_sup_le hn1 x M (fun i hi => hle i (by omega))
    rw [hMM, div_self hM'pos.ne', ENNReal.ofReal_one]
    exact hratio1
  · push Not at hrec
    set c := x (n - 1) with hc
    have hMc : M = c := by
      apply le_antisymm
      · apply fin_sup_le (by omega) x
        intro i hi
        rcases Nat.lt_or_ge i (n - 1) with h | h
        · exact (hle' i h).trans hrec.le
        · have : i = n - 1 := by omega
          rw [this]
      · exact hle (n - 1) (by omega)
    have hne : (Finset.range (n - 1)).Nonempty := ⟨0, by simp; omega⟩
    set m := (Finset.range (n - 1)).inf' hne x with hm
    obtain ⟨jm, hjm, hjmeq⟩ := Finset.exists_mem_eq_inf' hne x
    rw [← hm] at hjmeq
    have hjm' : jm < n - 1 := Finset.mem_range.mp hjm
    have hmle : ∀ i < n - 1, m ≤ x i := fun i hi =>
      Finset.inf'_le x (Finset.mem_range.mpr hi)
    have hmpos : 0 < m := by rw [hjmeq]; exact hx jm
    have hmM' : m ≤ M' := (hmle j' hj'n).trans (hle' j' hj'n)
    have hcC : c ∈ C := ⟨n - 1, by simp; omega, rfl⟩
    have hmC : m ∈ C := ⟨jm, by simp; omega, hjmeq.symm⟩
    -- upper bound on permissible set
    have hp : permissibleSet (gConv ℝ) C ⊆ Set.Icc m M' := by
      intro y hy
      have hy2 := hy.2
      simp only [Set.mem_iInter] at hy2
      have hyc : y ∈ cPermissibleSet (gConv ℝ) c C := hy2 c hcC
      unfold cPermissibleSet at hyc
      rw [gConv_real] at hyc
      refine convexHull_min ?_ (convex_Icc m M') hyc
      rintro z ⟨⟨i, hi, rfl⟩, hz⟩
      simp only [Set.mem_singleton_iff] at hz
      simp only [Set.mem_Iio] at hi
      rcases Nat.lt_or_ge i (n - 1) with h | h
      · exact ⟨hmle i h, hle' i h⟩
      · exact absurd (by have : i = n - 1 := by omega
                         rw [this]) hz
    have hg : Set.Icc m c ⊆ gConv ℝ C := by
      rw [gConv_real, ← segment_eq_Icc (hmM'.trans hrec.le)]
      exact segment_subset_convexHull hmC hcC
    have hcm : 0 < c - m := by linarith
    calc permissibleRatio (gConv ℝ) C
        ≤ ENNReal.ofReal (M' - m) / ENNReal.ofReal (c - m) := by
          unfold permissibleRatio
          apply ENNReal.div_le_div
          · calc volume (permissibleSet (gConv ℝ) C) ≤ volume (Set.Icc m M') := measure_mono hp
              _ = _ := Real.volume_Icc
          · calc ENNReal.ofReal (c - m) = volume (Set.Icc m c) := Real.volume_Icc.symm
              _ ≤ _ := measure_mono hg
      _ = ENNReal.ofReal ((M' - m) / (c - m)) := (ENNReal.ofReal_div_of_pos hcm).symm
      _ ≤ ENNReal.ofReal (M' / M) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hMc, div_le_div_iff₀ hcm (by linarith)]
          nlinarith

end Ex9



namespace Ex9

lemma pareto_Iic_zero {xm α : ℝ} (hxm : 0 < xm) :
    paretoMeasure xm α (Set.Iic 0) = 0 := by
  rw [paretoMeasure, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iic
      (fun x hx => paretoPDF_of_lt (by simp only [Set.mem_Iic] at hx; linarith)), lintegral_zero]

lemma pareto_Ioi {xm α : ℝ} (hxm : 0 < xm) (hα : 0 < α) {s : ℝ} (hs : xm ≤ s) :
    paretoMeasure xm α (Set.Ioi s) = ENNReal.ofReal ((xm / s) ^ α) := by
  have hs0 : 0 < s := hxm.trans_le hs
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun (g := fun x => ENNReal.ofReal (α * xm ^ α * x ^ (-(α + 1))))
      measurableSet_Ioi (fun x hx => paretoPDF_of_le (hs.trans (le_of_lt hx)))]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs0]
    have h1 : -(α + 1) + 1 = -α := by ring
    rw [h1, Real.div_rpow hxm.le hs0.le, Real.rpow_neg hs0.le]
    field_simp
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hs0).const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 < x := hs0.trans hx
    positivity

/-- block boundaries -/
def NN : ℕ → ℕ
  | 0 => 1
  | k + 1 => NN k * (2 ^ k + 1)

def mm (k : ℕ) : ℕ := NN k * 2 ^ k

lemma NN_pos (k : ℕ) : 0 < NN k := by
  induction k with
  | zero => simp [NN]
  | succ k ih => simp only [NN]; positivity

lemma NN_succ (k : ℕ) : NN (k + 1) = NN k + mm k := by
  simp only [NN, mm]; ring

lemma NN_mono : Monotone NN := monotone_nat_of_le_succ fun k => by rw [NN_succ]; omega

lemma NN_ge (k : ℕ) : k + 1 ≤ NN k := by
  induction k with
  | zero => simp [NN]
  | succ k ih =>
    rw [NN_succ]
    have : 1 ≤ mm k := Nat.one_le_iff_ne_zero.mpr (by unfold mm; have := NN_pos k; positivity)
    omega

lemma mm_pos (k : ℕ) : 0 < mm k := by unfold mm; have := NN_pos k; positivity

noncomputable def tt (xm α : ℝ) (k : ℕ) : ℝ := xm * (2 * (mm k : ℝ)) ^ α⁻¹

lemma tt_pos {xm α : ℝ} (hxm : 0 < xm) (k : ℕ) : 0 < tt xm α k := by
  unfold tt; have := mm_pos k; positivity

lemma tt_ge {xm α : ℝ} (hxm : 0 < xm) (hα : 0 < α) (k : ℕ) : xm ≤ tt xm α k := by
  unfold tt
  have h1 : (1 : ℝ) ≤ 2 * (mm k : ℝ) := by have := mm_pos k; norm_cast; omega
  have : (1 : ℝ) ≤ (2 * (mm k : ℝ)) ^ α⁻¹ := Real.one_le_rpow h1 (by positivity)
  nlinarith

lemma tail_tt {xm α : ℝ} (hxm : 0 < xm) (hα : 0 < α) (k : ℕ) :
    (xm / tt xm α k) ^ α = (2 * (mm k : ℝ))⁻¹ := by
  unfold tt
  have hm : (0 : ℝ) < 2 * (mm k : ℝ) := by have := mm_pos k; positivity
  rw [div_mul_cancel_left₀ hxm.ne', Real.inv_rpow (by positivity),
    Real.rpow_inv_rpow hm.le hα.ne']

lemma tail_2tt {xm α : ℝ} (hxm : 0 < xm) (hα : 0 < α) (k : ℕ) :
    (xm / (2 * tt xm α k)) ^ α = (1 / 2 : ℝ) ^ α * (2 * (mm k : ℝ))⁻¹ := by
  have : xm / (2 * tt xm α k) = (1 / 2) * (xm / tt xm α k) := by
    have := tt_pos (α := α) hxm k
    field_simp
  rw [this, Real.mul_rpow (by norm_num) (div_nonneg hxm.le (tt_pos hxm k).le), tail_tt hxm hα]

section prob

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
  (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
  (xm α : ℝ) (hxm : 0 < xm) (hα : 0 < α) (hlaw : P.map (X 0) = paretoMeasure xm α)

include hmeas hident hlaw in
lemma law (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : P (X i ⁻¹' A) = paretoMeasure xm α A := by
  rw [(hident i).measure_mem_eq hA, ← hlaw, Measure.map_apply (hmeas 0) hA]

include hmeas hident hlaw hxm in
lemma ae_pos : ∀ᵐ ω ∂P, ∀ i, 0 < X i ω := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have : {a | ¬ 0 < X i a} = X i ⁻¹' Set.Iic 0 := by ext; simp
  rw [this, law P X hmeas hident xm α hlaw i measurableSet_Iic, pareto_Iic_zero hxm]

/-- the "exactly one big exceedance" event piece -/
def EE (t : ℝ) (B : Finset ℕ) (n : ℕ) : Set Ω :=
  ⋂ i ∈ B, (if i = n then {ω | 2 * t < X i ω} else {ω | X i ω ≤ t})

def FF (t : ℝ) (B : Finset ℕ) : Set Ω := ⋃ n ∈ B, EE X t B n

lemma EE_meas (mS : MeasurableSpace Ω) (t : ℝ) (B : Finset ℕ) (n : ℕ)
    (hS : ∀ i ∈ B, ∀ A : Set ℝ, MeasurableSet A → MeasurableSet[mS] (X i ⁻¹' A)) :
    MeasurableSet[mS] (EE X t B n) := by
  unfold EE
  refine Finset.measurableSet_biInter (m := mS) B fun i hi => ?_
  split_ifs
  · exact hS i hi (Set.Ioi (2 * t)) measurableSet_Ioi
  · exact hS i hi (Set.Iic t) measurableSet_Iic

lemma FF_meas (mS : MeasurableSpace Ω) (t : ℝ) (B : Finset ℕ)
    (hS : ∀ i ∈ B, ∀ A : Set ℝ, MeasurableSet A → MeasurableSet[mS] (X i ⁻¹' A)) :
    MeasurableSet[mS] (FF X t B) :=
  Finset.measurableSet_biUnion (m := mS) B fun n _ => EE_meas X mS t B n hS

include hmeas hind hident hlaw in
lemma EE_measure (t : ℝ) (B : Finset ℕ) (n : ℕ) (hn : n ∈ B) :
    P (EE X t B n) = P (X 0 ⁻¹' Set.Ioi (2 * t)) * P (X 0 ⁻¹' Set.Iic t) ^ (B.card - 1) := by
  unfold EE
  rw [hind.meas_biInter (S := B) (fun i _ => by
    split_ifs
    · exact ⟨Set.Ioi (2 * t), measurableSet_Ioi, rfl⟩
    · exact ⟨Set.Iic t, measurableSet_Iic, rfl⟩)]
  rw [← Finset.mul_prod_erase B _ hn, if_pos rfl]
  congr 1
  · exact (hident n).measure_mem_eq (s := Set.Ioi (2 * t)) measurableSet_Ioi
  · rw [Finset.prod_congr rfl (g := fun _ => P (X 0 ⁻¹' Set.Iic t)), Finset.prod_const,
      Finset.card_erase_of_mem hn]
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
    exact (hident i).measure_mem_eq (s := Set.Iic t) measurableSet_Iic

include hmeas hind hident hlaw in
lemma FF_measure (t : ℝ) (ht : 0 ≤ t) (B : Finset ℕ) :
    P (FF X t B) = B.card * (P (X 0 ⁻¹' Set.Ioi (2 * t)) * P (X 0 ⁻¹' Set.Iic t) ^ (B.card - 1)) := by
  unfold FF
  rw [measure_biUnion_finset]
  · rw [Finset.sum_congr rfl (fun n hn => EE_measure P X hmeas hind hident xm α hlaw t B n hn),
      Finset.sum_const, nsmul_eq_mul]
  · intro n hn n' hn' hne
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    simp only [EE, Set.mem_iInter] at h1 h2
    have a := h1 n' hn'
    have b := h2 n' hn'
    rw [if_neg (Ne.symm hne)] at a
    rw [if_pos rfl] at b
    simp only [Set.mem_setOf_eq] at a b
    linarith
  · intro n _
    exact EE_meas X _ t B n (fun i _ A hA => hmeas i hA)

/-- block events -/
def Fk (k : ℕ) : Set Ω := FF X (tt xm α k) (Finset.Ico (NN k) (NN (k + 1)))

def Hk (k : ℕ) : Set Ω := ⋂ i ∈ Finset.range (NN k), {ω | X i ω ≤ tt xm α k}

include hmeas hind hident hlaw hxm hα in
lemma Fk_lower (k : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ α / 4) ≤ P (Fk X xm α k) := by
  unfold Fk
  rw [FF_measure P X hmeas hind hident xm α hlaw _ (tt_pos hxm k).le, Nat.card_Ico, NN_succ,
    Nat.add_sub_cancel_left]
  set m := mm k with hm
  have hmpos : 0 < m := mm_pos k
  set t := tt xm α k
  have hp1 : P (X 0 ⁻¹' Set.Ioi (2 * t)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ α * (2 * (m : ℝ))⁻¹) := by
    rw [law P X hmeas hident xm α hlaw 0 measurableSet_Ioi,
      pareto_Ioi hxm hα (by have := tt_ge hxm hα k; have := tt_pos hxm (α := α) k; linarith),
      tail_2tt hxm hα]
  have hp2 : P (X 0 ⁻¹' Set.Iic t) = ENNReal.ofReal (1 - (2 * (m : ℝ))⁻¹) := by
    have hc : X 0 ⁻¹' Set.Iic t = (X 0 ⁻¹' Set.Ioi t)ᶜ := by ext; simp
    rw [hc, prob_compl_eq_one_sub (hmeas 0 measurableSet_Ioi),
      law P X hmeas hident xm α hlaw 0 measurableSet_Ioi, pareto_Ioi hxm hα (tt_ge hxm hα k),
      tail_tt hxm hα, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  have hq : 0 < (1 / 2 : ℝ) ^ α := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hpow : (1 / 2 : ℝ) ≤ (1 - (2 * (m : ℝ))⁻¹) ^ (m - 1) := by
    have hb := one_add_mul_le_pow (a := -(2 * (m : ℝ))⁻¹)
      (by have : (2 * (m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith) (m - 1)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at hb
    have : 1 + ((m : ℝ) - 1) * -(2 * (m : ℝ))⁻¹ ≥ 1 / 2 := by
      field_simp
      nlinarith
    rw [sub_eq_add_neg]; linarith
  rw [hp1, hp2, ← ENNReal.ofReal_pow (by
    have : (2 * (m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e : (m : ℝ) * ((1 / 2 : ℝ) ^ α * (2 * (m : ℝ))⁻¹) = (1 / 2 : ℝ) ^ α / 2 := by
    field_simp
  calc (1 / 2 : ℝ) ^ α / 4 = (1 / 2 : ℝ) ^ α / 2 * (1 / 2) := by ring
    _ ≤ (1 / 2 : ℝ) ^ α / 2 * (1 - (2 * (m : ℝ))⁻¹) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [← e]; ring

lemma meas_sup (S : Set ℕ) (i : ℕ) (hi : i ∈ S) (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet[⨆ j ∈ S, MeasurableSpace.comap (X j) inferInstance] (X i ⁻¹' A) :=
  (le_iSup₂ (f := fun j (_ : j ∈ S) => MeasurableSpace.comap (X j) inferInstance) i hi) _
    ⟨A, hA, rfl⟩

include hmeas hind hident hlaw hxm hα in
lemma Fk_noneLe (K : ℕ) : ∀ j : ℕ,
    P (⋂ k ∈ Finset.Ico K (K + j), (Fk X xm α k)ᶜ) ≤
      (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ α / 4)) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : (⋂ k ∈ Finset.Ico K (K + (j + 1)), (Fk X xm α k)ᶜ) =
        (⋂ k ∈ Finset.Ico K (K + j), (Fk X xm α k)ᶜ) ∩ (Fk X xm α (K + j))ᶜ := by
      rw [← add_assoc, ← Finset.insert_Ico_right_eq_Ico_add_one (by omega)]
      rw [Finset.set_biInter_insert, Set.inter_comm]
    rw [hsplit]
    have hindep := indep_iSup_of_disjoint (fun i => (hmeas i).comap_le) hind.iIndep
      (S := Set.Iio (NN (K + j))) (T := Set.Ico (NN (K + j)) (NN (K + j + 1)))
      (Set.disjoint_left.2 fun i h1 h2 => by simp only [Set.mem_Iio, Set.mem_Ico] at h1 h2; omega)
    rw [(Indep_iff _ _ _).1 hindep, pow_succ]
    · refine mul_le_mul' ih ?_
      rw [prob_compl_eq_one_sub (by unfold Fk; exact FF_meas X _ _ _ (fun i _ A hA => hmeas i hA))]
      gcongr
      exact Fk_lower P X hmeas hind hident xm α hxm hα hlaw (K + j)
    · refine Finset.measurableSet_biInter _ fun k hk => ?_
      refine MeasurableSet.compl ?_
      refine FF_meas X _ _ _ fun i hi A hA => meas_sup X _ i ?_ A hA
      simp only [Finset.mem_Ico] at hk hi
      simp only [Set.mem_Iio]
      have := NN_mono (show k + 1 ≤ K + j by omega)
      omega
    · refine MeasurableSet.compl ?_
      exact FF_meas X _ _ _ fun i hi A hA => meas_sup X _ i (by simpa using hi) A hA

include hmeas hind hident hlaw hxm hα in
lemma ae_Fk_frequently : ∀ᵐ ω ∂P, ∀ K, ∃ k ≥ K, ω ∈ Fk X xm α k := by
  rw [ae_all_iff]
  intro K
  rw [ae_iff]
  set ρ := 1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ α / 4)
  have hρ : ρ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ)
  intro j
  refine le_trans (measure_mono ?_) (Fk_noneLe P X hmeas hind hident xm α hxm hα hlaw K j)
  intro ω hω
  simp only [Set.mem_setOf_eq, not_exists, not_and] at hω
  simp only [Set.mem_iInter, Set.mem_compl_iff]
  intro k hk
  exact hω k (Finset.mem_Ico.mp hk).1

include hmeas hident hlaw hxm hα in
lemma ae_Hk_eventually : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ Hk X xm α k := by
  have h := ae_eventually_notMem (μ := P) (s := fun k => (Hk X xm α k)ᶜ) ?_
  · filter_upwards [h] with ω hω
    filter_upwards [hω] with k hk
    simpa using hk
  · refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ENNReal) ^ k) ?_ ?_
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (by simp)
    · refine ENNReal.tsum_le_tsum fun k => ?_
      have hc : (Hk X xm α k)ᶜ = ⋃ i ∈ Finset.range (NN k), X i ⁻¹' Set.Ioi (tt xm α k) := by
        ext ω; simp [Hk]
      rw [hc]
      refine (measure_biUnion_finset_le _ _).trans ?_
      rw [Finset.sum_congr rfl (fun i _ => by
        rw [law P X hmeas hident xm α hlaw i measurableSet_Ioi, pareto_Ioi hxm hα (tt_ge hxm hα k),
          tail_tt hxm hα]), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      have e : (NN k : ℝ) * (2 * (mm k : ℝ))⁻¹ = (1 / 2) ^ (k + 1) := by
        unfold mm
        have := NN_pos k
        push_cast
        rw [one_div_pow, one_div, pow_succ]
        field_simp
      rw [e, show (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
        ← ENNReal.ofReal_pow (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      nlinarith

end prob

end Ex9



theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (xm α : ℝ) (hxm : 0 < xm) (hα : 0 < α) (hlaw : P.map (X 0) = paretoMeasure xm α) :
    (∀ᵐ ω ∂P, ∀ n : ℕ, 2 ≤ n → 0 < volume (gConv ℝ (corpus X n ω)) →
      permissibleRatio (gConv ℝ) (corpus X n ω) ≤
        ENNReal.ofReal ((⨆ i : Fin (n - 1), X i ω) / (⨆ i : Fin n, X i ω))) ∧
    ∀ᵐ ω ∂P, ¬ Tendsto (fun n : ℕ => permissibleRatio (gConv ℝ) (corpus X n ω)) atTop (𝓝 1) := by
  have hpos := Ex9.ae_pos P X hmeas hident xm α hxm hlaw
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos] with ω hω n hn _
    exact Ex9.det_ratio (fun i => X i ω) hω n hn
  · filter_upwards [hpos, Ex9.ae_Fk_frequently P X hmeas hind hident xm α hxm hα hlaw,
      Ex9.ae_Hk_eventually P X hmeas hident xm α hxm hα hlaw] with ω hω hF hH hT
    have hhalf : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hT.eventually (Ioi_mem_nhds hhalf))
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 hH
    obtain ⟨k, hk, hkF⟩ := hF (max K0 N0)
    have hkH := hK0 k (le_of_max_le_left hk)
    unfold Ex9.Fk Ex9.FF at hkF
    simp only [Set.mem_iUnion] at hkF
    obtain ⟨n, hnB, hnE⟩ := hkF
    simp only [Ex9.EE, Set.mem_iInter] at hnE
    simp only [Ex9.Hk, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at hkH
    rw [Finset.mem_Ico] at hnB
    set t := Ex9.tt xm α k
    have htpos : 0 < t := Ex9.tt_pos hxm k
    have hXn : 2 * t < X n ω := by
      have := hnE n (Finset.mem_Ico.2 hnB); rw [if_pos rfl] at this; exact this
    have hle : ∀ i < n, X i ω ≤ t := by
      intro i hi
      rcases Nat.lt_or_ge i (Ex9.NN k) with h | h
      · exact hkH i h
      · have := hnE i (Finset.mem_Ico.2 ⟨h, by omega⟩)
        rw [if_neg (by omega)] at this; exact this
    have hNk := Ex9.NN_ge k
    have hn1 : N0 ≤ n + 1 := by have := le_of_max_le_right hk; omega
    have hr := Ex9.det_ratio (fun i => X i ω) hω (n + 1) (by omega)
    have hM' : (⨆ i : Fin (n + 1 - 1), X i ω) ≤ t :=
      Ex9.fin_sup_le (by omega) (fun i => X i ω) t (fun i hi => hle i (by omega))
    have hM : X n ω ≤ ⨆ i : Fin (n + 1), X i ω := Ex9.fin_le_sup (fun i => X i ω) n (by omega)
    have hbound : (⨆ i : Fin (n + 1 - 1), X i ω) / (⨆ i : Fin (n + 1), X i ω) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h1 := hN0 (n + 1) hn1
    have h2 : permissibleRatio (gConv ℝ) (corpus X (n + 1) ω) ≤ ENNReal.ofReal (1 / 2) :=
      hr.trans (ENNReal.ofReal_le_ofReal hbound)
    exact absurd h1 (not_lt.2 h2)
