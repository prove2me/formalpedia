-- Prove2me | solution 1 for TalagrandConc.SKModel.median_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:53:49.494998+00:00
-- url     : https://prove2.me/submissions/59681b16-bfc8-4a90-8496-4cdf6b449125

import Mathlib
import Definitions.hex_84.hex_2f.Def_TalagrandConc_SKModel_Basic
import Definitions.hex_14.hex_4a.Def_TalagrandConc_Penalties_Basic
import Theorems.hex_58.hex_d0.Thm_TalagrandConc_SKModel_lipschitz
import Theorems.hex_69.hex_20.Thm_TalagrandConc_Penalties_corollary_2_4_4

open MeasureTheory

namespace TalagrandConc.SKModel.MedDevAux

open TalagrandConc.SKModel

lemma card_interaction (N : ℕ) : (Fintype.card (Interaction N) : ℝ) = N * (N - 1) / 2 := by
  classical
  have hA : Fintype.card (Interaction N) =
      ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)).card :=
    Fintype.card_subtype _
  have hB : ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simpa using hp
    · intro p _ q _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, ?_⟩ <;> simpa using hq
  have hU : ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)) ∪
      ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)) =
      (Finset.univ : Finset (Fin N)).offDiag := by
    ext p; simp [Finset.mem_offDiag]
  have hD : Disjoint ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2))
      ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact absurd (h1.trans h2) (lt_irrefl _)
  have hc := Finset.card_union_of_disjoint hD
  rw [hU, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hc
  have hN : N ≤ N * N := Nat.le_mul_self N
  have : 2 * Fintype.card (Interaction N) = N * N - N := by rw [hA]; omega
  have h2 : (2 : ℝ) * Fintype.card (Interaction N) = N * N - N := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_sub hN, Nat.cast_mul]
  linarith

/-- The penalty `h(x,y) = |x - y| / 4`. -/
noncomputable def pen (x y : ℝ) : ℝ := |x - y| / 4

lemma exp_abs_le (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_neg hx]; linarith [Real.exp_pos x]

lemma quarter_bound (x : ℝ) :
    Real.exp (|x| / 4) ≤ (Real.exp |x| + 12) / (8 * Real.sqrt 2) := by
  set e := Real.exp (|x| / 4) with he
  have he0 : 0 < e := Real.exp_pos _
  have h4 : Real.exp |x| = e ^ 4 := by
    rw [he, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  rw [h4, le_div_iff₀ (by positivity)]
  have key : 0 ≤ (e - Real.sqrt 2) ^ 2 * (e ^ 2 + 2 * Real.sqrt 2 * e + 6) := by positivity
  nlinarith [key]

lemma integrable_exp_abs (ν : Measure ℝ) (ht : LightTails ν) :
    Integrable (fun x : ℝ => Real.exp |x|) ν := by
  refine (ht.1.add ht.2.1).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_abs_le x

lemma integral_exp_abs_lt (ν : Measure ℝ) (ht : LightTails ν) :
    ∫ x, Real.exp |x| ∂ν < 4 := by
  have h1 : ∫ x, Real.exp |x| ∂ν ≤ ∫ x, (Real.exp x + Real.exp (-x)) ∂ν :=
    integral_mono (integrable_exp_abs ν ht) (ht.1.add ht.2.1) (fun x => exp_abs_le x)
  rw [integral_add ht.1 ht.2.1] at h1
  linarith [ht.2.2.1, ht.2.2.2]

lemma integrable_exp_quarter (ν : Measure ℝ) [IsProbabilityMeasure ν] (ht : LightTails ν) :
    Integrable (fun x : ℝ => Real.exp (|x| / 4)) ν := by
  refine ((integrable_exp_abs ν ht).add (integrable_const 12)).div_const (8 * Real.sqrt 2)
    |>.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact quarter_bound x

lemma integral_exp_quarter_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (ht : LightTails ν) :
    ∫ x, Real.exp (|x| / 4) ∂ν ≤ Real.sqrt 2 := by
  have hi := integrable_exp_quarter ν ht
  have h1 : ∫ x, Real.exp (|x| / 4) ∂ν ≤ ∫ x, (Real.exp |x| + 12) / (8 * Real.sqrt 2) ∂ν :=
    integral_mono hi (((integrable_exp_abs ν ht).add (integrable_const 12)).div_const _)
      (fun x => quarter_bound x)
  rw [integral_div, integral_add (integrable_exp_abs ν ht) (integrable_const 12)] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have h4 := integral_exp_abs_lt ν ht
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  calc ∫ x, Real.exp (|x| / 4) ∂ν ≤ _ := h1
    _ ≤ 16 / (8 * Real.sqrt 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
    _ = Real.sqrt 2 := by field_simp; nlinarith

lemma pen_lintegral_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (ht : LightTails ν) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (pen p.1 p.2)) ∂(ν.prod ν) ≤ 2 := by
  have hpt : ∀ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (pen p.1 p.2)) ≤
      ENNReal.ofReal (Real.exp (|p.1| / 4)) * ENNReal.ofReal (Real.exp (|p.2| / 4)) := by
    intro p
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    unfold pen
    have := abs_sub p.1 p.2
    linarith
  calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (pen p.1 p.2)) ∂(ν.prod ν)
      ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (|p.1| / 4)) *
          ENNReal.ofReal (Real.exp (|p.2| / 4)) ∂(ν.prod ν) := lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp (|x| / 4)) ∂ν) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (|x| / 4)) ∂ν :=
        lintegral_prod_mul (ENNReal.measurable_ofReal.comp
            (by fun_prop : Measurable fun x : ℝ => Real.exp (|x| / 4))).aemeasurable
          (ENNReal.measurable_ofReal.comp
            (by fun_prop : Measurable fun x : ℝ => Real.exp (|x| / 4))).aemeasurable
    _ = ENNReal.ofReal (∫ x, Real.exp (|x| / 4) ∂ν) *
          ENNReal.ofReal (∫ x, Real.exp (|x| / 4) ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_quarter ν ht)
          (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
    _ ≤ ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (Real.sqrt 2) := by
        gcongr <;> exact integral_exp_quarter_le ν ht
    _ = 2 := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by norm_num)]
        simp

lemma fh_pen_eq {n : ℕ} (A : Set (Fin n → ℝ)) :
    Penalties.fh pen A = fun x => ⨅ y ∈ A, ∑ i, ENNReal.ofReal (|x i - y i| / 4) := by
  funext x
  unfold Penalties.fh
  congr 1; funext y; congr 1; funext _; congr 1; funext i
  split_ifs with h
  · simp [h]
  · rfl

lemma fh_pen_measurable {n : ℕ} (A : Set (Fin n → ℝ)) :
    Measurable (Penalties.fh pen A) := by
  rw [fh_pen_eq]
  apply UpperSemicontinuous.measurable
  apply upperSemicontinuous_biInf
  intro y _
  apply Continuous.upperSemicontinuous
  exact continuous_finsetSum _ (fun i _ => ENNReal.continuous_ofReal.comp (by fun_prop))

/-- Core one-sided tail estimate on `Fin n → ℝ`. -/
lemma tail_core (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (ht : LightTails ν)
    (A S : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (hPA : 1 / 2 ≤ ((Measure.pi fun _ : Fin n => ν) A).toReal)
    (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 2 * n)
    (hS : ∀ x ∈ S, ∀ y ∈ A, 4 * u ≤ ∑ i, |x i - y i|) :
    ((Measure.pi fun _ : Fin n => ν) S).toReal ≤ 2 * Real.exp (-(u ^ 2) / (4 * n)) := by
  set P := Measure.pi fun _ : Fin n => ν
  have hsub : S ⊆ {x | ENNReal.ofReal u ≤ Penalties.fh pen A x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq]
    rw [fh_pen_eq]
    simp only
    apply le_iInf₂
    intro y hy
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.sum_div]
    have := hS x hx y hy
    linarith
  have hcor := Penalties.corollary_2_4_4 ν pen (fun x y => by unfold pen; positivity)
    (fun x => by simp [pen]) (by unfold pen; fun_prop) (pen_lintegral_le ν ht) n A hA
    (fh_pen_measurable A) u hu0 hu
  have hle := (measure_mono hsub).trans hcor
  have hPA0 : P A ≠ 0 := by
    intro h; rw [h] at hPA; simp at hPA; linarith
  have hPAt : P A ≠ ⊤ := measure_ne_top _ _
  have hfin : (P A)⁻¹ * ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * n))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hPA0) ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  have hpos : 0 < (P A).toReal := by linarith
  calc (P S).toReal ≤ ((P A).toReal)⁻¹ * Real.exp (-(u ^ 2) / (4 * n)) := h2
    _ ≤ 2 * Real.exp (-(u ^ 2) / (4 * n)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith

theorem median_deviation_core (N : ℕ) (ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure ν] (β M t : ℝ)
    (hN : 2 ≤ N) (hβ : 0 < β) (hlaw : AdmissibleLaw ν)
    (htails : LightTails ν) (hM : IsMedian N ν β M)
    (ht : 0 < t) (htmax : t ≤ 4 * β * Real.sqrt N * (N - 1)) :
    (couplingLaw N ν {h | M + t ≤ freeEnergy N β h}).toReal ≤
        2 * Real.exp (-(t ^ 2) / (32 * β ^ 2 * (N - 1))) ∧
      (couplingLaw N ν {h | freeEnergy N β h ≤ M - t}).toReal ≤
        2 * Real.exp (-(t ^ 2) / (32 * β ^ 2 * (N - 1))) := by
  set n := Fintype.card (Interaction N) with hn
  have hcard : (n : ℝ) = N * (N - 1) / 2 := card_interaction N
  set e : Interaction N ≃ Fin n := Fintype.equivFin _
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : Interaction N => ℝ) e.symm
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : Fin n => ν) (couplingLaw N ν) :=
    measurePreserving_piCongrLeft (fun _ : Interaction N => ν) e.symm
  have hPhi : ∀ x i, Φ x (e.symm i) = x i := by
    intro x i
    simp only [Φ, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e.symm x i
  have hsum : ∀ x y : Fin n → ℝ,
      ∑ p : Interaction N, |Φ x p - Φ y p| = ∑ i, |x i - y i| := by
    intro x y
    rw [← e.symm.sum_comp]
    simp only [hPhi]
  set G : (Fin n → ℝ) → ℝ := fun x => freeEnergy N β (Φ x)
  have hGm : Measurable G := by
    have : Measurable (freeEnergy N β) := by
      unfold freeEnergy partitionFunction; fun_prop
    exact this.comp Φ.measurable
  have hN0 : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by positivity)
  have hlip : ∀ x y, G x - G y ≤ β / Real.sqrt N * ∑ i, |x i - y i| := by
    intro x y
    have := lipschitz N β (Φ x) (Φ y) hN0 hβ
    rw [hsum] at this
    exact (le_abs_self _).trans this
  have hmeasS : ∀ S : Set (Interaction N → ℝ),
      couplingLaw N ν S = (Measure.pi fun _ : Fin n => ν) (Φ ⁻¹' S) := by
    intro S
    rw [← hmp.map_eq, MeasurableEquiv.map_apply]
  set u := t * Real.sqrt N / (4 * β) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ≤ 2 * n := by
    rw [hcard, hu, div_le_iff₀ (by positivity)]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
    have := mul_le_mul_of_nonneg_right htmax (le_of_lt hsN)
    nlinarith
  have hexp : -(u ^ 2) / (4 * n) = -(t ^ 2) / (32 * β ^ 2 * (N - 1)) := by
    rw [hcard, hu]
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    rw [hsq]; ring
  have key : ∀ x y, t ≤ G x - G y → 4 * u ≤ ∑ i, |x i - y i| := by
    intro x y hxy
    have h1 := (hxy.trans (hlip x y))
    rw [hu]
    rw [div_mul_eq_mul_div, le_div_iff₀ hsN] at h1
    have : 4 * (t * Real.sqrt N / (4 * β)) = t * Real.sqrt N / β := by field_simp
    rw [this, div_le_iff₀ hβ]
    nlinarith
  constructor
  · rw [hmeasS, ← hexp]
    apply tail_core n ν htails {y | G y ≤ M} _ (measurableSet_le hGm measurable_const)
      _ u hu0 hu2
    · intro x hx y hy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx hy
      exact key x y (by simp only [G]; linarith)
    · have := hM.1
      rw [hmeasS] at this
      exact this
  · rw [hmeasS, ← hexp]
    apply tail_core n ν htails {y | M ≤ G y} _ (measurableSet_le measurable_const hGm)
      _ u hu0 hu2
    · intro x hx y hy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx hy
      rw [show ∑ i, |x i - y i| = ∑ i, |y i - x i| from
        Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _)]
      exact key y x (by simp only [G]; linarith)
    · have := hM.2
      rw [hmeasS] at this
      exact this

end TalagrandConc.SKModel.MedDevAux

open TalagrandConc.SKModel

theorem solution (N : ℕ) (ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure ν] (β M t : ℝ)
    (hN : 2 ≤ N) (hβ : 0 < β) (hlaw : AdmissibleLaw ν)
    (htails : LightTails ν) (hM : IsMedian N ν β M)
    (ht : 0 < t) (htmax : t ≤ 4 * β * Real.sqrt N * (N - 1)) :
    (couplingLaw N ν {h | M + t ≤ freeEnergy N β h}).toReal ≤
        2 * Real.exp (-(t ^ 2) / (32 * β ^ 2 * (N - 1))) ∧
      (couplingLaw N ν {h | freeEnergy N β h ≤ M - t}).toReal ≤
        2 * Real.exp (-(t ^ 2) / (32 * β ^ 2 * (N - 1))) :=
  TalagrandConc.SKModel.MedDevAux.median_deviation_core N ν β M t hN hβ hlaw htails hM ht htmax
