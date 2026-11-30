-- Prove2me | solution 1 for ProdMomentConc.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:54:13.133464+00:00
-- url     : https://prove2.me/submissions/b8343623-e61b-47b0-9ee9-f69fa1ce889e

import Mathlib
import Definitions.hex_93.hex_a5.Def_OAIQWLLH000
import Definitions.hex_32.hex_1b.Def_ProdMomentConc_auxGraph
import Definitions.hex_81.hex_ce.Def_ProdMomentConc_kSubsetLaw
import Definitions.hex_8a.hex_db.Def_ProdMomentConc_Lk
import Definitions.hex_46.hex_fa.Def_ProdMomentConc_IsNegAssoc
import Definitions.hex_03.hex_8b.Def_ProdMomentConc_edgeCount


open MeasureTheory ProbabilityTheory

section -- TailAlgebra


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem poisson_parameter {a b K : ℝ} (hb : 0 < b) (hba : b < a) (haK : a ≤ K) :
    ∃ x : ℝ, 0 ≤ x ∧ b * (Real.exp x - 1) - x*a ≤ -((a-b)^2/(2*K)) := by
  have ha : 0 < a := hb.trans hba
  have hsum : 0 < a+b := by positivity
  have hK : 0 < K := ha.trans_le haK
  let x := 2*(a-b)/(a+b)
  have hxn : 0 ≤ x := div_nonneg (by linarith) hsum.le
  have hxt : x < 2 := (div_lt_iff₀ hsum).2 (by linarith)
  have ration : (2+x)/(2-x) = a/b := by
    have h : 2-x ≠ 0 := by linarith
    apply (div_eq_div_iff h hb.ne').2
    dsimp [x]
    field_simp
    <;> ring
  refine ⟨x,hxn,?_⟩
  calc
    _ ≤ b*(a/b-1)-x*a := by
      have h := Real.exp_le_two_add_div_two_sub hxn hxt
      rw [ration] at h
      linarith [mul_le_mul_of_nonneg_left h hb.le]
    _ = -((a-b)^2/(a+b)) := by
      dsimp [x]
      field_simp
      <;> ring
    _ ≤ _ := neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) hsum (by linarith))

theorem poisson_scaled {r mean K D : ℝ} (hmean : 0 < mean) (hr : mean < r)
    (hD : 0 < D) (hrK : r ≤ K*D) :
    ∃ t : ℝ, 0 ≤ t ∧ mean/D*(Real.exp (t*D)-1)-t*r ≤
      -((r-mean)^2/(2*K*D^2)) := by
  obtain ⟨x,hx,h⟩ := poisson_parameter (div_pos hmean hD)
    (div_lt_div_of_pos_right hr hD) ((div_le_iff₀ hD).2 hrK)
  refine ⟨x/D, div_nonneg hx hD.le,?_⟩
  rw [div_mul_cancel₀ x hD.ne',show x/D*r=x*(r/D) by ring]
  have eq : ((r/D-mean/D)^2/(2*K)) = (r-mean)^2/(2*K*D^2) := by
    have hK : 0 < K := by
      apply pos_of_mul_pos_left (hmean.trans (hr.trans_le hrK)) hD.le
    field_simp
    <;> ring
  rwa [eq] at h

theorem analytic_bernoulli (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : ℝ) :
    1+p*(Real.exp x-1) ≤ Real.exp (x*p+x^2/8) := by
  let q : Set.Icc (0:ℝ) 1 := ⟨p,p0,p1⟩
  let ν := bernoulliMeasure (1:ℝ) 0 q
  have b : ∀ᵐ w ∂ν, w ∈ Set.Icc (0:ℝ) 1 := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q measurableSet_Icc.compl
      (by norm_num) (by norm_num)
  have mean : (∫ w : ℝ, w ∂ν) = p := by
    simp [ν,q,integral_bernoulliMeasure]
  have hh := (hasSubgaussianMGF_of_mem_Icc (μ:=ν) (X:=fun w : ℝ => w)
    measurable_id.aemeasurable b).mgf_le x
  change (∫ w : ℝ, Real.exp (x*(w-(∫ z : ℝ, z ∂ν))) ∂ν) ≤ _ at hh
  rw [mean] at hh
  have hmain : p*Real.exp (x*(1-p))+(1-p)*Real.exp (x*(0-p)) ≤ Real.exp (x^2/8) := by
    change (∫ w : ℝ, Real.exp (x*(w-p)) ∂(bernoulliMeasure (1:ℝ) 0 q)) ≤ _ at hh
    rw [integral_bernoulliMeasure] at hh
    convert hh using 1 <;> simp [q, NNReal.smul_def, smul_eq_mul] <;> ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-x*p))
  rw [← Real.exp_add]
  have e1 : Real.exp (x*(1-p)) = Real.exp (-x*p)*Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e0 : Real.exp (x*(0-p)) = Real.exp (-x*p) := by congr 1; ring
  have er : -x*p+(x*p+x^2/8)=x^2/8 := by ring
  rw [er]
  rw [e1,e0] at hmain
  calc
    _ = p*(Real.exp (-x*p)*Real.exp x)+(1-p)*Real.exp (-x*p) := by ring
    _ ≤ _ := hmain

theorem subset_law_probability (n k : ℕ) (kn : k ≤ n) :
    IsProbabilityMeasure (kSubsetLaw n k) := by
  classical
  unfold kSubsetLaw
  let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have eq : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,Finset.mem_powersetCard]
  rw [eq]
  apply isProbabilityMeasure_uniformOn A.finite_toSet
  apply Finset.card_pos.mp
  simpa [A,Finset.card_powersetCard] using Nat.choose_pos kn

theorem neighborhood_degree_sum {m n : ℕ} (P : Fin n → Finset (Fin m)) (S : Finset (Fin n)) :
    Lk P S ≤ ∑ i ∈ S, (P i).card := by
  classical
  unfold Lk
  exact Finset.card_biUnion_le

theorem neighborhood_event_zero {m n k r D : ℕ} (P : Fin n → Finset (Fin m))
    (hD : ∀ i, (P i).card ≤ D) (hr : k*D ≤ r) :
    (kSubsetLaw n k).real {S | r < Lk P S} = 0 := by
  classical
  let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let event : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => r < Lk P S)
  have law : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,Finset.mem_powersetCard]
  have event_eq : {S : Finset (Fin n) | r < Lk P S} = (event : Set (Finset (Fin n))) := by
    ext S
    simp [event]
  have empty : A ∩ event = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hA,hevent⟩ := Finset.mem_inter.mp hs
    have hsize := (Finset.mem_powersetCard.mp hA).2
    have he := (Finset.mem_filter.mp hevent).2
    have width : (∑ i ∈ S,(P i).card) ≤ k*D := by
      calc
        _ ≤ ∑ _i ∈ S,D := Finset.sum_le_sum (fun i _ => hD i)
        _ = _ := by simp [hsize,Nat.mul_comm]
    exact (not_lt_of_ge (((neighborhood_degree_sum P S).trans width).trans hr)) he
  rw [kSubsetLaw,law,event_eq,Measure.real,uniformOn_apply_finset,empty]
  simp

end ProdMomentConc.Regular

end

section -- FractionalGraphPrep


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

open OAI.LinearListHadwiger

def dependencyNeighbors {m n : ℕ} (P : Fin n → Finset (Fin m)) (j : Fin m) :
    Finset (Fin n) := Finset.univ.filter (fun i => j ∈ P i)

noncomputable def neighborHit {m n : ℕ} (P : Fin n → Finset (Fin m))
    (j : Fin m) (S : Finset (Fin n)) : ℝ := by
  classical
  exact if ∃ i ∈ dependencyNeighbors P j, i ∈ S then 1 else 0

noncomputable def neighborCenter {m n : ℕ} (P : Fin n → Finset (Fin m)) (k : ℕ)
    (j : Fin m) : ℝ := min 1 (((k:ℝ)/n)*(dependencyNeighbors P j).card)

theorem neighborhood_stable_disjoint {m n : ℕ} (P : Fin n → Finset (Fin m))
    {J : Finset (Fin m)} (stable : Fractional.Stable (auxGraph P) J) :
    ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (dependencyNeighbors P j) (dependencyNeighbors P l) := by
  classical
  intro j hj l hl different
  apply Finset.disjoint_left.mpr
  intro i hij hil
  exact stable j hj l hl
    ⟨different, i, (Finset.mem_filter.mp hij).2, (Finset.mem_filter.mp hil).2⟩

theorem sum_hits_eq_neighborhood {m n : ℕ} (P : Fin n → Finset (Fin m))
    (S : Finset (Fin n)) : (∑ j, neighborHit P j S) = (Lk P S:ℝ) := by
  classical
  let F : Finset (Fin m) := Finset.univ.filter (fun j => ∃ i ∈ dependencyNeighbors P j, i ∈ S)
  have hF : F = S.biUnion P := by
    ext j
    simp only [F,dependencyNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,hi,his⟩
      exact ⟨i,his,hi⟩
    · rintro ⟨i,his,hi⟩
      exact ⟨i,hi,his⟩
  have hx : (∑ j, neighborHit P j S) = ∑ _j ∈ F, (1:ℝ) := by
    rw [show F = Finset.univ.filter _ from rfl, Finset.sum_filter]
    rfl
  rw [hx,hF,Lk]
  simp

private theorem incident_card_sum {m n : ℕ} (P : Fin n → Finset (Fin m)) :
    (∑ j, (dependencyNeighbors P j).card) = edgeCount P := by
  classical
  have total (i : Fin n) : (∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0) = (P i).card := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ j : Fin m, ∑ i : Fin n, if j ∈ P i then (1 : ℕ) else 0 := by
      simp only [dependencyNeighbors,Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ i : Fin n, ∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp only [total,edgeCount]

theorem sum_clipped_centers_le {m n : ℕ} (P : Fin n → Finset (Fin m)) (k : ℕ) :
    (∑ j, neighborCenter P k j) ≤ dR P*(k:ℝ) := by
  calc
    _ ≤ ∑ j, ((k:ℝ)/n)*((dependencyNeighbors P j).card:ℝ) :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ = ((k:ℝ)/n)*((edgeCount P:ℕ):ℝ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, incident_card_sum]
    _ = _ := by unfold dR; ring

end ProdMomentConc.Regular

end

section -- FractionalMoment


open scoped BigOperators
open MeasureTheory
open OAI.LinearListHadwiger

namespace ProdMomentConc

private theorem fractionalCover_cost_one_le {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {w : Finset V → ℝ} (hw : Fractional.Cover G w) :
    1 ≤ Fractional.cost w := by
  let x : V := Classical.choice inferInstance
  apply (hw.2.2 x).trans
  apply Finset.sum_le_sum
  intro C _
  split <;> simp [hw.1]

private theorem fractionalCover_singletons {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fractional.Cover G Fractional.singletonWeights := by
  classical
  have hw (C : Finset V) : 0 ≤ Fractional.singletonWeights C := by
    unfold Fractional.singletonWeights
    apply Finset.sum_nonneg
    intro x _
    split <;> norm_num
  refine ⟨hw, ?_, ?_⟩
  · intro C hC
    unfold Fractional.singletonWeights
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    intro h
    exact hC (h ▸ Fractional.stable_singleton G x)
  · intro x
    have hs : Fractional.singletonWeights ({x} : Finset V) = 1 := by
      simp [Fractional.singletonWeights, Finset.singleton_inj]
    calc
      1 = (if x ∈ ({x} : Finset V) then Fractional.singletonWeights {x} else 0) := by simp [hs]
      _ ≤ ∑ C : Finset V, if x ∈ C then Fractional.singletonWeights C else 0 := by
        apply Finset.single_le_sum (f := fun C : Finset V =>
          if x ∈ C then Fractional.singletonWeights C else 0) _ (Finset.mem_univ {x})
        intro C _
        split <;> simp [hw]

private theorem tail_of_cover {Ω : Type*} {V : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (Z : V → Ω → ℝ) (a : V → ℝ)
    (hClass : ∀ C : Finset V, Fractional.Stable G C → ∀ q : V → ℝ, (∀ x, 0 ≤ q x) →
      (∫ ω, Real.exp (∑ x ∈ C, q x * (Z x ω - a x)) ∂μ) ≤
        Real.exp ((∑ x ∈ C, (q x)^2) / 8))
    (t : ℝ) (ht : 0 < t) (w : Finset V → ℝ) (hw : Fractional.Cover G w) :
    μ.real {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t^2 / (Fractional.cost w * (Fintype.card V : ℝ)))) := by
  classical
  let W := Fractional.cost w
  let M : ℝ := Fintype.card V
  let Q := W * M
  have hW : 0 < W := zero_lt_one.trans_le (fractionalCover_cost_one_le hw)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : 0 < Q := mul_pos hW hM
  let tilt := 4 * t / Q
  have htilt : 0 < tilt := div_pos (mul_pos (by norm_num) ht) hQ
  let D := tilt^2 * Q / 8
  let d (x : V) := ∑ C : Finset V, if x ∈ C then w C else 0
  have hd (x : V) : 1 ≤ d x := hw.2.2 x
  have hdpos (x : V) : 0 < d x := zero_lt_one.trans_le (hd x)
  let p (C : Finset V) := w C / W
  have hp (C : Finset V) : 0 ≤ p C := div_nonneg (hw.1 C) hW.le
  have hpSum : ∑ C, p C = 1 := by
    rw [show (∑ C, p C) = W / W by simp [p, ← Finset.sum_div, W, Fractional.cost],
      div_self hW.ne']
  let q (x : V) := tilt * W / d x
  have hq (x : V) : 0 ≤ q x := div_nonneg (mul_nonneg htilt.le hW.le) (hdpos x).le
  have hdq (x : V) : d x * q x = tilt * W := by
    rw [mul_comm, div_mul_cancel₀ _ (hdpos x).ne']
  let X (ω : Ω) := ∑ x, (Z x ω - a x)
  let A (C : Finset V) (ω : Ω) := ∑ x ∈ C, q x * (Z x ω - a x)
  let B (C : Finset V) := ∑ x ∈ C, (q x)^2
  let F (C : Finset V) (ω : Ω) := A C ω - B C / 8
  have hswap (u : V → ℝ) :
      (∑ C : Finset V, p C * ∑ x ∈ C, u x) = (∑ x, d x * u x) / W := by
    simp only [p, div_mul_eq_mul_div₀, ← Finset.sum_div]
    congr 1
    calc
      _ = ∑ C : Finset V, ∑ x : V, if x ∈ C then w C * u x else 0 := by
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        simp only [d, Finset.sum_mul, ite_mul, zero_mul]
  have hA (ω : Ω) : (∑ C, p C * A C ω) = tilt * X ω := by
    rw [hswap]
    simp only [← mul_assoc, hdq, ← Finset.mul_sum]
    change tilt * W * X ω / W = tilt * X ω
    rw [show tilt * W * X ω = (tilt * X ω) * W by ring, mul_div_cancel_right₀ _ hW.ne']
  have hB : (∑ C, p C * B C) ≤ tilt^2 * Q := by
    rw [hswap, div_le_iff₀ hW]
    calc
      _ ≤ ∑ _x : V, (tilt * W)^2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [pow_two, ← mul_assoc, hdq, pow_two]
        exact mul_le_mul_of_nonneg_left (div_le_self (mul_nonneg htilt.le hW.le) (hd x))
          (mul_nonneg htilt.le hW.le)
      _ = _ := by simp [nsmul_eq_mul, Q, M]; ring
  have hJensen (ω : Ω) :
      Real.exp (tilt * X ω - D) ≤ ∑ C, p C * Real.exp (F C ω) := by
    have hle : tilt * X ω - D ≤ ∑ C, p C * F C ω := by
      simp only [F, mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div, hA]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hB (by norm_num)) _
    refine (Real.exp_le_exp.mpr hle).trans ?_
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (t := Finset.univ) (w := p) (p := fun C => F C ω) (fun C _ => hp C) hpSum
      (fun _ _ => Set.mem_univ _)
  have hnorm (C : Finset V) (hC : Fractional.Stable G C) :
      (∫ ω, Real.exp (F C ω) ∂μ) ≤ 1 := by
    calc
      _ = Real.exp (-(B C / 8)) * ∫ ω, Real.exp (A C ω) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine ae_of_all _ fun ω => ?_
        change Real.exp (F C ω) = Real.exp (-(B C / 8)) * Real.exp (A C ω)
        rw [← Real.exp_add]
        simp [F, sub_eq_add_neg, add_comm]
      _ ≤ Real.exp (-(B C / 8)) * Real.exp (B C / 8) :=
        mul_le_mul_of_nonneg_left (hClass C hC q hq) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hI : (∫ ω, Real.exp (tilt * X ω - D) ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ ω, ∑ C, p C * Real.exp (F C ω) ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hJensen
      _ = ∑ C, p C * ∫ ω, Real.exp (F C ω) ∂μ := by
        rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
        simp only [integral_const_mul]
      _ ≤ ∑ C, p C := by
        apply Finset.sum_le_sum
        intro C _
        by_cases hC : Fractional.Stable G C
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm C hC) (hp C)
        · simp [p, hw.2.1 C hC]
      _ = 1 := hpSum
  let event : Set Ω := {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω}
  have hevent : event = {ω | Real.exp (tilt * t - D) ≤ Real.exp (tilt * X ω - D)} := by
    ext ω
    change (∑ x, a x) + t ≤ (∑ x, Z x ω) ↔
      Real.exp (tilt * t - D) ≤ Real.exp (tilt * X ω - D)
    rw [Real.exp_le_exp, sub_le_sub_iff_right, mul_le_mul_iff_right₀ htilt]
    dsimp only [X]
    rw [Finset.sum_sub_distrib, le_sub_iff_add_le, add_comm t]
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => Real.exp (tilt * X ω - D))
    (ae_of_all _ fun _ => (Real.exp_pos _).le) Integrable.of_finite (Real.exp (tilt * t - D))
  rw [← hevent] at hMarkov
  change μ.real event ≤ Real.exp (-(2 * t^2 / Q))
  calc
    _ ≤ 1 / Real.exp (tilt * t - D) := (le_div_iff₀ (Real.exp_pos _)).mpr (by
      simpa only [mul_comm] using hMarkov.trans hI)
    _ = Real.exp (-(2 * t^2 / Q)) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      dsimp [D, tilt]
      field_simp [hQ.ne']
      ring

/-- A fractional stable cover turns one-sided class moment bounds into a global tail estimate. -/
theorem fractionalMoment_tail {Ω : Type*} {V : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (Z : V → Ω → ℝ) (a : V → ℝ)
    (hClass : ∀ C : Finset V, Fractional.Stable G C → ∀ q : V → ℝ, (∀ x, 0 ≤ q x) →
      (∫ ω, Real.exp (∑ x ∈ C, q x * (Z x ω - a x)) ∂μ) ≤
        Real.exp ((∑ x ∈ C, (q x)^2) / 8))
    (t : ℝ) (ht : 0 < t) :
    μ.real {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t^2 / (Fractional.number G * (Fintype.card V : ℝ)))) := by
  let costs : Set ℝ := {c | ∃ w, Fractional.Cover G w ∧ Fractional.cost w = c}
  have hne : costs.Nonempty :=
    ⟨_, Fractional.singletonWeights, fractionalCover_singletons G, rfl⟩
  have hlower : ∀ c ∈ costs, 1 ≤ c := by
    rintro c ⟨w, hw, rfl⟩
    exact fractionalCover_cost_one_le hw
  have hχ : 1 ≤ Fractional.number G := le_csInf hne hlower
  have hdenom : Fractional.number G * (Fintype.card V : ℝ) ≠ 0 :=
    (mul_pos (zero_lt_one.trans_le hχ) (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  let f (c : ℝ) := Real.exp (-(2 * t^2 / (c * (Fintype.card V : ℝ))))
  let event : Set Ω := {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω}
  have hclosed : f '' costs ⊆ Set.Ici (μ.real event) := by
    rintro _ ⟨c, ⟨w, hw, rfl⟩, rfl⟩
    exact tail_of_cover μ G Z a hClass t ht w hw
  have hcont : ContinuousAt f (Fractional.number G) :=
    Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.div (continuousAt_id.mul continuousAt_const) hdenom).neg)
  exact closure_minimal hclosed isClosed_Ici (mem_closure_image hcont
    (csInf_mem_closure hne ⟨1, hlower⟩))

#print axioms fractionalMoment_tail
end ProdMomentConc

end

section -- NAClassMoment


open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace ProdMomentConc.Regular

/-- Negative association iterates over singleton splits. Hoeffding's lemma
bounds each centered singleton moment for variables in the unit interval. -/
theorem centered_na_class_moment_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → ℝ) (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j ω, 0 ≤ Z j ω ∧ Z j ω ≤ 1)
    (hNA : IsNegAssoc Z μ) (J : Finset ι) (q : ι → ℝ) (hq : ∀ j ∈ J, 0 ≤ q j) :
    (∫ ω, Real.exp (∑ j ∈ J, q j * (Z j ω - ∫ ω', Z j ω' ∂μ)) ∂μ) ≤
      Real.exp ((∑ j ∈ J, (q j) ^ 2) / 8) := by
  classical
  let mean (j : ι) : ℝ := ∫ ω, Z j ω ∂μ
  let F (K : Finset ι) (ω : Ω) : ℝ := Real.exp (∑ j ∈ K, q j * (Z j ω - mean j))
  have integrableF (K : Finset ι) (hK : ∀ j ∈ K, 0 ≤ q j) : Integrable (F K) μ := by
    have hmeas : Measurable (F K) := by
      exact (Finset.measurable_sum K
        (fun j _ => measurable_const.mul ((hZm j).sub measurable_const))).exp
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.exp (∑ j ∈ K, q j * (1 - mean j))) (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hZ j ω).2 _) (hK j hj))
  have singleton (j : ι) : (∫ ω, F {j} ω ∂μ) ≤ Real.exp ((q j) ^ 2 / 8) := by
    have hb : ∀ᵐ ω ∂μ, Z j ω ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall (hZ j)
    have hh := (hasSubgaussianMGF_of_mem_Icc (hZm j).aemeasurable hb).mgf_le (q j)
    have hc : (((‖((1 : ℝ) - 0)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      norm_num [NNReal.coe_div, NNReal.coe_pow]
    have hexp : (1 / 4 : ℝ) * (q j) ^ 2 / 2 = (q j) ^ 2 / 8 := by ring
    simpa only [ProbabilityTheory.mgf, F, Finset.sum_singleton, mean, hc, hexp] using hh
  change (∫ ω, F J ω ∂μ) ≤ _
  induction J using Finset.induction_on with
  | empty => simp [F]
  | @insert j T hj ih =>
    have hqj : 0 ≤ q j := hq j (Finset.mem_insert_self j T)
    have hqT (l : ι) (hl : l ∈ T) : 0 ≤ q l :=
      hq l (Finset.mem_insert_of_mem hl)
    let f (x : ({j} : Finset ι) → ℝ) : ℝ :=
      Real.exp (q j * (x ⟨j, Finset.mem_singleton_self j⟩ - mean j))
    let g (x : T → ℝ) : ℝ :=
      Real.exp (∑ l : T, q l.val * (x l - mean l.val))
    have mf : Monotone f := by
      intro x y hxy
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (hxy _) _) hqj)
    have mg : Monotone g := by
      intro x y hxy
      exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hxy l) _) (hqT l.val l.property))
    have hf (ω : Ω) : f (fun l => Z l.val ω) = F {j} ω := by
      simp only [f, F, Finset.sum_singleton]
    have hg (ω : Ω) : g (fun l => Z l.val ω) = F T ω := by
      change Real.exp (∑ l : T, q l.val * (Z l.val ω - mean l.val)) = _
      rw [Finset.sum_coe_sort T (fun l => q l * (Z l ω - mean l))]
    have hsplit (ω : Ω) : F (insert j T) ω = F {j} ω * F T ω := by
      simp only [F, Finset.sum_insert hj, Finset.sum_singleton, Real.exp_add]
    have hF : Integrable (fun ω => f (fun l => Z l.val ω)) μ := by
      simp_rw [hf]
      exact integrableF {j} (fun l hl => (Finset.mem_singleton.mp hl).symm ▸ hqj)
    have hG : Integrable (fun ω => g (fun l => Z l.val ω)) μ := by
      simp_rw [hg]
      exact integrableF T hqT
    have hFG : Integrable (fun ω => f (fun l => Z l.val ω) * g (fun l => Z l.val ω)) μ := by
      simp_rw [hf, hg, ← hsplit]
      exact integrableF (insert j T) hq
    have hprod := hNA {j} T (Finset.disjoint_singleton_left.mpr hj)
      f g (Or.inl ⟨mf, mg⟩) hF hG hFG
    simp_rw [hf, hg, ← hsplit] at hprod
    calc
      _ ≤ (∫ ω, F {j} ω ∂μ) * (∫ ω, F T ω ∂μ) := hprod
      _ ≤ Real.exp ((q j) ^ 2 / 8) * Real.exp ((∑ l ∈ T, (q l) ^ 2) / 8) := by
        apply mul_le_mul (singleton j) (ih hqT) _ (Real.exp_pos _).le
        exact integral_nonneg (fun ω => Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, Finset.sum_insert hj, add_div]

#print axioms centered_na_class_moment_le

end ProdMomentConc.Regular

end

section -- NAHitClosure


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular
open OAI.LinearListHadwiger

noncomputable def sampleMember {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  if i ∈ S then 1 else 0

theorem stable_hits_neg_associated {m n k : ℕ} (P : Fin n → Finset (Fin m))
    (hbase : IsNegAssoc (sampleMember (n:=n)) (kSubsetLaw n k))
    (J : Finset (Fin m)) (hJ : Fractional.Stable (auxGraph P) J) :
    IsNegAssoc (fun j : J => neighborHit P j) (kSubsetLaw n k) := by
  classical
  let N (j : J) := dependencyNeighbors P j.val
  let U (I : Finset J) := I.biUnion N
  let coord (I : Finset J) (j : I) (i : N j.val) : U I :=
    ⟨i.val, Finset.mem_biUnion.mpr ⟨j.val,j.property,i.property⟩⟩
  let lift (I : Finset J) (x : U I → ℝ) (j : I) : ℝ :=
    if ∃ i : N j.val, 0 < x (coord I j i) then 1 else 0
  have mono (I : Finset J) : Monotone (lift I) := by
    intro x y hxy j
    change (if ∃ i : N j.val, 0 < x (coord I j i) then (1:ℝ) else 0) ≤
      (if ∃ i : N j.val, 0 < y (coord I j i) then 1 else 0)
    by_cases hx : ∃ i : N j.val, 0 < x (coord I j i)
    · obtain ⟨i,hi⟩ := hx
      rw [if_pos ⟨i,hi⟩, if_pos ⟨i,hi.trans_le (hxy (coord I j i))⟩]
    · rw [if_neg hx]
      split <;> norm_num
  have value (I : Finset J) (S : Finset (Fin n)) :
      lift I (fun i => sampleMember i.val S) = (fun j : I => neighborHit P j.val.val S) := by
    funext j
    dsimp only [lift, neighborHit]
    apply if_congr ?_ rfl rfl
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i.val,i.property,?_⟩
      by_contra nn
      simpa [sampleMember,coord,nn] using hi
    · rintro ⟨i, hi, inS⟩
      exact ⟨⟨i,hi⟩, by simp [sampleMember,coord,inS]⟩
  intro I K hIK f g hmono hf hg hfg
  have disjoint : Disjoint (U I) (U K) := by
    apply Finset.disjoint_left.mpr
    intro i hi hk
    obtain ⟨a,ha,hai⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨b,hb,hbi⟩ := Finset.mem_biUnion.mp hk
    have ab : a.val ≠ b.val := by
      intro eq
      have same := Subtype.ext eq
      exact (Finset.disjoint_left.mp hIK ha (same.symm ▸ hb))
    exact Finset.disjoint_left.mp
      (neighborhood_stable_disjoint P hJ a.val a.property b.val b.property ab) hai hbi
  have monotones :
      (Monotone (f ∘ lift I) ∧ Monotone (g ∘ lift K)) ∨
      (Antitone (f ∘ lift I) ∧ Antitone (g ∘ lift K)) := by
    rcases hmono with h | h
    · exact Or.inl ⟨h.1.comp (mono I), h.2.comp (mono K)⟩
    · exact Or.inr ⟨h.1.comp_monotone (mono I), h.2.comp_monotone (mono K)⟩
  have hfi : Integrable (fun S => (f ∘ lift I) (fun i : U I => sampleMember i.val S))
      (kSubsetLaw n k) := by simpa only [Function.comp_apply,value] using hf
  have hgi : Integrable (fun S => (g ∘ lift K) (fun i : U K => sampleMember i.val S))
      (kSubsetLaw n k) := by simpa only [Function.comp_apply,value] using hg
  have hfgi : Integrable (fun S =>
      (f ∘ lift I) (fun i : U I => sampleMember i.val S) *
      (g ∘ lift K) (fun i : U K => sampleMember i.val S))
      (kSubsetLaw n k) := by simpa only [Function.comp_apply,value] using hfg
  simpa only [Function.comp_apply,value] using hbase (U I) (U K) disjoint
    (f ∘ lift I) (g ∘ lift K) monotones hfi hgi hfgi

end ProdMomentConc.Regular

end

section -- Eq13Bridge


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

open OAI.LinearListHadwiger

theorem exact_mean_tail_from_stable_class_na {m n : ℕ} (P : Fin n → Finset (Fin m))
    (k : ℕ) (hkn : k ≤ n) (r : ℝ)
    (hNA : ∀ J : Finset (Fin m), Fractional.Stable (auxGraph P) J →
      IsNegAssoc (fun j : J => neighborHit P j) (kSubsetLaw n k)) :
    (kSubsetLaw n k).real {S | r < (Lk P S : ℝ)} ≤
      Real.exp (-(2 * (max (r - ∫ T, (Lk P T : ℝ) ∂(kSubsetLaw n k)) 0)^2 /
        (Fractional.number (auxGraph P) * (m:ℝ)))) := by
  classical
  letI := subset_law_probability n k hkn
  by_cases hM : m = 0
  · subst m
    simpa using (measureReal_le_one (μ:=kSubsetLaw n k) (s:={S | r < (Lk P S:ℝ)}))
  letI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
  let μ := kSubsetLaw n k
  let a (j : Fin m) : ℝ := ∫ S, neighborHit P j S ∂μ
  have meanEq : (∫ T, (Lk P T : ℝ) ∂μ) = ∑ j, a j := by
    simp_rw [← sum_hits_eq_neighborhood P]
    exact integral_finsetSum _ (fun _ _ => Integrable.of_finite)
  let t := r - ∑ j, a j
  change μ.real _ ≤ Real.exp (-(2 * (max (r - ∫ T, (Lk P T : ℝ) ∂μ) 0)^2 /
    (Fractional.number (auxGraph P) * (m:ℝ))))
  rw [meanEq]
  change μ.real _ ≤ Real.exp (-(2 * (max t 0)^2 / _))
  by_cases ht : 0 < t
  · rw [max_eq_left ht.le]
    have hclass (J : Finset (Fin m)) (hJ : Fractional.Stable (auxGraph P) J)
        (q : Fin m → ℝ) (hq : ∀ j, 0 ≤ q j) :
        (∫ S, Real.exp (∑ j ∈ J, q j * (neighborHit P j S - a j)) ∂μ) ≤
          Real.exp ((∑ j ∈ J, (q j)^2)/8) := by
      have bdd (j : J) (S : Finset (Fin n)) :
          0 ≤ neighborHit P j S ∧ neighborHit P j S ≤ 1 := by
        unfold neighborHit
        split <;> norm_num
      have h := centered_na_class_moment_le μ (fun j : J => neighborHit P j)
        (fun _ => Measurable.of_discrete) bdd (hNA J hJ) Finset.univ
        (fun j => q j) (fun j _ => hq j)
      change (∫ S, Real.exp (∑ j : J, q j * (neighborHit P j S - a j)) ∂μ) ≤
        Real.exp ((∑ j : J, (q j)^2)/8) at h
      have sumF (S : Finset (Fin n)) : (∑ j : J, q j * (neighborHit P j S - a j)) =
          ∑ j ∈ J, q j * (neighborHit P j S - a j) :=
        Finset.sum_coe_sort J fun j => q j * (neighborHit P j S - a j)
      have sumQ : (∑ j : J, (q j)^2) = ∑ j ∈ J, (q j)^2 :=
        Finset.sum_coe_sort J fun j => (q j)^2
      simp_rw [sumF, sumQ] at h
      exact h
    have hfrac := fractionalMoment_tail μ (auxGraph P) (neighborHit P) a hclass t ht
    calc
      _ ≤ μ.real {S | (∑ j, a j)+t ≤ ∑ j, neighborHit P j S} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro S hs
        change (∑ j, a j)+t ≤ ∑ j, neighborHit P j S
        rw [sum_hits_eq_neighborhood]
        have hr : r < (Lk P S:ℝ) := hs
        dsimp [t]
        linarith
      _ ≤ _ := by simpa only [Fintype.card_fin] using hfrac
  · push_neg at ht
    rw [max_eq_right ht]
    simpa using (measureReal_le_one (μ:=μ) (s:={S | r < (Lk P S:ℝ)}))

theorem exact_mean_tail_from_sampling_na {m n : ℕ} (P : Fin n → Finset (Fin m))
    (k : ℕ) (hkn : k ≤ n) (r : ℝ)
    (hNA : IsNegAssoc (sampleMember (n:=n)) (kSubsetLaw n k)) :
    (kSubsetLaw n k).real {S | r < (Lk P S : ℝ)} ≤
      Real.exp (-(2 * (max (r - ∫ T, (Lk P T : ℝ) ∂(kSubsetLaw n k)) 0)^2 /
        (Fractional.number (auxGraph P) * (m:ℝ)))) :=
  exact_mean_tail_from_stable_class_na P k hkn r (fun J hJ => stable_hits_neg_associated P hNA J hJ)

#print axioms exact_mean_tail_from_sampling_na
#print axioms stable_hits_neg_associated

end ProdMomentConc.Regular

end

section -- SampleAnalytic


open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProdMomentConc.Sampling

theorem opposite_weighted (T : Finset ℕ) (w a b : ℕ → ℝ) (hw : ∀ t ∈ T, 0 ≤ w t)
    (ha : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → a i ≤ a j)
    (hb : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → b j ≤ b i) :
    (∑ i ∈ T, w i) * (∑ i ∈ T, w i * (a i * b i)) ≤
      (∑ i ∈ T, w i * a i) * (∑ i ∈ T, w i * b i) := by
  let W := ∑ j ∈ T, w j
  let A := ∑ j ∈ T, w j * a j
  let B := ∑ j ∈ T, w j * b j
  let AB := ∑ j ∈ T, w j * (a j * b j)
  let term (i j : ℕ) := w i * w j * ((a j - a i) * (b i - b j))
  have hnonneg : 0 ≤ ∑ i ∈ T, ∑ j ∈ T, term i j := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    apply mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
    rcases le_total i j with h | h
    · exact mul_nonneg (sub_nonneg.mpr (ha i hi j hj h)) (sub_nonneg.mpr (hb i hi j hj h))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (ha j hj i hi h)) (sub_nonpos.mpr (hb j hj i hi h))
  have hi (i : ℕ) : (∑ j ∈ T, term i j) =
      (w i * b i) * A + (w i * a i) * B - w i * AB - (w i * (a i * b i)) * W := by
    calc
      _ = ∑ j ∈ T, ((w i * b i) * (w j * a j) + (w i * a i) * (w j * b j) -
          w i * (w j * (a j * b j)) - (w i * (a i * b i)) * w j) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [term]
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, W, A, B, AB]
  simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hnonneg
  change 0 ≤ B*A + A*B - W*AB - AB*W at hnonneg
  change W*AB ≤ A*B
  nlinarith only [hnonneg]

theorem integral_kSubset_eq (n k : ℕ) (f : Finset (Fin n) → ℝ) :
    (∫ S, f S ∂(kSubsetLaw n k)) =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f S) /
        (((Finset.univ : Finset (Fin n)).powersetCard k).card : ℝ) := by
  classical
  let A := (Finset.univ : Finset (Fin n)).powersetCard k
  have hA : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext x
    simp [A, Finset.mem_powersetCard]
  have hf : IntegrableOn f (A : Set (Finset (Fin n))) Measure.count := Integrable.of_finite.integrableOn
  change (∫ S, f S ∂(kSubsetLaw n k)) = (∑ S ∈ A, f S) / (A.card : ℝ)
  rw [kSubsetLaw, hA, uniformOn, ProbabilityTheory.cond, integral_smul_measure, setIntegral_finset A hf]
  simp [Measure.count_apply_finset, ENNReal.toReal_inv, count_real_singleton, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

theorem indicator_mono {n : ℕ} (I : Finset (Fin n)) :
    Monotone (fun S : Finset (Fin n) => (fun i : I =>
      if (i : Fin n) ∈ S then (1:ℝ) else 0)) := by
  intro S T h i
  by_cases hS : (i : Fin n) ∈ S
  · have hT := h hS
    simp [hS, hT]
  · by_cases hT : (i : Fin n) ∈ T <;> simp [hS, hT]

#print axioms opposite_weighted
#print axioms integral_kSubset_eq
end ProdMomentConc.Sampling

end

section -- SliceMean


namespace ProdMomentConc.Sampling

open scoped BigOperators

variable {α : Type*}

/-- The mean of a real-valued function over the size-`k` subsets of a finite set. -/
noncomputable def sliceMean (U : Finset α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard k, f S) / ((U.powersetCard k).card : ℝ)

/-- A uniform subset of size `l` has at least the mean of a uniform subset of size
`k ≤ l` for any increasing function. The incidence relation between the two
slices has constant degree on each side. -/
theorem sliceMean_mono (U : Finset α) (f : Finset α → ℝ) (hf : Monotone f)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ U.card) :
    sliceMean U k f ≤ sliceMean U l f := by
  classical
  let A := U.powersetCard k
  let B := U.powersetCard l
  let c := (U.card - k).choose (l - k)
  let d := l.choose k
  have hA : 0 < (A.card : ℝ) := by
    exact_mod_cast (show 0 < A.card by
      simpa only [A, Finset.card_powersetCard] using Nat.choose_pos (hkl.trans hl))
  have hB : 0 < (B.card : ℝ) := by
    exact_mod_cast (show 0 < B.card by
      simpa only [B, Finset.card_powersetCard] using Nat.choose_pos hl)
  have hc : 0 < (c : ℝ) := by
    exact_mod_cast (show 0 < c from Nat.choose_pos (Nat.sub_le_sub_right hl k))
  have hdegrees : (B.card : ℝ) * (d : ℝ) = (A.card : ℝ) * (c : ℝ) := by
    exact_mod_cast (show B.card * d = A.card * c by
      simpa only [A, B, c, d, Finset.card_powersetCard] using
        (Nat.choose_mul (n := U.card) hkl))
  have hsup (S : Finset α) (hS : S ∈ A) : (B.filter (S ⊆ ·)).card = c := by
    obtain ⟨hSU, hSk⟩ := Finset.mem_powersetCard.mp hS
    simpa only [B, c, hSk] using
      Finset.card_filter_powersetCard_subset S U l hSU (hSk ▸ hkl)
  have hsub (T : Finset α) (hT : T ∈ B) : (A.filter (· ⊆ T)).card = d := by
    obtain ⟨hTU, hTl⟩ := Finset.mem_powersetCard.mp hT
    have hfilter : A.filter (· ⊆ T) = T.powersetCard k := by
      ext S
      simp only [A, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hSk⟩, hST⟩ => ⟨hST, hSk⟩,
        fun ⟨hST, hSk⟩ => ⟨⟨hST.trans hTU, hSk⟩, hST⟩⟩
    simp only [hfilter, Finset.card_powersetCard, hTl, d]
  have hweighted : (c : ℝ) * (∑ S ∈ A, f S) ≤ (d : ℝ) * (∑ T ∈ B, f T) := by
    calc
      (c : ℝ) * (∑ S ∈ A, f S) = ∑ S ∈ A, ∑ T ∈ B, if S ⊆ T then f S else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsup S hS]
      _ ≤ ∑ S ∈ A, ∑ T ∈ B, if S ⊆ T then f T else 0 := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_
        split_ifs with hST
        · exact hf hST
        · rfl
      _ = ∑ T ∈ B, ∑ S ∈ A, if S ⊆ T then f T else 0 := Finset.sum_comm
      _ = (d : ℝ) * (∑ T ∈ B, f T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsub T hT]
  change (∑ S ∈ A, f S) / (A.card : ℝ) ≤ (∑ T ∈ B, f T) / (B.card : ℝ)
  apply (div_le_div_iff₀ hA hB).mpr
  apply (mul_le_mul_iff_of_pos_left hc).mp
  calc
    (c : ℝ) * ((∑ S ∈ A, f S) * (B.card : ℝ)) =
        ((c : ℝ) * (∑ S ∈ A, f S)) * (B.card : ℝ) := by ring
    _ ≤ ((d : ℝ) * (∑ T ∈ B, f T)) * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_right hweighted hB.le
    _ = (∑ T ∈ B, f T) * ((B.card : ℝ) * (d : ℝ)) := by ring
    _ = (c : ℝ) * ((∑ T ∈ B, f T) * (A.card : ℝ)) := by rw [hdegrees]; ring

#print axioms sliceMean_mono

end ProdMomentConc.Sampling

end

section -- SliceFactor


open scoped BigOperators

namespace ProdMomentConc.Sampling

open Finset

variable {α : Type*} [DecidableEq α]

private theorem split_union_inter {U I A B : Finset α}
    (hA : A ⊆ I) (hB : B ⊆ U \ I) : (A ∪ B) ∩ I = A := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hxA | hxB, hxI⟩
    · exact hxA
    · exact ((mem_sdiff.mp (hB hxB)).2 hxI).elim
  · intro hxA
    exact ⟨Or.inl hxA, hA hxA⟩

private theorem split_union_sdiff {U I A B : Finset α}
    (hA : A ⊆ I) (hB : B ⊆ U \ I) : (A ∪ B) \ I = B := by
  ext x
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨hxA | hxB, hxI⟩
    · exact (hxI (hA hxA)).elim
    · exact hxB
  · intro hxB
    exact ⟨Or.inr hxB, (mem_sdiff.mp (hB hxB)).2⟩

theorem split_sum (U I : Finset α) (hI : I ⊆ U) (k : ℕ) (f g : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard k, f (S ∩ I) * g (S \ I)) =
      ∑ t ∈ (Finset.range (k + 1)).filter (fun t => t ≤ I.card ∧ k - t ≤ (U \ I).card),
        (∑ A ∈ I.powersetCard t, f A) * (∑ B ∈ (U \ I).powersetCard (k - t), g B) := by
  let sizes := (Finset.range (k + 1)).filter (fun t => t ≤ I.card ∧ k - t ≤ (U \ I).card)
  have inside_subset (S : Finset α) : S ∩ I ⊆ I := inter_subset_right
  have outside_subset {S : Finset α} (hS : S ⊆ U) : S \ I ⊆ U \ I := by
    intro x hx
    obtain ⟨hxS, hxI⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hS hxS, hxI⟩
  have split_card {S : Finset α} (hS : S ∈ U.powersetCard k) :
      (S ∩ I).card + (S \ I).card = k :=
    (card_inter_add_card_sdiff S I).trans (mem_powersetCard.mp hS).2
  have maps_to_sizes : ∀ S ∈ U.powersetCard k, (S ∩ I).card ∈ sizes := by
    intro S hS
    have hcard := split_card hS
    have hins := card_le_card (inside_subset S)
    have hout := card_le_card (outside_subset (mem_powersetCard.mp hS).1)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hins, by omega⟩
  calc
    (∑ S ∈ U.powersetCard k, f (S ∩ I) * g (S \ I)) =
        ∑ t ∈ sizes, ∑ S ∈ (U.powersetCard k).filter (fun S => (S ∩ I).card = t),
          f (S ∩ I) * g (S \ I) :=
      (sum_fiberwise_of_maps_to maps_to_sizes (fun S => f (S ∩ I) * g (S \ I))).symm
    _ = _ := by
      refine sum_congr rfl ?_
      intro t ht
      have htk : t ≤ k := by
        have ht' := mem_range.mp (mem_filter.mp ht).1
        omega
      rw [sum_mul_sum, ← sum_product']
      refine sum_nbij' (fun S => (S ∩ I, S \ I)) (fun P => P.1 ∪ P.2)
        ?_ ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSk, hSt⟩ := mem_filter.mp hS
        have hcard := split_card hSk
        exact mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨inside_subset S, hSt⟩,
           mem_powersetCard.mpr ⟨outside_subset (mem_powersetCard.mp hSk).1, by
             change (S \ I).card = k - t
             omega⟩⟩
      · intro P hP
        obtain ⟨⟨hA, hAt⟩, ⟨hB, hBt⟩⟩ :=
          And.imp mem_powersetCard.mp mem_powersetCard.mp (mem_product.mp hP)
        have hdisj : Disjoint P.1 P.2 := by
          rw [disjoint_left]
          intro x hxA hxB
          exact (mem_sdiff.mp (hB hxB)).2 (hA hxA)
        exact mem_filter.mpr
          ⟨mem_powersetCard.mpr
             ⟨union_subset (hA.trans hI) (hB.trans sdiff_subset),
              (card_union_of_disjoint hdisj).trans (by omega)⟩,
           (congrArg card (split_union_inter hA hB)).trans hAt⟩
      · intro S _
        exact (union_comm _ _).trans (sdiff_union_inter S I)
      · intro P hP
        obtain ⟨⟨hA, _⟩, ⟨hB, _⟩⟩ :=
          And.imp mem_powersetCard.mp mem_powersetCard.mp (mem_product.mp hP)
        exact Prod.ext (split_union_inter hA hB) (split_union_sdiff hA hB)
      · intro S _
        rfl

end ProdMomentConc.Sampling

#print axioms ProdMomentConc.Sampling.split_sum

end

section -- SamplingNA


open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProdMomentConc.Sampling

theorem split_covariance {α : Type*} [DecidableEq α] (U I : Finset α) (hI : I ⊆ U)
    (k : ℕ) (f g : Finset α → ℝ) (hf : Monotone f) (hg : Monotone g) :
    ((U.powersetCard k).card : ℝ) * (∑ S ∈ U.powersetCard k, f (S ∩ I) * g (S \ I)) ≤
      (∑ S ∈ U.powersetCard k, f (S ∩ I)) * (∑ S ∈ U.powersetCard k, g (S \ I)) := by
  let V := U \ I
  let K := (Finset.range (k+1)).filter (fun t => t ≤ I.card ∧ k-t ≤ V.card)
  let w (t : ℕ) : ℝ := ((I.powersetCard t).card : ℝ) * ((V.powersetCard (k-t)).card : ℝ)
  let a (t : ℕ) := sliceMean I t f
  let b (t : ℕ) := sliceMean V (k-t) g
  have hw : ∀ t ∈ K, 0 ≤ w t := by intro t _; dsimp [w]; positivity
  have ha (i : ℕ) (hi : i ∈ K) (j : ℕ) (hj : j ∈ K) (h : i ≤ j) : a i ≤ a j :=
    sliceMean_mono I f hf h (Finset.mem_filter.mp hj).2.1
  have hb (i : ℕ) (hi : i ∈ K) (j : ℕ) (hj : j ∈ K) (h : i ≤ j) : b j ≤ b i :=
    sliceMean_mono V g hg (Nat.sub_le_sub_left h k) (Finset.mem_filter.mp hi).2.2
  have normalize (t : ℕ) (ht : t ∈ K) :
      ((I.powersetCard t).card : ℝ) * a t = ∑ A ∈ I.powersetCard t, f A ∧
      ((V.powersetCard (k-t)).card : ℝ) * b t = ∑ B ∈ V.powersetCard (k-t), g B := by
    have ht' := (Finset.mem_filter.mp ht).2
    have X : ((I.powersetCard t).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (Finset.powersetCard_nonempty.mpr ht'.1))
    have Y : ((V.powersetCard (k-t)).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (Finset.powersetCard_nonempty.mpr ht'.2))
    constructor
    · simp only [a, sliceMean]
      field_simp
    · simp only [b, sliceMean]
      field_simp
  have prodEq : (∑ S ∈ U.powersetCard k, f (S ∩ I) * g (S \ I)) =
      ∑ t ∈ K, w t * (a t * b t) := by
    rw [split_sum U I hI k f g]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← (normalize t ht).1, ← (normalize t ht).2]
    dsimp [w,V]
    ring
  have leftEq : (∑ S ∈ U.powersetCard k, f (S ∩ I)) = ∑ t ∈ K, w t * a t := by
    calc
      _ = ∑ S ∈ U.powersetCard k, f (S ∩ I) * (1:ℝ) := by simp
      _ = ∑ t ∈ K, (∑ A ∈ I.powersetCard t, f A) * ((V.powersetCard (k-t)).card : ℝ) := by
        simpa [K,V] using (split_sum U I hI k f (fun _ => (1:ℝ)))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← (normalize t ht).1]
        dsimp [w]
        ring
  have rightEq : (∑ S ∈ U.powersetCard k, g (S \ I)) = ∑ t ∈ K, w t * b t := by
    calc
      _ = ∑ S ∈ U.powersetCard k, (1:ℝ) * g (S \ I) := by simp
      _ = ∑ t ∈ K, ((I.powersetCard t).card : ℝ) * (∑ B ∈ V.powersetCard (k-t), g B) := by
        simpa [K,V] using (split_sum U I hI k (fun _ => (1:ℝ)) g)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← (normalize t ht).2]
        dsimp [w]
        ring
  have countEq : ((U.powersetCard k).card : ℝ) = ∑ t ∈ K, w t := by
    simpa [w,K,V] using (split_sum U I hI k (fun _ => (1:ℝ)) (fun _ => (1:ℝ)))
  rw [prodEq,leftEq,rightEq,countEq]
  exact opposite_weighted K w a b hw ha hb

theorem subset_covariance_mono (n k : ℕ) (hkn : k ≤ n) (I : Finset (Fin n))
    (f g : Finset (Fin n) → ℝ)
    (hf : Monotone f) (hg : Monotone g)
    (hfI : ∀ S, f (S ∩ I) = f S) (hgJ : ∀ S, g (S \ I) = g S) :
    (∫ S, f S * g S ∂(kSubsetLaw n k)) ≤ (∫ S, f S ∂(kSubsetLaw n k)) *
      ∫ S, g S ∂(kSubsetLaw n k) := by
  let U := (Finset.univ : Finset (Fin n))
  have hkU : k ≤ U.card := by simpa [U] using hkn
  have hcard : 0 < ((U.powersetCard k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr hkU)
  have h := split_covariance U I (Finset.subset_univ _) k f g hf hg
  simp_rw [hfI, hgJ] at h
  simp only [integral_kSubset_eq]
  change (∑ S ∈ U.powersetCard k, f S * g S) / ((U.powersetCard k).card : ℝ) ≤
    ((∑ S ∈ U.powersetCard k, f S) / ((U.powersetCard k).card : ℝ)) *
    ((∑ S ∈ U.powersetCard k, g S) / ((U.powersetCard k).card : ℝ))
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ hcard (mul_pos hcard hcard)).mpr
  calc
    _ = (((U.powersetCard k).card : ℝ) * (∑ S ∈ U.powersetCard k, f S * g S)) *
      ((U.powersetCard k).card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hcard.le

theorem sampling_neg_assoc (n k : ℕ) (hkn : k ≤ n) :
    IsNegAssoc (fun (i : Fin n) (S : Finset (Fin n)) => if i ∈ S then (1 : ℝ) else 0)
      (kSubsetLaw n k) := by
  classical
  intro I J hIJ f g hmove _ _ _
  let F (S : Finset (Fin n)) := f (fun i : I => if (i : Fin n) ∈ S then (1:ℝ) else 0)
  let G (S : Finset (Fin n)) := g (fun j : J => if (j : Fin n) ∈ S then (1:ℝ) else 0)
  have Fproj (S : Finset (Fin n)) : F (S ∩ I) = F S := by
    unfold F
    congr 1
    funext i
    simp [Finset.mem_inter, i.property]
  have Gproj (S : Finset (Fin n)) : G (S \ I) = G S := by
    unfold G
    congr 1
    funext j
    have hj : (j : Fin n) ∉ I := fun h => (Finset.disjoint_left.mp hIJ h j.property)
    simp [Finset.mem_sdiff, hj]
  change (∫ S, F S * G S ∂(kSubsetLaw n k)) ≤ (∫ S, F S ∂(kSubsetLaw n k)) *
    ∫ S, G S ∂(kSubsetLaw n k)
  rcases hmove with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · exact subset_covariance_mono n k hkn I F G
      (hf.comp (indicator_mono I)) (hg.comp (indicator_mono J)) Fproj Gproj
  · have Fa : Monotone (fun x => -F x) := by
      intro S T h
      exact neg_le_neg (hf (indicator_mono I h))
    have Ga : Monotone (fun x => -G x) := by
      intro S T h
      exact neg_le_neg (hg (indicator_mono J h))
    have h := subset_covariance_mono n k hkn I (fun S => -F S) (fun S => -G S) Fa Ga
      (fun S => congrArg Neg.neg (Fproj S)) (fun S => congrArg Neg.neg (Gproj S))
    simpa only [neg_mul_neg, integral_neg] using h

#print axioms sampling_neg_assoc
end ProdMomentConc.Sampling

end

section -- Eq13Tail


open MeasureTheory ProbabilityTheory
open OAI.LinearListHadwiger

namespace ProdMomentConc.Sampling

theorem eq13_using_sampling {m n : ℕ} (P : Fin n → Finset (Fin m))
    (k : ℕ) (hkn : k ≤ n) (r : ℝ) :
    (kSubsetLaw n k).real {S | r < (Lk P S : ℝ)} ≤
      Real.exp (-(2 * (max (r - ∫ T, (Lk P T : ℝ) ∂(kSubsetLaw n k)) 0)^2 /
        (Fractional.number (auxGraph P) * (m:ℝ)))) := by
  apply Regular.exact_mean_tail_from_sampling_na P k hkn r
  have eq : (Regular.sampleMember (n:=n)) =
      (fun (i : Fin n) (S : Finset (Fin n)) => if i ∈ S then (1 : ℝ) else 0) := by
    funext i S
    unfold Regular.sampleMember
    by_cases hi : i ∈ S <;> simp [hi]
  rw [eq]
  exact sampling_neg_assoc n k hkn

end ProdMomentConc.Sampling

end

namespace ProdMomentConc

/-- **(13): Janson's tail estimate for `L_k` via the fractional chromatic number.**
Saks, Srinivasan, Valieva, *Concentration from Product Moments via an Additional Element of
Randomness*, arXiv:2608.04125 (held version, sha256 5218e9d0…), eq. (13), §A.2, p.36.

For `I` a uniformly random `k`-subset of `[n]` (`k ≤ n`) and every threshold `r`,
`Pr[L_k > r] ≤ exp(−2(r − E L_k)₊²/(χm))`, where `χ` is the fractional chromatic number of the
auxiliary graph of Theorem 3.5 (underlying variables adjacent when they share an output).

**Formalization Note.** `L_k = Lk P I`, `I ∼ kSubsetLaw n k`, `E L_k` the Bochner integral of the
bounded function `Lk P`; `(x)₊ = max x 0`; `χ = OAI.LinearListHadwiger.Fractional.number
(auxGraph P)`, an infimum over fractional covers (no optimal cover is assumed). The threshold `r`
is any real number. For `m = 0` the right side is `exp 0 = 1` by Lean's `x / 0 = 0`. -/
theorem _root_.solution {m n : ℕ} (P : Fin n → Finset (Fin m)) (k : ℕ) (hkn : k ≤ n) (r : ℝ) :
    (kSubsetLaw n k).real {S | r < (Lk P S : ℝ)} ≤
      Real.exp (-(2 * (max (r - ∫ T, (Lk P T : ℝ) ∂(kSubsetLaw n k)) 0) ^ 2 /
        (OAI.LinearListHadwiger.Fractional.number (auxGraph P) * (m : ℝ)))) := @ProdMomentConc.Sampling.eq13_using_sampling m n P k hkn r

end ProdMomentConc

#print axioms solution
