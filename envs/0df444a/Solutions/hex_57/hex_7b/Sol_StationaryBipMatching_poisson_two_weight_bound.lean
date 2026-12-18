-- Prove2me | solution 1 for StationaryBipMatching.poisson_two_weight_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:37:49.399678+00:00
-- url     : https://prove2.me/submissions/c82712b3-7262-4369-8306-c6774dbb7cd7

import Theorems.hex_75.hex_06.Thm_StochasticOrders_Convex_convex_order_convolution
import Theorems.hex_f7.hex_5e.Thm_StationaryBipMatching_fact_2_11

open MeasureTheory ProbabilityTheory StochasticOrders.Convex StationaryBipMatching Set
open scoped NNReal Classical

private lemma zeroLaw : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  cases n <;> simp [poissonMeasure_singleton]

private lemma rounded (r : ℝ≥0) (p c : ℝ) (hp : 0≤p) (hc : 0<c) (h : p≤c) :
    ConvexOrder (poissonMeasure r) (poissonMeasure (p*r/c).toNNReal)
      (fun n : ℕ => p*n) (fun n : ℕ => c*n) := by
  by_cases hz : r = 0
  · subst r; intro φ _ _ _; simp [zeroLaw]
  have hr : 0 < (r : ℝ) := by exact_mod_cast lt_of_le_of_ne ((bot_le : (0:ℝ≥0) ≤ r)) (Ne.symm hz)
  let s := p*r/c
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hp hr.le) hc.le
  have hsr : s ≤ r := (div_le_iff₀ hc).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h) hr.le])
  intro φ hφ hx hy
  let ψ := fun t => φ ((c / r)*t)
  have hψ : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ,fun a _ b _ u v hu hv huv => ?_⟩
    have hh := hφ.2 (mem_univ ((c/r)*a)) (mem_univ ((c/r)*b)) hu hv huv
    simpa [ψ,smul_eq_mul,add_mul,mul_add,mul_left_comm,mul_assoc,mul_comm] using hh
  have e₁ (n : ℕ) : ψ (s*n) = φ (p*n) := by
    unfold ψ s; congr 1; field_simp [hr.ne',hc.ne']
  have e₂ (n : ℕ) : ψ ((r:ℝ)*n) = φ (c*n) := by
    unfold ψ; congr 1; field_simp [hr.ne']
  have H := fact_2_11 s r hs hsr ψ hψ
  simp only [Real.toNNReal_coe,Function.comp_def,e₁,e₂] at H
  exact H hx hy

private lemma lift_coord {m : ℕ} (r s : Fin m → ℝ≥0) (p c : Fin m → ℝ) (i : Fin m)
    (h : ConvexOrder (poissonMeasure (r i)) (poissonMeasure (s i))
      (fun n : ℕ => p i*n) (fun n : ℕ => c i*n)) :
    ConvexOrder (Measure.pi fun i => poissonMeasure (r i)) (Measure.pi fun i => poissonMeasure (s i))
      (fun n : Fin m → ℕ => p i*n i) (fun n : Fin m → ℕ => c i*n i) := by
  intro φ hφ hx hy
  have pref (R : Fin m → ℝ≥0) (f : ℕ → ℝ) :
      (∫ n, f (n i) ∂Measure.pi (fun j => poissonMeasure (R j))) = ∫ t, f t ∂poissonMeasure (R i) := by
    have mp := measurePreserving_eval (fun j => poissonMeasure (R j)) i
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [pref r (fun t => φ (p i*t)),pref s (fun t => φ (c i*t))]
  exact h φ hφ (((measurePreserving_eval (fun j => poissonMeasure (r j)) i).integrable_comp (g := φ ∘ fun n : ℕ => p i*n) Measurable.of_discrete.aestronglyMeasurable).mp hx)
    (((measurePreserving_eval (fun j => poissonMeasure (s j)) i).integrable_comp (g := φ ∘ fun n : ℕ => c i*n) Measurable.of_discrete.aestronglyMeasurable).mp hy)

private def oneAt {m : ℕ} (i : Fin m) (j : Fin m) : ℕ := if j=i then 1 else 0

private lemma oneAt_inj {m : ℕ} : Function.Injective (oneAt (m:=m)) := by
  intro i j he
  by_contra hn
  have h := congrFun he i
  simp [oneAt,hn] at h

private lemma shortfall {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 1/2 ≤ c i ∧ c i ≤ 1)
    (n : Fin m → ℕ) :
    1 - min 1 (∑ i, c i*n i) =
      (if n=0 then 1 else 0) + ∑ i, if n=oneAt i then 1-c i else 0 := by
  by_cases hn : n=0
  · subst n
    have h (i : Fin m) : (0 : Fin m → ℕ) ≠ oneAt i := by
      intro e; have := congrFun e i; simp [oneAt] at this
    simp [h]
  by_cases hs : ∃ i, n = oneAt i
  · obtain ⟨i,rfl⟩ := hs
    simp only [if_neg hn,zero_add,oneAt_inj.eq_iff]
    simp [oneAt,mul_ite,min_eq_right (hc i).2,Finset.sum_ite_eq']
  have h₂ : 2 ≤ ∑ i, n i := by
    obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by by_contra! h; exact hn (funext h)
    have ha := Finset.sum_erase_add (s := Finset.univ) n (Finset.mem_univ i)
    by_contra! h
    have h₁ : n i = 1 := by omega
    have he : ∑ j ∈ Finset.univ.erase i, n j = 0 := by omega
    apply hs
    refine ⟨i,funext fun j => ?_⟩
    by_cases hji : j=i
    · simp [hji,oneAt,h₁]
    have hle := Finset.single_le_sum (f:=n) (fun k _ => Nat.zero_le (n k)) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
    simp [oneAt,hji,show n j=0 by omega]
  have hb : (1:ℝ) ≤ ∑ i, c i * n i := by
    have h₂' : (2:ℝ) ≤ ∑ i, (n i : ℝ) := by exact_mod_cast h₂
    have h₃ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_right (hc i).1 (Nat.cast_nonneg (α:=ℝ) (n i)))
    rw [← Finset.mul_sum] at h₃
    linarith
  push_neg at hs
  simp [min_eq_left hb,hn,hs]

private lemma clipped_int {m : ℕ} (R : Fin m → ℝ≥0) (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Integrable (fun n : Fin m → ℕ => min 1 (∑ i, v i*n i)) (Measure.pi fun i => poissonMeasure (R i)) := by
  apply (integrable_const (1:ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro n
  rw [Real.norm_of_nonneg (le_min zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (Nat.cast_nonneg _)))]
  exact min_le_left .. 

private lemma clipped_exact {m : ℕ} (R : Fin m → ℝ≥0) (c : Fin m → ℝ) (hc : ∀ i, 1/2≤c i ∧ c i≤1) :
    (∫ n : Fin m → ℕ, min 1 (∑ i, c i*n i) ∂Measure.pi (fun i => poissonMeasure (R i))) =
        1 - (1 + ∑ i, (1-c i) * R i)*Real.exp (-(∑ i, (R i : ℝ))) := by
  classical
  let μ := Measure.pi (fun i => poissonMeasure (R i))
  let E := Real.exp (-(∑ i, (R i : ℝ)))
  let atom (a : Fin m → ℕ) (b : ℝ) := ({a} : Set (Fin m → ℕ)).indicator (fun _ => b)
  have intAtom (a b) : Integrable (atom a b) μ :=
    (integrable_const _).indicator (measurableSet_singleton a)
  have evalAtom (a b) : (∫ n, atom a b n ∂μ) = μ.real {a} * b := by
    rw [show atom a b = _ from rfl,integral_indicator (measurableSet_singleton _),integral_singleton]
    rfl
  have mass (a : Fin m → ℕ) :
      μ.real {a} = E * ∏ i, ((R i : ℝ)^(a i)/(a i).factorial) := by
    simp only [μ,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
    change (∏ i, (poissonMeasure (R i)).real {a i}) = _
    simp_rw [poissonMeasure_real_singleton,mul_div_assoc,Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib]
    rfl
  have m0 : μ.real {(0 : Fin m → ℕ)} = E := by simp [mass]
  have m1 (i) : μ.real {oneAt i} = E * R i := by
    rw [mass]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp [oneAt]
    · intro j _ hn; simp [oneAt,hn]
    · simp
  have pt (n) : 1-min 1 (∑ i, c i*n i) = atom 0 1 n + ∑ i, atom (oneAt i) (1-c i) n := by
    simpa only [atom,indicator_apply,mem_singleton_iff] using shortfall c hc n
  have he := integral_congr_ae (μ:=μ) (Filter.Eventually.of_forall pt)
  rw [integral_sub (integrable_const _) (clipped_int R c (fun i => by linarith [(hc i).1])),
    integral_add (intAtom ..) (integrable_finsetSum _ fun i _ => intAtom ..),
    integral_finsetSum _ (fun i _ => intAtom (oneAt i) (1-c i))] at he
  simp only [integral_const,probReal_univ,one_smul,evalAtom,m0,m1,mul_one] at he
  simp_rw [show ∀ i, E * R i * (1 - c i) = E * ((1-c i)*R i) from fun i => by ring,
    ← Finset.mul_sum] at he
  change _ = 1 - (1+_)*E
  linarith

theorem solution {m : ℕ} (r : Fin m → ℝ≥0) (p c : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ c i) (hc : ∀ i, 1/2 ≤ c i ∧ c i ≤ 1) :
    let s := fun i => p i * r i / c i
    1 - (1 + ∑ i, (1-c i) * s i) * Real.exp (-(∑ i, s i)) ≤
      ∫ n : Fin m → ℕ, min 1 (∑ i, p i * (n i : ℝ)) ∂(Measure.pi fun i => poissonMeasure (r i)) := by
  let s := fun i => (p i * r i / c i).toNNReal
  have hs (i) : (s i : ℝ) = p i*r i/c i := Real.coe_toNNReal _ (div_nonneg (mul_nonneg (hp i).1 (r i).coe_nonneg) (by linarith [(hc i).1]))
  let X := fun (i : Fin m) (n : Fin m → ℕ) => p i * n i
  let Y := fun (i : Fin m) (n : Fin m → ℕ) => c i * n i
  have cv := convex_order_convolution (Measure.pi (fun i => poissonMeasure (r i))) (Measure.pi (fun i => poissonMeasure (s i)))
    X Y (fun _ => Measurable.of_discrete) (fun _ => Measurable.of_discrete)
    (iIndepFun_pi (X := fun i (n : ℕ) => p i*n) (fun _ => Measurable.of_discrete.aemeasurable))
    (iIndepFun_pi (X := fun i (n : ℕ) => c i*n) (fun _ => Measurable.of_discrete.aemeasurable))
    (fun i => lift_coord r s p c i (rounded _ _ _ (hp i).1 (by linarith [(hc i).1]) (hp i).2))
  let φ := fun t : ℝ => -(min 1 t)
  have hφ : ConvexOn ℝ univ φ := ((concaveOn_const (c:=1) convex_univ).inf (concaveOn_id convex_univ)).neg
  have H := cv φ hφ (clipped_int r p (fun i => (hp i).1)).neg (clipped_int s c (fun i => by linarith [(hc i).1])).neg
  simp only [φ,X,Y,integral_neg,neg_le_neg_iff] at H
  rw [clipped_exact s c hc] at H
  simpa only [hs] using H
