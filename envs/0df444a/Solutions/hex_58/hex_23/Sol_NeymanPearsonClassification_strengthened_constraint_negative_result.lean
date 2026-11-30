-- Prove2me | solution 1 for NeymanPearsonClassification.strengthened_constraint_negative_result
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:01:00.453339+00:00
-- url     : https://prove2.me/submissions/4bdf3931-2425-4ce2-b8e0-70b30950c019

import Mathlib
import Definitions.hex_71.hex_7d.Def_NeymanPearsonClassification_Basic

open MeasureTheory ProbabilityTheory

namespace NeymanPearsonClassification

theorem _root_.solution {d : ℕ} (hd : 1 ≤ d) (α : ℝ)
    (hα : α ∈ Set.Ioo 0 1) :
    ∃ (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (Pm Pp : Measure (EuclideanSpace ℝ (Fin d))),
      IsBaseFamily h ∧ IsProbabilityMeasure Pm ∧ IsProbabilityMeasure Pp ∧
      (∃ lam ∈ stdSimplex ℝ (Fin 2), ∀ x, convComb h lam x < 0) ∧
      (∀ lam ∈ stdSimplex ℝ (Fin 2), typeI Pm (convComb h lam) < α →
        α ≤ typeII Pp (convComb h lam) -
          sInf ((fun l => typeII Pp (convComb h l)) ''
            {l | l ∈ stdSimplex ℝ (Fin 2) ∧ typeI Pm (convComb h l) ≤ α})) ∧
      (α ≤ 1 / 2 → ∀ nm : ℕ, 1 ≤ nm →
        ∀ (Omega : Type) [MeasurableSpace Omega] (μ : Measure Omega), IsProbabilityMeasure μ →
        ∀ Xm : Fin nm → Omega → EuclideanSpace ℝ (Fin d), (∀ i, Measurable (Xm i)) →
          iIndepFun Xm μ → (∀ i, μ.map (Xm i) = Pm) →
          μ {ω | ¬ ∀ lam ∈ stdSimplex ℝ (Fin 2),
              empTypeI Finset.univ (fun i => Xm i ω) (convComb h lam) < α →
              α ≤ typeII Pp (convComb h lam) -
                sInf ((fun l => typeII Pp (convComb h l)) ''
                  {l | l ∈ stdSimplex ℝ (Fin 2) ∧ typeI Pm (convComb h l) ≤ α})} ≤
            1 - ENNReal.ofReal (min α (1 / 4))) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let z : E := 0
  let v : E := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1
  let h : Fin 2 → E → ℝ := fun j x => if j = 0 then -1 else if x = z then 1 else -1
  let P : Measure E := ENNReal.ofReal α • Measure.dirac z + ENNReal.ofReal (1-α) • Measure.dirac v
  have prob : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hα.1.le (sub_nonneg.mpr hα.2.le)]
    simp⟩
  have hv : v ≠ z := by
    intro he
    have := congrArg (fun x : E => x (⟨0, by omega⟩ : Fin d)) he
    simpa [v, z, EuclideanSpace.single_apply] using this
  have score (l : Fin 2 → ℝ) (hl : l ∈ stdSimplex ℝ (Fin 2)) (x : E) :
      convComb h l x = if x = z then l 1 - l 0 else -1 := by
    have es := hl.2
    rw [Fin.sum_univ_two] at es
    by_cases hx : x = z <;> simp [convComb, h, Fin.sum_univ_two, hx] <;> linarith
  have risk (l : Fin 2 → ℝ) (hl : l ∈ stdSimplex ℝ (Fin 2)) :
      typeI P (convComb h l) = if l 0 ≤ l 1 then α else 0 := by
    have se : {x | 0 ≤ convComb h l x} = if l 0 ≤ l 1 then {z} else ∅ := by
      ext x
      by_cases hx : x = z <;> by_cases hc : l 0 ≤ l 1 <;>
        simp [hx, hc, score l hl, sub_nonneg]
    unfold typeI
    rw [se]
    split_ifs <;> simp [P, Measure.dirac_apply, hv, hα.1.le]
  let a : Fin 2 → ℝ := ![0,1]
  have ha : a ∈ stdSimplex ℝ (Fin 2) := by
    constructor
    · intro i
      fin_cases i <;> norm_num [a]
    · norm_num [a, Fin.sum_univ_two]
  have ii (l : Fin 2 → ℝ) (hl : l ∈ stdSimplex ℝ (Fin 2)) :
      typeII (Measure.dirac z) (convComb h l) = if l 1 ≤ l 0 then 1 else 0 := by
    unfold typeII
    by_cases hc : l 1 ≤ l 0 <;> simp [Measure.dirac_apply, score l hl, hc, sub_nonpos]
  have infle : sInf ((fun l => typeII (Measure.dirac z) (convComb h l)) ''
      {l | l ∈ stdSimplex ℝ (Fin 2) ∧ typeI P (convComb h l) ≤ α}) ≤ 0 := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨l, _, rfl⟩
      exact ENNReal.toReal_nonneg
    · refine ⟨a, ⟨ha, ?_⟩, ?_⟩
      · simp [risk a ha, a]
      · simp [ii a ha, a]
  refine ⟨h, P, Measure.dirac z, ?_, prob, inferInstance, ?_, ?_, ?_⟩
  · intro j
    constructor
    · by_cases hj : j = 0
      · simp only [h, hj, if_true]; exact measurable_const
      · simp only [h, hj, if_false]
        exact Measurable.ite (measurableSet_singleton z) measurable_const measurable_const
    · intro x
      simp only [h]
      split_ifs <;> norm_num
  · refine ⟨![1,0], ?_, ?_⟩
    · constructor
      · intro i
        fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_two]
    · intro x
      norm_num [convComb, Fin.sum_univ_two, h]
  · intro l hl hlt
    rw [risk l hl] at hlt
    have hc : ¬ l 0 ≤ l 1 := by intro e; simp [e] at hlt
    rw [ii l hl, if_pos (le_of_lt (lt_of_not_ge hc))]
    linarith [hα.2]
  · intro hhalf nm hnm Ω m μ hμ Xm hm hi hlaw
    let hits (ω : Ω) := Finset.univ.filter (fun i => Xm i ω = z)
    let bad := {ω : Ω | ((hits ω).card : ℝ) / nm < α}
    refine le_trans (measure_mono (t := bad) ?_) ?_
    · intro ω hbad
      by_contra hn
      apply hbad
      intro l hl hemp
      have hlt : l 1 < l 0 := by
        by_contra! hc
        have hfilter : (Finset.univ.filter fun i => 0 ≤ convComb h l (Xm i ω)) = hits ω := by
          ext i
          by_cases he : Xm i ω = z <;> simp [hits, score l hl, he, sub_nonneg, hc]
        simp only [empTypeI, hfilter, Finset.card_univ, Fintype.card_fin] at hemp
        exact hn hemp
      rw [ii l hl, if_pos hlt.le]
      linarith [hα.2]
    · let C (s : Finset (Fin nm)) (i : Fin nm) : Set E := if i ∈ s then {z} else {z}ᶜ
      have mC s i : MeasurableSet (C s i) := by
        dsimp [C]; split <;> measurability
      have rect (s : Finset (Fin nm)) :
          hits ⁻¹' {s} = ⋂ i ∈ Finset.univ, Xm i ⁻¹' C s i := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_univ,
          forall_const]
        constructor
        · intro he i
          by_cases hi : i ∈ s
          · simpa [C, hi] using (Finset.mem_filter.mp (he ▸ hi : i ∈ hits ω)).2
          · simp [C, hi]
            intro hx
            apply hi
            rw [← he]
            simp [hits,hx]
        · intro hh
          ext i
          specialize hh i
          by_cases hi : i ∈ s <;> simpa [C, hi, hits] using hh
      have mf s : MeasurableSet (hits ⁻¹' {s}) := by
        rw [rect]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hm i) (mC s i)
      let weight (k : ℕ) := ENNReal.ofReal α ^ k * ENNReal.ofReal (1-α) ^ (nm-k)
      have fiber (s : Finset (Fin nm)) : μ (hits ⁻¹' {s}) = weight s.card := by
        rw [rect, hi.measure_inter_preimage_eq_mul _ (fun i _ => mC s i)]
        have marginal (i) : μ (Xm i ⁻¹' C s i) =
            if i ∈ s then ENNReal.ofReal α else ENNReal.ofReal (1-α) := by
          rw [← Measure.map_apply (hm i) (mC s i), hlaw]
          by_cases hi : i ∈ s <;> simp [P,C,hi,Measure.dirac_apply,hv]
        simp_rw [marginal]
        simp [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff,
          Finset.card_sdiff_of_subset (Finset.subset_univ _),weight]
      let cnt := fun ω => (hits ω).card
      let F (j : ℕ) := Finset.univ.powersetCard j (α := Fin nm)
      have pre (j : ℕ) : cnt ⁻¹' {j} = hits ⁻¹' (↑(F j) : Set _) := by
        ext ω; simp [cnt,F]
      have mc j : MeasurableSet (cnt ⁻¹' {j}) := by
        rw [pre, ← Finset.set_biUnion_preimage_singleton]
        exact (F j).finite_toSet.measurableSet_biUnion fun s _ => mf s
      have law j : μ (cnt ⁻¹' {j}) = nm.choose j * weight j := by
        rw [pre, ← sum_measure_preimage_singleton _ (fun s _ => mf s)]
        calc
          _ = ∑ _s ∈ F j, weight j := Finset.sum_congr rfl fun s hs => by
            rw [fiber, (Finset.mem_powersetCard.mp hs).2]
          _ = _ := by simp [F,Finset.card_powersetCard,nsmul_eq_mul]
      let J := (Finset.range (nm+1)).filter fun j : ℕ => nm*α ≤ (j : ℝ)
      have hc : bad = (cnt ⁻¹' (↑J : Set ℕ))ᶜ := by
        ext ω
        have hn : (0:ℝ) < nm := by exact_mod_cast (show 0 < nm by omega)
        have hk : cnt ω < nm+1 := by
          have := Finset.card_le_univ (hits ω)
          simpa [cnt,Nat.lt_succ_iff] using this
        simp [bad,cnt,J,show (hits ω).card ≤ nm from Nat.lt_succ_iff.mp hk, div_lt_iff₀ hn,mul_comm]
      have mj : MeasurableSet (cnt ⁻¹' (↑J : Set ℕ)) := by
        rw [← Finset.set_biUnion_preimage_singleton]
        exact J.finite_toSet.measurableSet_biUnion fun j _ => mc j
      rw [hc, measure_compl mj (measure_ne_top _ _), measure_univ,
        ← sum_measure_preimage_singleton J (fun j _ => mc j)]
      apply tsub_le_tsub_left
      have tail (n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
          min q (1 / 4) ≤ binomTail n q (n * q) := by
        classical
        have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have ht : 0 < n * q := mul_pos hn' hq0
        by_cases hs : n * q ≤ 1
        · let p := fun j => (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j)
          have total : ∑ j ∈ Finset.range (n+1), p j = 1 := by
            have e := add_pow q (1-q) n
            rw [show q + (1-q) = 1 by ring, one_pow] at e
            rw [e]
            exact Finset.sum_congr rfl fun j _ => by dsimp [p]; ring
          have split := Finset.sum_filter_add_sum_filter_not (Finset.range (n+1))
            (fun j : ℕ => n * q ≤ (j : ℝ)) p
          have hset : (Finset.range (n+1)).filter (fun j : ℕ => ¬ n*q ≤ (j : ℝ)) = {0} := by
            ext j
            cases j with
            | zero => simp [ht]
            | succ j =>
              have hj : (1:ℝ) ≤ (j.succ : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
              simp [show n*q ≤ (j:ℝ)+1 by simpa using hs.trans hj]
          rw [total, hset, Finset.sum_singleton] at split
          have hb : (1-q)^n ≤ 1-q := by
            simpa using pow_le_pow_of_le_one (by linarith : 0 ≤ 1-q) (by linarith : 1-q ≤ 1) hn
          unfold binomTail
          apply (min_le_left _ _).trans
          simp [p] at split
          linarith
        · let B := bernsteinPolynomial ℝ
          let T (r k : ℕ) := 1 - ∑ i ∈ Finset.range (k+1), B r i
          have der (r k : ℕ) : (T r k).derivative = (r : Polynomial ℝ) * B (r-1) k := by
            induction k with
            | zero => simp [T, B, bernsteinPolynomial.derivative_zero]
            | succ k ih =>
              have e : T r (k+1) = T r k - B r (k+1) := by simp [T, Finset.sum_range_succ]; ring
              rw [e, Polynomial.derivative_sub, ih, bernsteinPolynomial.derivative_succ]
              dsimp [B]
              ring
          have ev (r i : ℕ) (x : ℝ) : (B r i).eval x =
              (r.choose i : ℝ) * x^i * (1-x)^(r-i) := by simp [B, bernsteinPolynomial]
          have hd (r k : ℕ) (x : ℝ) : HasDerivAt (fun y => (T r k).eval y)
              ((r : ℝ) * (B (r-1) k).eval x) x := by
            simpa [der] using (T r k).hasDerivAt x
          have mono (r k : ℕ) : MonotoneOn (fun x => (T r k).eval x) (Set.Icc 0 1) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            · exact fun x _ => (hd r k x).continuousAt.continuousWithinAt
            · exact fun x _ => (hd r k x).differentiableAt.differentiableWithinAt
            · intro x hx
              rw [interior_Icc] at hx
              rw [(hd r k x).deriv, ev]
              have h := hx.1.le
              have h' := sub_nonneg.mpr hx.2.le
              positivity
          have pas (r j : ℕ) : B (r+1) (j+1) = Polynomial.X * B r j +
              (1-Polynomial.X) * B r (j+1) := by
            by_cases hj : j < r
            · simp only [B, bernsteinPolynomial, Nat.choose_succ_succ', Nat.cast_add,
                Nat.add_sub_add_right, pow_succ Polynomial.X]
              rw [show r-j = r-(j+1)+1 by omega, pow_succ]
              ring
            · have h : r < j+1 := by omega
              simp [B, bernsteinPolynomial, Nat.choose_succ_succ', Nat.choose_eq_zero_of_lt h,
                pow_succ Polynomial.X]
              ring
          have next (r k : ℕ) : T (r+1) k = T r k + Polynomial.X * B r k := by
            induction k with
            | zero =>
              simp [T, B, bernsteinPolynomial, pow_succ]
              ring
            | succ k ih =>
              have step (s : ℕ) : T s (k+1) = T s k - B s (k+1) := by
                simp only [T, Finset.sum_range_succ]; ring
              rw [step, step, ih, pas]; ring
          have base (k : ℕ) (hk : 1 ≤ k) : 1/4 ≤ (T (k+1) k).eval ((k:ℝ)/(k+1)) := by
            have tot := bernsteinPolynomial.sum ℝ (k+1)
            rw [Finset.sum_range_succ] at tot
            have e : T (k+1) k = B (k+1) (k+1) := by
              dsimp [T,B]; linear_combination -tot
            rw [e, ev]
            simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
            have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
            have hp : (0:ℝ) < k+1 := by positivity
            have h := one_add_mul_self_le_rpow_one_add
              (s := -(1/((k:ℝ)+1))) (p := ((k:ℝ)+1)/2)
              (by have := (div_le_one hp).2 (show (1:ℝ) ≤ k+1 by linarith); linarith)
              (by linarith)
            rw [show 1 + ((k:ℝ)+1)/2 * -(1/(k+1)) = 1/2 by field_simp; ring,
                show 1 + -(1/((k:ℝ)+1)) = (k:ℝ)/(k+1) by field_simp; ring] at h
            have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) h
            simp only [← sq] at hsq
            rw [← Real.rpow_mul_natCast (by positivity) _ 2,
              show (((k:ℝ)+1)/2)*(2:ℕ) = ((k+1:ℕ):ℝ) by push_cast; ring,
              Real.rpow_natCast] at hsq
            linarith
          have mode (s j : ℕ) (hj : j < s) (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1)
              (hm : ((s:ℝ)+1)*p ≤ j+1) : (B s (j+1)).eval p ≤ (B s j).eval p := by
            have hc' : (s.choose (j+1):ℝ)*((j:ℝ)+1) = (s.choose j:ℝ)*((s:ℝ)-j) := by
              have he := (show ((s.choose (j+1) * (j+1) : ℕ):ℝ) =
                ((s.choose j * (s-j) : ℕ):ℝ) from by rw [Nat.choose_succ_right_eq])
              simpa [Nat.cast_sub hj.le] using he
            have hcoef : (s.choose (j+1):ℝ)*p ≤ (s.choose j:ℝ)*(1-p) := by
              apply le_of_mul_le_mul_right (a := (j:ℝ)+1) _ (by positivity)
              nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (s.choose j)) (sub_nonneg.mpr hm),
                congrArg (fun a : ℝ => a*p) hc']
            rw [ev, ev, pow_succ p, show s-j = s-(j+1)+1 by omega, pow_succ (1-p)]
            have h := mul_le_mul_of_nonneg_right hcoef
              (mul_nonneg (pow_nonneg hp j) (pow_nonneg (sub_nonneg.mpr hp'.le) (s-(j+1))))
            linarith only [show (s.choose (j+1):ℝ)*p*(p^j*(1-p)^(s-(j+1))) ≤
                (s.choose j:ℝ)*(1-p)*(p^j*(1-p)^(s-(j+1))) from h]
          have grow (s j : ℕ) (hj : j < s) :
              (T (s+1) (j+1)).eval (((j:ℝ)+1)/(s+1)) ≤
              (T (s+1+1) (j+1)).eval (((j:ℝ)+1)/(s+1+1)) := by
            let r : ℝ := s+1
            let k : ℝ := j+1
            let z := k/(r+1)
            let p (u : ℝ) := (k-u)/r
            let F (u : ℝ) := (T (s+1) (j+1)).eval (p u) + u * (B (s+1) (j+1)).eval (p u)
            have hr : 0 < r := by dsimp [r]; positivity
            have hk : 0 < k := by dsimp [k]; positivity
            have hkr : k < r := by dsimp [k,r]; exact_mod_cast Nat.succ_lt_succ hj
            have hz : 0 ≤ z := by dsimp [z]; positivity
            have pz : p z = z := by dsimp [p,z]; field_simp; ring
            have df (u : ℝ) : HasDerivAt F
                ((p u-u)*((B s j).eval (p u)-(B s (j+1)).eval (p u))) u := by
              have dp : HasDerivAt p (-1/r) u := by
                simpa [p] using ((hasDerivAt_id u).const_sub k).div_const r
              have dB := (B (s+1) (j+1)).hasDerivAt (p u)
              rw [bernsteinPolynomial.derivative_succ_aux] at dB
              have d := ((hd (s+1) (j+1) (p u)).comp u dp).add
                ((hasDerivAt_id u).mul (dB.comp u dp))
              apply d.congr_deriv
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.eval_mul,
                Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_sub,
                id_eq]
              rw [pas]
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
                Polynomial.eval_sub, Polynomial.eval_one]
              dsimp only [r,B,Function.comp_apply]
              field_simp <;> ring
            have mf : MonotoneOn F (Set.Icc 0 z) := by
              apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
              · exact fun u _ => (df u).continuousAt.continuousWithinAt
              · exact fun u _ => (df u).differentiableAt.differentiableWithinAt
              · intro u hu
                rw [interior_Icc] at hu
                have huz := (lt_div_iff₀ (by linarith : 0 < r+1)).mp hu.2
                have hup : u ≤ p u := (le_div_iff₀ hr).2 (by nlinarith)
                have hpu : p u < 1 := (div_lt_one hr).2 (by linarith [hu.1])
                have hmu : r*p u ≤ k := by dsimp [p]; rw [mul_div_cancel₀ _ hr.ne']; linarith [hu.1]
                rw [(df u).deriv]
                exact mul_nonneg (sub_nonneg.mpr hup)
                  (sub_nonneg.mpr (mode s j (by omega) (p u) (hu.1.le.trans hup) hpu hmu))
            have m := mf (Set.left_mem_Icc.mpr hz) (Set.right_mem_Icc.mpr hz) hz
            dsimp only [F] at m
            rw [pz, zero_mul, add_zero] at m
            rw [next (s+1) (j+1)]
            simpa [p,z,k,r] using m
          have grid (j r : ℕ) (hr : j+1+1 ≤ r) :
              1/4 ≤ (T r (j+1)).eval (((j:ℝ)+1)/r) := by
            induction r, hr using Nat.le_induction with
            | base => simpa using base (j+1) (by omega)
            | succ r hr ih =>
              obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
              exact ih.trans (by simpa using grow s j (by omega))
          let k := ⌈(n:ℝ)*q⌉₊-1
          have hk1 : 1 ≤ k := by
            have h : 1 < ⌈(n:ℝ)*q⌉₊ := Nat.lt_ceil.mpr (by simpa using lt_of_not_ge hs)
            dsimp [k]; omega
          have hceil : k+1 = ⌈(n:ℝ)*q⌉₊ := by dsimp [k] at *; omega
          have hkn : k+1 ≤ n := by
            rw [hceil]; apply Nat.ceil_le.mpr; nlinarith
          have hlt : (k:ℝ) < n*q := Nat.lt_ceil.mp (by omega)
          have htq := mono n k (a := (k:ℝ)/n) (b := q)
            (show (k:ℝ)/n ∈ Set.Icc 0 1 from ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast (show k ≤ n by omega))⟩)
            (show q ∈ Set.Icc 0 1 from ⟨hq0.le, by linarith⟩)
            ((div_le_iff₀ hn').2 (by linarith))
          have hgrid : 1/4 ≤ (T n k).eval ((k:ℝ)/n) := by
            obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
            simpa [hj] using grid j n (by omega)
          apply (min_le_right _ _).trans ((hgrid.trans htq).trans (le_of_eq ?_))
          let f := fun i => (B n i).eval q
          have split := Finset.sum_filter_add_sum_filter_not (Finset.range (n+1))
            (fun j : ℕ => n*q ≤ (j:ℝ)) f
          have comp : (Finset.range (n+1)).filter (fun j : ℕ => ¬ n*q ≤ (j:ℝ)) = Finset.range (k+1) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, not_le, ← Nat.lt_ceil, ← hceil]
            omega
          have tot : ∑ i ∈ Finset.range (n+1), f i = 1 := by
            simpa [f,B,Polynomial.eval_finsetSum] using congrArg (Polynomial.eval q) (bernsteinPolynomial.sum ℝ n)
          rw [comp,tot] at split
          change (T n k).eval q = binomTail n q (n*q)
          unfold binomTail
          simp only [T, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
          dsimp only [f] at split
          simp only [ev] at split ⊢
          linarith only [split]
      refine (ENNReal.ofReal_le_ofReal (tail nm hnm α hα.1 hhalf)).trans (le_of_eq ?_)
      unfold binomTail
      have hnq : 0 ≤ 1-α := sub_nonneg.mpr hα.2.le
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg hα.1.le _)) (pow_nonneg hnq _))]
      apply Finset.sum_congr rfl
      intro j _
      rw [law]
      simp [weight, ENNReal.ofReal_mul, ENNReal.ofReal_pow, hα.1.le, hnq,mul_assoc]

end NeymanPearsonClassification
