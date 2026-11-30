-- Prove2me | solution 1 for SeqDiagnosis.BeliefRecon.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:29.304113+00:00
-- url     : https://prove2.me/submissions/f9da1445-bb4a-4e15-9529-348df9363b83

import Mathlib
import Definitions.hex_4a.hex_ad.Def_SeqDiagnosis_BeliefRecon_Supplement_Critical

open SeqDiagnosis
open SeqDiagnosis.BeliefRecon
open SeqDiagnosis.BeliefRecon.Supplement

/-- Theorem 3 (corrected: the degree of confusion in the first clause is taken over every
`x ∈ ℝʳ`): infinite horizon, uniform prior, zero-one costs with delay cost `c`. -/
theorem solution {Y : Type*} [MeasurableSpace Y] {N p r : ℕ}
    (M : Model Y N p) (hS : M.Standing) (hETM : M.ETM)
    (R : Matrix (Fin N) (Fin r) ℝ) (P : Matrix (Fin r) (Fin p) ℝ)
    (hRP : M.Bmat = R * P) (hR : R.rank = r) (hP : P.rank = r)
    (c : ℝ) (hc : 0 ≤ c) (hns : 2 ≤ confusion M R P) :
    ((((confusionAll M R P : ℕ) : ℝ) - 1) / (confusionAll M R P : ℝ) < c →
      ∃ tc : ℕ, IsCriticalTime M (zeroOne N c) (uniformPrior N) tc) ∧
    ((N : ℝ) / ((N : ℝ) + 1) ≤ c → IsCriticalTime M (zeroOne N c) (uniformPrior N) 0) := by
      set C := zeroOne N c with hCdef
      have hf0 : ∀ y, 0 < M.f 0 y := hS.2.1
      set L : Fin (N+1) → Y → ℝ := fun i y => Fin.cases (motive := fun _ => ℝ) 0
        (fun k => M.normConst (M.beta k) + M.beta k ⬝ᵥ M.h y) i with hLdef
      have hfL : ∀ i y, M.f i y = M.f 0 y * Real.exp (L i y) := by
        intro i y
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [L]
        · simp only [L, Fin.cases_succ]
          exact hETM k y
      have hfpos : ∀ i y, 0 < M.f i y := by
        intro i y
        rw [hfL]
        exact mul_pos (hf0 y) (Real.exp_pos _)
      -- stop value
      have hstop : ∀ (q : Fin (N+1) → ℝ) j, stopValue C j q = ∑ i, q i - q j := by
        intro q j
        have : ∀ i, q i * C.a i j = q i - if i = j then q i else 0 := by
          intro i
          simp only [C, zeroOne]
          split_ifs <;> ring
        simp only [stopValue, this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
      have hbnn : ∀ q : Fin (N+1) → ℝ, (∀ i, 0 ≤ q i) → ∀ y i, 0 ≤ bayes M.f q y i := by
        intro q hq y i
        exact div_nonneg (mul_nonneg (hq i) (hfpos i y).le)
          (Finset.sum_nonneg fun k _ => mul_nonneg (hq k) (hfpos k y).le)
      have hvnn : ∀ k (q : Fin (N+1) → ℝ), (∀ i, 0 ≤ q i) → 0 ≤ valueToGo M C k q := by
        intro k
        induction k with
        | zero =>
          intro q hq
          simp only [valueToGo, termValue]
          refine Finset.le_inf' _ _ (fun j _ => ?_)
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (by simp only [C, zeroOne]; split_ifs <;> norm_num)
        | succ k ih =>
          intro q hq
          simp only [valueToGo]
          refine le_min ?_ ?_
          · simp only [termValue]
            refine Finset.le_inf' _ _ (fun j _ => ?_)
            exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (by simp only [C, zeroOne]; split_ifs <;> norm_num)
          · simp only [waitValue]
            refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (by simp [C, zeroOne, hc])) ?_
            exact MeasureTheory.integral_nonneg fun y => mul_nonneg (ih _ (hbnn q hq y))
              (Finset.sum_nonneg fun k _ => mul_nonneg (hq k) (hfpos k y).le)
      have hkey : ∀ q : Fin (N+1) → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ∀ j, 1 - q j ≤ c →
          termValue C q ≤ waitValue M C (valueInf M C) q := by
        intro q hq hq1 j hj
        have hint : 0 ≤ ∫ y, valueInf M C (bayes M.f q y) * (∑ i, q i * M.f i y) ∂M.μ :=
          MeasureTheory.integral_nonneg fun y => mul_nonneg
            (Real.iInf_nonneg fun k => hvnn k _ (hbnn q hq y))
            (Finset.sum_nonneg fun k _ => mul_nonneg (hq k) (hfpos k y).le)
        have hcs : ∑ i, q i * C.c i = c := by
          simp only [C, zeroOne]
          rw [← Finset.sum_mul, hq1, one_mul]
        calc termValue C q ≤ stopValue C j q := Finset.inf'_le _ (Finset.mem_univ j)
          _ = 1 - q j := by rw [hstop, hq1]
          _ ≤ c := hj
          _ ≤ waitValue M C (valueInf M C) q := by
            simp only [waitValue]; rw [hcs]; linarith
      have hWpos : ∀ i (ys : List Y), 0 < (ys.map (M.f i)).prod := by
        intro i ys
        induction ys with
        | nil => simp
        | cons y ys ih => simp only [List.map_cons, List.prod_cons]; exact mul_pos (hfpos i y) ih
      have hbel : ∀ (θ : Fin (N+1) → ℝ), (∀ i, 0 < θ i) → ∑ i, θ i = 1 → ∀ ys : List Y,
          belief M.f θ ys = fun i => θ i * (ys.map (M.f i)).prod /
            ∑ k, θ k * (ys.map (M.f k)).prod := by
        intro θ hθ hθ1 ys
        induction ys generalizing θ with
        | nil => funext i; simp [belief, hθ1]
        | cons y ys ih =>
          have hZ : 0 < ∑ i, θ i * M.f i y :=
            Finset.sum_pos (fun i _ => mul_pos (hθ i) (hfpos i y)) Finset.univ_nonempty
          have hb : belief M.f θ (y :: ys) = belief M.f (bayes M.f θ y) ys := rfl
          have hbpos : ∀ i, 0 < bayes M.f θ y i := fun i => div_pos (mul_pos (hθ i) (hfpos i y)) hZ
          have hb1 : ∑ i, bayes M.f θ y i = 1 := by
            simp only [bayes]; rw [← Finset.sum_div, div_self hZ.ne']
          rw [hb, ih _ hbpos hb1]
          funext i
          simp only [bayes, List.map_cons, List.prod_cons]
          have : ∀ k, θ k * M.f k y / (∑ i, θ i * M.f i y) * (ys.map (M.f k)).prod
              = θ k * (M.f k y * (ys.map (M.f k)).prod) / (∑ i, θ i * M.f i y) := by
            intro k; ring
          simp_rw [this, ← Finset.sum_div]
          rw [div_div_div_cancel_right₀ hZ.ne']
      have hW : ∀ i (ys : List Y), (ys.map (M.f i)).prod
          = (ys.map (M.f 0)).prod * Real.exp ((ys.map (L i)).sum) := by
        intro i ys
        induction ys with
        | nil => simp
        | cons y ys ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add, ih]
          rw [hfL i y]; ring
      have hlin : ∀ (a : ℝ) (b : Fin p → ℝ) (ys : List Y),
          (ys.map (fun y => a + b ⬝ᵥ M.h y)).sum = (ys.length : ℝ) * a + b ⬝ᵥ (ys.map M.h).sum := by
        intro a b ys
        induction ys with
        | nil => simp
        | cons y ys ih =>
          simp only [List.map_cons, List.sum_cons, ih, List.length_cons, dotProduct_add]
          push_cast; ring
      have hrow : ∀ k, (R * P) k = M.beta k := by
        intro k; rw [← hRP]; rfl
      have hE : ∀ ys : List Y, 1 ≤ ys.length → ∀ i, (ys.map (L i)).sum
          = (ys.length : ℝ) * gExp M R P i ((ys.length : ℝ)⁻¹ • (P.mulVec (ys.map M.h).sum)) := by
        intro ys hlen i
        have ht : (ys.length : ℝ) ≠ 0 := by positivity
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [L, gExp]
        · have hL : L k.succ = fun y => M.normConst (M.beta k) + M.beta k ⬝ᵥ M.h y := by
            funext y; simp [L]
          rw [hL, hlin]
          simp only [gExp, Fin.cases_succ, betaZero, hrow, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            Pi.smul_apply, smul_eq_mul]
          have : ((R * P).mulVec (ys.map M.h).sum) k = M.beta k ⬝ᵥ (ys.map M.h).sum := by
            rw [← hrow]; rfl
          rw [this]
          field_simp
      set n := confusionAll M R P with hndef
      have hmult_le : ∀ x, multiplicity M R P x ≤ n := by
        intro x
        refine le_csSup ⟨N+1, ?_⟩ ⟨x, rfl⟩
        rintro _ ⟨y, rfl⟩
        refine Finset.sup_le (fun i _ => (Finset.card_filter_le _ _).trans ?_)
        simp
      have htie : ∀ (S : Finset (Fin (N+1))) x i0, i0 ∈ S →
          (∀ i ∈ S, gExp M R P i x = gExp M R P i0 x) → S.card ≤ n := by
        intro S x i0 hi0 hall
        refine le_trans ?_ (hmult_le x)
        refine le_trans (Finset.card_le_card
          (t := Finset.univ.filter fun j => gExp M R P j x = gExp M R P i0 x) ?_) ?_
        · intro i hi; simp [hall i hi]
        · exact Finset.le_sup (f := fun i => (Finset.univ.filter fun j =>
            gExp M R P j x = gExp M R P i x).card) (Finset.mem_univ i0)
      have hg0 : ∀ i x, gExp M R P i x = gExp M R P i 0 + eRow R i x := by
        intro i x
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [gExp, eRow]
        · simp [gExp, eRow]
      have headd : ∀ i (x y : Fin r → ℝ), eRow R i (x + y) = eRow R i x + eRow R i y := by
        intro i x y
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [eRow]
        · simp [eRow, Matrix.mulVec_add]
      have hesmul : ∀ i (a : ℝ) (x : Fin r → ℝ), eRow R i (a • x) = a * eRow R i x := by
        intro i a x
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [eRow]
        · simp [eRow, Matrix.mulVec_smul]
      have hS1 : ∀ S : Finset (Fin (N+1)), ∃ ε > 0, n < S.card → ∀ x : Fin r → ℝ,
          ∃ i ∈ S, ∃ i' ∈ S, ε ≤ |gExp M R P i x - gExp M R P i' x| := by
        intro S
        by_cases hcard : n < S.card
        swap
        · exact ⟨1, one_pos, fun h => absurd h hcard⟩
        obtain ⟨i0, hi0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
        let ℓ : (Fin r → ℝ) →ₗ[ℝ] (Fin (N+1) → ℝ) :=
          { toFun := fun x i => if i ∈ S then eRow R i x - eRow R i0 x else 0
            map_add' := fun x y => by
              funext i
              simp only [Pi.add_apply, headd]
              split_ifs <;> ring
            map_smul' := fun a x => by
              funext i
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hesmul]
              split_ifs <;> ring }
        let pt : Fin (N+1) → ℝ := fun i => if i ∈ S then -(gExp M R P i 0 - gExp M R P i0 0) else 0
        have hclosed : IsClosed ((LinearMap.range ℓ : Submodule ℝ (Fin (N+1) → ℝ)) :
            Set (Fin (N+1) → ℝ)) :=
          Submodule.closed_of_finiteDimensional _
        have hpt : pt ∉ ((LinearMap.range ℓ : Submodule ℝ (Fin (N+1) → ℝ)) :
            Set (Fin (N+1) → ℝ)) := by
          rintro ⟨x, hx⟩
          apply absurd (htie S x i0 hi0 ?_) (not_le.mpr hcard)
          intro i hi
          have := congrFun hx i
          simp only [ℓ, pt, LinearMap.coe_mk, AddHom.coe_mk, hi, if_true] at this
          rw [hg0 i x, hg0 i0 x]; linarith
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl pt hpt
        refine ⟨ε, hε, fun _ x => ?_⟩
        by_contra hcon
        push Not at hcon
        have hin : ℓ x ∈ Metric.ball pt ε := by
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
          intro i
          simp only [ℓ, pt, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Real.norm_eq_abs]
          split_ifs with hi
          · have := hcon i hi i0 hi0
            rw [hg0 i x, hg0 i0 x] at this
            have e : eRow R i x - eRow R i0 x - -(gExp M R P i 0 - gExp M R P i0 0)
                = (gExp M R P i 0 + eRow R i x) - (gExp M R P i0 0 + eRow R i0 x) := by ring
            rw [e]; exact this
          · simpa using hε
        exact hball hin ⟨x, rfl⟩
      choose ε hεpos hεP using hS1
      set δ := Finset.univ.inf' Finset.univ_nonempty ε with hδdef
      have hδpos : 0 < δ := (Finset.lt_inf'_iff _).2 (fun S _ => hεpos S)
      have hδle : ∀ S, δ ≤ ε S := fun S => Finset.inf'_le _ (Finset.mem_univ S)
      have hu : ∀ i, 0 < uniformPrior N i := fun i => by simp only [uniformPrior]; positivity
      have hu1 : ∑ i, uniformPrior N i = 1 := by simp [uniformPrior]; field_simp
      have hbelU := hbel _ hu hu1
      have hqnn : ∀ ys i, 0 ≤ belief M.f (uniformPrior N) ys i := by
        intro ys i; rw [hbelU]
        exact div_nonneg (mul_pos (hu i) (hWpos i ys)).le
          (Finset.sum_nonneg fun k _ => (mul_pos (hu k) (hWpos k ys)).le)
      have hq1 : ∀ ys, ∑ i, belief M.f (uniformPrior N) ys i = 1 := by
        intro ys; rw [hbelU]; simp only; rw [← Finset.sum_div, div_self]
        exact (Finset.sum_pos (fun k _ => mul_pos (hu k) (hWpos k ys)) Finset.univ_nonempty).ne'
      refine ⟨fun hcn => ?_, fun hcN => ?_⟩
      swap
      · intro ys hys
        have : ys = [] := List.eq_nil_of_length_eq_zero hys
        subst this
        refine hkey _ (hqnn []) (hq1 []) 0 ?_
        show 1 - uniformPrior N 0 ≤ c
        simp only [uniformPrior]
        have : (1:ℝ) - 1 / ((N:ℝ)+1) = N / ((N:ℝ)+1) := by field_simp; ring
        linarith
      · have hn : (1 - c) * (n:ℝ) < 1 := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · rw [h0]; simp
          · have hnpos : (0:ℝ) < n := by exact_mod_cast hpos
            rw [div_lt_iff₀ hnpos] at hcn; linarith
        set η := (1 - (1 - c) * n) / ((N:ℝ) + 1) with hηdef
        have hηpos : 0 < η := div_pos (by linarith) (by positivity)
        obtain ⟨m, hm⟩ := exists_nat_gt (-2 * Real.log η / δ)
        refine ⟨m + 1, fun ys hys => ?_⟩
        have hlen1 : 1 ≤ ys.length := by omega
        have htm : (ys.length : ℝ) = (m:ℝ) + 1 := by rw [hys]; push_cast; ring
        obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
          (fun i => gExp M R P i ((ys.length : ℝ)⁻¹ • (P.mulVec (ys.map M.h).sum))) Finset.univ_nonempty
        set t : ℝ := (ys.length : ℝ) with htdef
        set x := t⁻¹ • (P.mulVec (ys.map M.h).sum) with hxdef
        set g : Fin (N+1) → ℝ := fun i => gExp M R P i x with hgdef
        have hj' : ∀ i, g i ≤ g j := fun i => hj i (Finset.mem_univ _)
        set S := Finset.univ.filter (fun i => g j - g i < δ / 2) with hSdef
        have hScard : S.card ≤ n := by
          by_contra hcon
          push Not at hcon
          obtain ⟨i, hi, i', hi', hle⟩ := hεP S hcon x
          simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
          have h1 := hj' i
          have h2 := hj' i'
          have := hδle S
          have : |g i - g i'| < δ := by rw [abs_lt]; constructor <;> linarith
          linarith
        refine hkey _ (hqnn ys) (hq1 ys) j ?_
        have hq : belief M.f (uniformPrior N) ys j = Real.exp (t * g j) / ∑ k, Real.exp (t * g k) := by
          rw [hbelU]
          simp only
          have hWk : ∀ k, uniformPrior N k * (ys.map (M.f k)).prod
              = (uniformPrior N 0 * (ys.map (M.f 0)).prod) * Real.exp (t * g k) := by
            intro k
            rw [hW k ys, hE ys hlen1 k]
            rw [mul_assoc]; rfl
          rw [Finset.sum_congr rfl (fun k _ => hWk k), hWk j, ← Finset.mul_sum]
          rw [mul_div_mul_left _ _ (mul_pos (hu 0) (hWpos 0 ys)).ne']
        set Sg := ∑ k, Real.exp (t * (g k - g j)) with hSgdef
        have hsum : ∑ k, Real.exp (t * g k) = Real.exp (t * g j) * Sg := by
          rw [hSgdef, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Real.exp_add]; ring_nf
        have hSgpos : 0 < Sg := Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
        have hejpos : 0 < Real.exp (t * g j) := Real.exp_pos _
        have hSgbound : (1 - c) * Sg ≤ 1 := by
          rcases le_or_gt 1 c with hc1 | hc1
          · nlinarith
          · have ht0 : 0 ≤ t := by positivity
            have hterm : ∀ k, Real.exp (t * (g k - g j)) ≤
                (if k ∈ S then 1 else 0) + Real.exp (-(t * δ / 2)) := by
              intro k
              by_cases hk : k ∈ S
              · rw [if_pos hk]
                have : t * (g k - g j) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith [hj' k])
                have := Real.exp_le_one_iff.mpr this
                linarith [Real.exp_pos (-(t * δ / 2))]
              · rw [if_neg hk, zero_add]
                simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
                apply Real.exp_le_exp.mpr
                nlinarith
            have hSg_le : Sg ≤ S.card + ((N:ℝ)+1) * Real.exp (-(t * δ / 2)) := by
              calc Sg ≤ ∑ k, ((if k ∈ S then (1:ℝ) else 0) + Real.exp (-(t * δ / 2))) :=
                    Finset.sum_le_sum fun k _ => hterm k
                _ = S.card + ((N:ℝ)+1) * Real.exp (-(t * δ / 2)) := by
                  rw [Finset.sum_add_distrib, Finset.sum_boole]; simp [hSdef]
            have hexp : Real.exp (-(t * δ / 2)) < η := by
              rw [← Real.exp_log hηpos]; apply Real.exp_lt_exp.mpr
              rw [div_lt_iff₀ hδpos] at hm
              rw [htm]; nlinarith
            have hScardR : (S.card:ℝ) ≤ n := by exact_mod_cast hScard
            have h1c : 0 < 1 - c := by linarith
            have hNη : ((N:ℝ)+1) * η = 1 - (1 - c) * n := by rw [hηdef]; field_simp
            have hNe : ((N:ℝ)+1) * Real.exp (-(t * δ / 2)) ≤ 1 - (1-c) * n := by
              rw [← hNη]; exact mul_le_mul_of_nonneg_left hexp.le (by positivity)
            have h1c' : 1 - c ≤ 1 := by linarith
            calc (1 - c) * Sg ≤ (1 - c) * (S.card + ((N:ℝ)+1) * Real.exp (-(t * δ / 2))) :=
                  mul_le_mul_of_nonneg_left hSg_le h1c.le
              _ ≤ (1-c) * n + 1 * (((N:ℝ)+1) * Real.exp (-(t * δ / 2))) := by
                  rw [mul_add]; apply add_le_add (mul_le_mul_of_nonneg_left hScardR h1c.le)
                  exact mul_le_mul_of_nonneg_right h1c' (by positivity)
              _ ≤ 1 := by linarith
        rw [hq, hsum]
        rw [show Real.exp (t * g j) / (Real.exp (t * g j) * Sg) = 1 / Sg by field_simp]
        rw [sub_le_comm, le_div_iff₀ hSgpos]; linarith
