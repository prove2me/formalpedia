-- Prove2me | solution 1 for StationaryBipMatching.independent_stationary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:16:45.447763+00:00
-- url     : https://prove2.me/submissions/ec92b409-397a-45b0-8bff-a4650bd16785

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Finset DynStochMatching.Reward StationaryBipMatching
open scoped ENNReal

private lemma birth_death {m k : ℕ} (M : Market m k) (x : LPSol m k)
    (hx : M.onFeasible x) (i : Fin m) :
    0 < x.abandon i ∧ (x.abandon i / M.patience i) *
      (M.patience i + ∑ j, M.onRate j * M.pOn x i j) = M.offRate i := by
  obtain ⟨⟨flow,_,hedge,hab⟩,hprop⟩ := hx
  have ha : 0 < x.abandon i := by
    by_contra! hn
    have hzero := le_antisymm hn (hab i)
    have hj (j : Fin k) : x.edge i j = 0 := by
      have h := hprop i j
      rw [hzero,zero_div] at h
      exact le_antisymm (by simpa using (div_le_iff₀ (M.onRate_pos j)).mp h) (hedge i j)
    have h := flow i
    simp [hzero,hj] at h
    linarith [M.offRate_pos i]
  refine ⟨ha,?_⟩
  rw [mul_add,mul_sum]
  convert flow i using 1
  congr 1
  · field_simp [(M.patience_pos i).ne']
  · apply sum_congr rfl; intro j _
    unfold Market.pOn
    field_simp [ha.ne',(M.patience_pos i).ne',(M.onRate_pos j).ne']

private lemma balance_of_reversible {S : Type} [DecidableEq S] {c : ℕ}
    (J : JumpSystem S c) (π : S → ℝ)
    (rev : ∀ z s, π z * flowRate J z s = π s * flowRate J s z) (s : S) :
    HasSum (fun z => π z * flowRate J z s) (π s * outRate J s) := by
  classical
  simp_rw [rev _ s]
  apply HasSum.mul_left
  unfold flowRate outRate
  apply hasSum_sum
  intro a _
  by_cases he : J.next s a = s
  · simp [he,eq_comm (a := s)]
  · rw [if_pos he]
    apply HasSum.congr_fun (hasSum_ite_eq (J.next s a) (max 0 (J.rate s a)))
    intro z
    by_cases h : z = J.next s a
    · subst z; simp [Ne.symm he]
    · simp [h,Ne.symm h]

private noncomputable def mass {m : ℕ} (r : Fin m → NNReal) (q : Fin m → ℕ) :=
  ∏ i, (poissonMeasure (r i)).real {q i}

private lemma mass_sum {m : ℕ} (r : Fin m → NNReal) : HasSum (mass r) 1 := by
  classical
  let μ := Measure.pi (fun i => poissonMeasure (r i))
  let p := μ.toPMF
  have one := p.hasSum_coe_one
  have h := ENNReal.hasSum_toReal (show (∑' x, p x) ≠ ⊤ by rw [one.tsum_eq]; simp)
  rw [← ENNReal.tsum_toReal_eq (fun i => p.apply_ne_top i),one.tsum_eq,ENNReal.toReal_one] at h
  apply HasSum.congr_fun h
  intro q
  simp [p,Measure.toPMF_apply,μ,mass,measureReal_def,ENNReal.toReal_prod]

private lemma mass_succ {m : ℕ} (r : Fin m → NNReal) (q : Fin m → ℕ) (i : Fin m) :
    mass r (Function.update q i (q i+1)) * (q i+1 : ℕ) = mass r q * (r i : ℝ) := by
  classical
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (poissonMeasure (r j)).real {q j}) (mem_univ i)]
  simp only [Function.update_self]
  have h : ∀ j ∈ univ.erase i, Function.update q i (q i+1) j = q j := by
    intro j hj; exact Function.update_of_ne (mem_erase.mp hj).1 _ _
  simp_rw [Finset.prod_congr rfl (fun j hj => congrArg (fun n : ℕ => (poissonMeasure (r j)).real {n}) (h j hj))]
  rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp


private abbrev up {m : ℕ} (q : Fin m → ℕ) (i : Fin m) := Function.update q i (q i+1)
private abbrev down {m : ℕ} (q : Fin m → ℕ) (i : Fin m) := Function.update q i (q i-1)

private lemma up_iff_down {m : ℕ} (q s : Fin m → ℕ) (i : Fin m) (hne : q ≠ s) :
    up q i = s ↔ down s i = q := by
  constructor
  · rintro rfl
    simp [down,up,Function.update_idem]
  · rintro rfl
    have h : s i ≠ 0 := by
      intro hz
      apply hne
      simp [down,hz]
    simp [up,down,Function.update_idem,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]

private lemma ind_flow {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (q s : Fin m → ℕ) (hne : q ≠ s) :
    flowRate (M.indSystem p) q s =
      ∑ i, ((if up q i = s then M.offRate i else 0) +
        (if down q i = s then (q i : ℝ) * (M.patience i + ∑ j, M.onRate j * p i j) else 0)) := by
  classical
  unfold flowRate
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m) (n := 2)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have hd : 0 ≤ (q i : ℝ) * (M.patience i + ∑ j, M.onRate j * p i j) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (M.patience_pos i).le
      (sum_nonneg fun j _ => mul_nonneg (M.onRate_pos j).le (hp i j)))
  simp only [Fin.sum_univ_two,Market.indSystem,Equiv.symm_apply_apply]
  simp [hne,up,down,max_eq_right hd,max_eq_right (M.offRate_pos i).le]

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.onFeasible x) :
    IsStationaryPMF (M.indSystem (M.pOn x))
        (fun q => ∏ i, (poissonMeasure (x.abandon i / M.patience i).toNNReal).real {q i}) := by
  classical
  let r := fun i => (x.abandon i / M.patience i).toNNReal
  have hpar (i : Fin m) : (r i : ℝ) = x.abandon i / M.patience i :=
    Real.coe_toNNReal _ (div_nonneg (hx.1.2.2.2 i) (M.patience_pos i).le)
  have hp (i j) : 0 ≤ M.pOn x i j := div_nonneg (div_nonneg (hx.1.2.2.1 i j) (M.onRate_pos j).le)
    (div_nonneg (hx.1.2.2.2 i) (M.patience_pos i).le)
  let d := fun i => M.patience i + ∑ j, M.onRate j * M.pOn x i j
  have pair (q s : Fin m → ℕ) (i : Fin m) (hne : q ≠ s) :
      mass r q * (if up q i = s then M.offRate i else 0) =
      mass r s * (if down s i = q then (s i : ℝ)*d i else 0) := by
    simp only [← up_iff_down q s i hne]
    split_ifs with h
    · subst s
      have hm := mass_succ r q i
      rw [hpar] at hm
      have hd := (birth_death M x hx i).2
      change _ = mass r (up q i) * ((Function.update q i (q i + 1) i : ℕ) * d i)
      rw [Function.update_self,← mul_assoc,hm,mul_assoc]
      rw [← hd]
    · simp
  refine ⟨fun q => prod_nonneg fun i _ => measureReal_nonneg, mass_sum r,?_⟩
  apply balance_of_reversible
  intro q s
  by_cases h : q = s
  · subst s; rfl
  rw [ind_flow M _ hp _ _ h,ind_flow M _ hp _ _ (Ne.symm h),mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  change mass r q * (_+_) = mass r s * (_+_)
  rw [mul_add (mass r q), mul_add (mass r s),add_comm]
  exact congrArg₂ (·+·) (pair s q i (Ne.symm h)).symm (pair q s i h)
