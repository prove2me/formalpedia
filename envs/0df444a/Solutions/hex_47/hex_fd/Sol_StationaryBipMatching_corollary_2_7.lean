-- Prove2me | solution 1 for StationaryBipMatching.corollary_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:18:43.540242+00:00
-- url     : https://prove2.me/submissions/e80428ce-afc1-468f-afc6-f432075fea0a

import Theorems.hex_c0.hex_35.Thm_StationaryBipMatching_independent_stationary

open MeasureTheory ProbabilityTheory Finset DynStochMatching.Reward StationaryBipMatching
open scoped ENNReal

private lemma row_sum {S : Type} {c : ℕ} (J : JumpSystem S c) (s : S) :
    HasSum (flowRate J s) (outRate J s) := by
  classical
  unfold flowRate outRate
  apply hasSum_sum
  intro a _
  by_cases he : J.next s a = s
  · simp [he,eq_comm (a := s)]
  · rw [if_pos he]
    apply (hasSum_ite_eq (J.next s a) (max 0 (J.rate s a))).congr_fun
    intro z
    by_cases h : z = J.next s a
    · subst z; simp [Ne.symm he]
    · simp [h,Ne.symm h]

private lemma flow_nn {S : Type} {c : ℕ} (J : JumpSystem S c) (s z : S) :
    0 ≤ flowRate J s z := by unfold flowRate; exact sum_nonneg fun _ _ => by positivity

private lemma exit_nn {S : Type} {c : ℕ} (J : JumpSystem S c) (s : S) :
    0 ≤ outRate J s := by unfold outRate; exact sum_nonneg fun _ _ => by positivity

private def GlobalFlowBalance {S : Type} {c : ℕ} (J : JumpSystem S c) (p : S → ℝ) :=
  ∀ s, HasSum (fun z => p z * flowRate J z s) (p s * outRate J s)

private lemma balanced_min {S : Type} {c : ℕ} (J : JumpSystem S c) (p r : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hr : ∀ s, 0 ≤ r s) (bp : GlobalFlowBalance J p) (br : GlobalFlowBalance J r)
    (fr : Summable (fun s => r s * outRate J s)) : GlobalFlowBalance J (fun s => min (p s) (r s)) := by
  let d := fun s => min (p s) (r s)
  let g := fun z s => d z * flowRate J z s
  have gd (z s) : 0 ≤ g z s := mul_nonneg (le_min (hp z) (hr z)) (flow_nn J z s)
  have rd (z) : HasSum (g z) (d z * outRate J z) := (row_sum J z).mul_left _
  have fd : Summable (fun s => d s * outRate J s) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (le_min (hp _) (hr _)) (exit_nn J i))
    (fun i => mul_le_mul_of_nonneg_right (min_le_right ..) (exit_nn J i)) fr
  have fg : Summable (Function.uncurry g) := (summable_prod_of_nonneg (fun u => gd u.1 u.2)).mpr
    ⟨fun z => (rd z).summable,by simpa only [(rd _).tsum_eq] using fd⟩
  have col (s) : Summable (fun z => g z s) := fg.prod_symm.prod_factor s
  have le (s) : ∑' z, g z s ≤ d s * outRate J s := by
    unfold d
    rw [min_mul_of_nonneg _ _ (exit_nn J s)]
    apply le_min
    · rw [← (bp s).tsum_eq]
      exact (col s).tsum_le_tsum (fun z => mul_le_mul_of_nonneg_right (min_le_left ..) (flow_nn J z s)) (bp s).summable
    · rw [← (br s).tsum_eq]
      exact (col s).tsum_le_tsum (fun z => mul_le_mul_of_nonneg_right (min_le_right ..) (flow_nn J z s)) (br s).summable
  intro s
  change HasSum (fun z => g z s) (d s * outRate J s)
  suffices he : ∑' z, g z s = d s * outRate J s by rw [← he]; exact (col s).hasSum
  apply (le s).antisymm
  by_contra! h
  have hlt := Summable.tsum_lt_tsum le h fg.prod_symm.prod fd
  have he := fg.tsum_comm
  simp only [(rd _).tsum_eq] at he
  linarith

private lemma propagate {S : Type} {c : ℕ} (J : JumpSystem S c) (p d : S → ℝ)
    (bp : GlobalFlowBalance J p) (bd : GlobalFlowBalance J d) (le : ∀ s, d s ≤ p s)
    {z s : S} (eq : d s = p s) (h : 0 < flowRate J z s) : d z = p z := by
  apply (le z).antisymm
  by_contra! hn
  have lt := Summable.tsum_lt_tsum (fun i => mul_le_mul_of_nonneg_right (le i) (flow_nn J i s))
    (mul_lt_mul_of_pos_right hn h) (bd s).summable (bp s).summable
  rw [(bd s).tsum_eq,(bp s).tsum_eq,eq] at lt
  exact lt_irrefl _ lt

private noncomputable def mass {m : ℕ} (r : Fin m → NNReal) (q : Fin m → ℕ) :=
  ∏ i, (poissonMeasure (r i)).real {q i}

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


private lemma finite_moment {m : ℕ} (r : Fin m → NNReal) (h : Summable (mass r)) (i : Fin m) :
    Summable (fun q => mass r q * (q i : ℝ)) := by
  let u := fun q : Fin m → ℕ => up q i
  have inj : Function.Injective u := by
    intro a b e
    have he := congrArg (fun s => down s i) e
    simpa [u,up,down,Function.update_idem] using he
  apply (inj.summable_iff _).mp
  · apply (h.mul_right (r i : ℝ)).congr
    intro q
    simpa [Function.comp_def,u,up] using (mass_succ r q i).symm
  · intro q hq
    have hi : q i = 0 := by
      by_contra hn
      apply hq
      refine ⟨down q i,?_⟩
      simp [u,up,down,Function.update_idem,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    simp [hi]

private lemma exit_bound {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (q : Fin m → ℕ) :
    outRate (M.indSystem p) q ≤ ∑ i, (M.offRate i +
      (q i : ℝ) * (M.patience i + ∑ j, M.onRate j * p i j)) := by
  classical
  unfold outRate
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m) (n := 2)),Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  have hd : 0 ≤ (q i : ℝ) * (M.patience i + ∑ j, M.onRate j * p i j) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (M.patience_pos i).le
      (sum_nonneg fun j _ => mul_nonneg (M.onRate_pos j).le (hp i j)))
  simp only [Fin.sum_univ_two,Market.indSystem,Equiv.symm_apply_apply]
  simp [max_eq_right hd,max_eq_right (M.offRate_pos i).le]
  split_ifs <;> linarith [M.offRate_pos i]

private lemma death_edge {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (q : Fin m → ℕ) (i : Fin m) (h : q i ≠ 0) :
    0 < flowRate (M.indSystem p) q (down q i) := by
  classical
  unfold flowRate
  apply sum_pos' (fun _ _ => by positivity)
  refine ⟨finProdFinEquiv (i,(1 : Fin 2)),mem_univ _,?_⟩
  have hd : 0 < (q i : ℝ) * (M.patience i + ∑ j, M.onRate j * p i j) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (add_pos_of_pos_of_nonneg (M.patience_pos i)
      (sum_nonneg fun j _ => mul_nonneg (M.onRate_pos j).le (hp i j)))
  have hne : q ≠ down q i := by
    intro he
    have hh := congrFun he i
    simp [down] at hh; omega
  simp only [Market.indSystem,Equiv.symm_apply_apply]
  simpa [down,hne,max_eq_right hd.le] using hd

private lemma finite_flow {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (r : Fin m → NNReal) (hs : Summable (mass r)) :
    Summable (fun q => mass r q * outRate (M.indSystem p) q) := by
  let d := fun i => M.patience i + ∑ j, M.onRate j * p i j
  have hterm (i : Fin m) : Summable (fun q => mass r q * M.offRate i + (mass r q * (q i : ℝ)) * d i) :=
    (hs.mul_right _).add ((finite_moment r hs i).mul_right _)
  have hsum := summable_sum (s := Finset.univ) (fun i _ => hterm i)
  apply Summable.of_nonneg_of_le (fun q => mul_nonneg (prod_nonneg fun _ _ => measureReal_nonneg) (exit_nn _ q)) _ hsum
  intro q
  have h := mul_le_mul_of_nonneg_left (exit_bound M p hp q)
    (show 0 ≤ mass r q from prod_nonneg fun _ _ => measureReal_nonneg)
  change mass r q * outRate _ q ≤ ∑ i, (mass r q * M.offRate i + (mass r q * (q i : ℝ)) * d i)
  rw [mul_sum] at h
  apply h.trans_eq
  apply sum_congr rfl
  intro i _
  change mass r q * (M.offRate i + (q i : ℝ)*d i) = _
  ring

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x) :
    IsStationaryPMF (M.indSystem (M.pOn x))
        (fun q => ∏ i, (poissonMeasure (x.abandon i / M.patience i).toNNReal).real {q i}) ∧
    ∀ π : (Fin m → ℕ) → ℝ, IsStationaryPMF (M.indSystem (M.pOn x)) π →
      π = fun q => ∏ i, (poissonMeasure (x.abandon i / M.patience i).toNNReal).real {q i} := by
  classical
  let r := fun i => (x.abandon i / M.patience i).toNNReal
  let J := M.indSystem (M.pOn x)
  have stat : IsStationaryPMF J (mass r) := independent_stationary M x hx.1
  refine ⟨stat,?_⟩
  intro π hπ
  have hzero : 0 < mass r 0 := by
    apply prod_pos
    intro i _
    rw [poissonMeasure_real_singleton]
    simpa using Real.exp_pos (-(r i : ℝ))
  let c := π 0 / mass r 0
  have hc : 0 ≤ c := div_nonneg (hπ.1 _) hzero.le
  let R := fun q => c * mass r q
  have hbR : GlobalFlowBalance J R := by
    intro s
    simpa [R,mul_assoc] using (stat.2.2 s).mul_left c
  have hp (i j) : 0 ≤ M.pOn x i j := div_nonneg (div_nonneg (hx.1.1.2.2.1 i j) (M.onRate_pos j).le)
    (div_nonneg (hx.1.1.2.2.2 i) (M.patience_pos i).le)
  have fr := finite_flow M (M.pOn x) hp r stat.2.1.summable
  have fr' : Summable (fun q => R q * outRate J q) := by simpa [R,mul_assoc] using fr.mul_left c
  let d := fun q => min (π q) (R q)
  have bd : GlobalFlowBalance J d := balanced_min J π R hπ.1 (fun q => mul_nonneg hc (stat.1 _))
    hπ.2.2 hbR fr'
  have eq0 : R 0 = π 0 := by dsimp [R,c]; field_simp
  have proportional (q : Fin m → ℕ) : π q = R q := by
    induction q using WellFounded.induction (measure (fun v : Fin m → ℕ => ∑ i, v i)).wf with
    | h q IH =>
      by_cases hq : q = 0
      · subst q; exact eq0.symm
      obtain ⟨i,hi⟩ : ∃ i, q i ≠ 0 := by
        by_contra! h
        exact hq (funext h)
      have small : (∑ j, (down q i) j) < ∑ j, q j := by
        unfold down
        rw [sum_update_of_mem (mem_univ i),← add_sum_erase _ q (mem_univ i)]
        rw [Finset.sdiff_singleton_eq_erase]
        omega
      have e := IH (down q i) small
      have pos := death_edge M _ hp q i hi
      have h₁ := propagate J π d hπ.2.2 bd (fun _ => min_le_left ..)
        (s := down q i) (by simp [d,e]) pos
      have h₂ := propagate J R d hbR bd (fun _ => min_le_right ..)
        (s := down q i) (by simp [d,e]) pos
      exact h₁.symm.trans h₂
  have htotal : HasSum π (c*1) := (stat.2.1.mul_left c).congr_fun proportional
  have unit := htotal.unique hπ.2.1
  simp at unit
  funext q
  simpa [R,unit,mass,r] using proportional q
