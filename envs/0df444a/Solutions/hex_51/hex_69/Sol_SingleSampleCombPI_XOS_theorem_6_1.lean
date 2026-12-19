-- Prove2me | solution 1 for SingleSampleCombPI.XOS.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:52:56.768792+00:00
-- url     : https://prove2.me/submissions/cd3431fc-2b76-4eb0-ba8d-76153889136b

import Mathlib
import Definitions.hex_e7.hex_fe.Def_SingleSampleCombPI_XOS_Algorithms

open SingleSampleCombPI.XOS

open scoped ENNReal

open MeasureTheory

private lemma dom01 {A : Regime} {x : ℝ} (hx : x ∈ A.dom) : x ∈ Set.Icc (0:ℝ) 1 := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | divisible => exact hx

private lemma oneDom (A : Regime) : (1:ℝ) ∈ A.dom := by cases A <;> simp [Regime.dom]

private lemma splitDom {A : Regime} {c x : ℝ} (hc : c ∈ A.dom) (hx : x ∈ A.dom) :
    min c x ∈ A.dom ∧ c - min c x ∈ A.dom := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hx
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num [Regime.dom]
  | divisible =>
    have h := le_min (dom01 hc).1 (dom01 hx).1
    exact ⟨⟨h, (min_le_left _ _).trans (dom01 hc).2⟩,
      ⟨sub_nonneg.mpr (min_le_left _ _), (sub_le_self _ h).trans (dom01 hc).2⟩⟩

private lemma pack {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hx : ∀ i, x i ∈ A.dom)
    (s : Finset (Fin n)) (c : ℝ) (hc : c ∈ A.dom) :
    ∃ y : Fin n → ℝ, (∀ i ∈ s, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i ∈ s, y i) ≤ c ∧
      ∀ w : ℝ, (∑ i ∈ s, y i * (if w ≤ p i then 1 else 0)) =
        min c (∑ i ∈ s, x i * (if w ≤ p i then 1 else 0)) := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s p hs
      obtain ⟨hm, hr⟩ := splitDom hc (hx i)
      obtain ⟨z, hz, hsum, heq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) _ hr
      let y := Function.update z i (min c (x i))
      have same (k) (hk : k ∈ s.erase i) : y k = z k :=
        Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      have yi : y i = min c (x i) := Function.update_self _ _ _
      refine ⟨y, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h : k = i
        · subst k; rw [yi]; exact ⟨hm, min_le_right _ _⟩
        · have t := Finset.mem_erase.mpr ⟨h, hk⟩
          rw [same k t]; exact hz k t
      · rw [← Finset.sum_erase_add _ _ hi, yi, Finset.sum_congr rfl same]
        exact le_sub_iff_add_le.mp hsum
      · intro w
        rw [← Finset.sum_erase_add _ (fun k => y k * (if w ≤ p k then 1 else 0)) hi,
          ← Finset.sum_erase_add _ (fun k => x k * (if w ≤ p k then 1 else 0)) hi,
          Finset.sum_congr rfl (show ∀ k ∈ s.erase i, y k * (if w ≤ p k then 1 else 0) =
            z k * (if w ≤ p k then 1 else 0) from fun k hk => by rw [same k hk]), heq, yi]
        let R := ∑ k ∈ s.erase i, x k * (if w ≤ p k then 1 else 0)
        change min (c - min c (x i)) R + _ = min c (R + _)
        split_ifs with h
        · have hn : 0 ≤ R := Finset.sum_nonneg fun k _ =>
            mul_nonneg (dom01 (hx k)).1 (by split <;> norm_num)
          simp only [mul_one, min_def]
          split_ifs <;> linarith
        · have hz' : R = 0 := Finset.sum_eq_zero fun k hk => by
            rw [if_neg (mt (fun h' => h'.trans (hmax k (Finset.mem_of_mem_erase hk))) h), mul_zero]
          simp [hz', min_eq_right (dom01 hc).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨x, by simp, by simpa using (dom01 hc).1, by simp [min_eq_right (dom01 hc).1]⟩

private noncomputable def mass {n : ℕ} (p x : Fin n → ℝ) (w : ℝ) : ℝ :=
  ∑ i, x i * (if w ≤ p i then 1 else 0)

private lemma linearCake {n : ℕ} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    IntegrableOn (mass p x) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0:ℝ), mass p x w) = ∑ i, p i * x i := by
  let f := fun i => (Set.Iic (p i)).indicator (fun _ => x i)
  have hf : ∀ i ∈ Finset.univ, IntegrableOn (f i) (Set.Ioi (0:ℝ)) := by
    intro i _
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  have eq : mass p x = fun w => ∑ i, f i w := by
    funext w
    simp [mass, f, Set.indicator, mul_ite]
  rw [eq]
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  rw [integral_finsetSum _ hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left (hp i), smul_eq_mul]

private noncomputable def cake {n : ℕ} (p x : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0:ℝ), min c (mass p x w)

private lemma best {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, x i ∈ A.dom) (c : ℝ) (hc : c ∈ A.dom) :
    IntegrableOn (fun w => min c (mass p x w)) (Set.Ioi 0) ∧
    (∃ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i, y i) ≤ c ∧
      cake p x c = ∑ i, p i * y i) ∧
    ∀ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) → (∑ i, y i) ≤ c →
      (∑ i, p i * y i) ≤ cake p x c := by
  obtain ⟨y, hy, hs, heq⟩ := pack p x hx Finset.univ c hc
  have h : (fun w => min c (mass p x w)) = mass p y := (funext heq).symm
  unfold cake
  rw [h]
  refine ⟨(linearCake p y hp).1, ⟨y, fun i => hy i (Finset.mem_univ _), hs,
    (linearCake p y hp).2⟩, ?_⟩
  intro z hz ht
  rw [← (linearCake p z hp).2]
  refine integral_mono (linearCake p z hp).1 (linearCake p y hp).1 ?_
  intro w
  rw [← h]
  apply le_min
  · apply le_trans _ ht
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (dom01 (hz i).1).1 (by split <;> norm_num)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i).2 (by split <;> norm_num)

private lemma fdCake {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hp : ∀ i j, 0 ≤ (b i).q (x i) j) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, cake (fun i => (b i).q (x i) j) (fun i => x i j) 1 := by
  let p := fun j i => (b i).q (x i) j
  let a := fun j i => x i j
  have opt (j) := best (p j) (a j) (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  choose y hy hs hv using fun j => (opt j).2.1
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun i j => y j i, ⟨fun i j => (hy j i).1, hs⟩, fun i j => (hy j i).2, ?_⟩
    unfold dot
    rw [Finset.sum_comm (f := fun i j => (b i).q (x i) j * y j i)]
    exact Finset.sum_congr rfl fun j _ => hv j
  · rintro _ ⟨z, hz, hz', rfl⟩
    unfold dot
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => (opt j).2.2 (fun i => z i j)
      (fun i => ⟨hz.1 i j, hz' i j⟩) (hz.2 j)



private lemma decompose {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hb : ∀ i, (b i).Valid A) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, itemOpt A (itemsAt b x j) := by
  have hp (i j) := ((hb i).2 _ (hx i)).1 j
  rw [fdCake b x hp hx]
  apply Finset.sum_congr rfl
  intro j _
  have h := best _ _ (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  obtain ⟨y, hy, hs, heq⟩ := h.2.1
  symm
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨y, ⟨hy, hs⟩, heq⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h.2.2 z hz.1 hz.2



private lemma avgConst {X : Type} [Fintype X] [Nonempty X] (c : ℝ≥0∞) :
    avg (fun _ : X => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

private lemma avgLe {X : Type} [Fintype X] {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_right (Finset.sum_le_sum fun x _ => h x) _

private lemma avgMul {X : Type} [Fintype X] (a : ℝ≥0∞) (f : X → ℝ≥0∞) :
    a * avg f = avg (fun x => a * f x) := by
  unfold avg
  rw [mul_left_comm, Finset.mul_sum]

private lemma avgSum {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ≥0∞) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma avgSwap {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ≥0∞) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm]

private lemma avgInvar {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X → ℝ≥0∞) (e : Y → Equiv.Perm X) :
    avg f = avg (fun x => avg (fun y => f (e y x))) := by
  rw [avgSwap]
  have eq (y : Y) : avg (fun x => f (e y x)) = avg f := by unfold avg; rw [Equiv.sum_comp]
  simp_rw [eq]
  exact (avgConst _).symm

private lemma pushAdd {Ω : Type} (p : RandomSource Ω) (f g : Ω → ℝ≥0∞) :
    pexp p f + pexp p g ≤ pexp p (fun w => f w + g w) := by
  letI := p.space
  exact le_lintegral_add _ _

private lemma pushConst {Ω : Type} (p : RandomSource Ω) (a : ℝ≥0∞) : pexp p (fun _ => a) = a := by
  letI := p.space
  letI := p.isProbability
  rw [pexp, lintegral_const, measure_univ, mul_one]

private lemma pushMul {Ω : Type} (p : RandomSource Ω) (a : ℝ≥0∞) (f : Ω → ℝ≥0∞) :
    a * pexp p f ≤ pexp p (fun w => a * f w) := by
  letI := p.space
  exact lintegral_const_mul_le _ _

private lemma pushLe {Ω : Type} (p : RandomSource Ω) {f g : Ω → ℝ≥0∞}
    (h : ∀ w, f w ≤ g w) : pexp p f ≤ pexp p g := by
  letI := p.space
  exact lintegral_mono h

private lemma piLe {Ω : Type} (p : RandomSource Ω) {m : ℕ} {f g : (Fin m → Ω) → ℝ≥0∞}
    (h : ∀ w, f w ≤ g w) : pexpPi p f ≤ pexpPi p g := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    rw [pexpPi, pexpPi]
    exact pushLe _ fun w => ih fun rest => h _

private lemma piAdd {Ω : Type} (p : RandomSource Ω) {m : ℕ} (f g : (Fin m → Ω) → ℝ≥0∞) :
    pexpPi p f + pexpPi p g ≤ pexpPi p (fun w => f w + g w) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [pexpPi, pexpPi, pexpPi]
    exact (pushAdd _ _ _).trans (pushLe _ fun w => ih _ _)

private lemma piMul {Ω : Type} (p : RandomSource Ω) {m : ℕ} (a : ℝ≥0∞)
    (f : (Fin m → Ω) → ℝ≥0∞) : a * pexpPi p f ≤ pexpPi p (fun w => a * f w) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [pexpPi, pexpPi]
    exact (pushMul _ _ _).trans (pushLe _ fun w => ih _)

private lemma piConst {Ω : Type} (p : RandomSource Ω) (m : ℕ) (a : ℝ≥0∞) :
    pexpPi p (m := m) (fun _ => a) = a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pexpPi]; simp only [ih, pushConst]

private lemma piOne {Ω : Type} (p : RandomSource Ω) {m : ℕ} (j : Fin m) (f : Ω → ℝ≥0∞) :
    pexp p f = pexpPi p (m := m) (fun w => f (w j)) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [pexpPi]
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, piConst]
    | succ j => simp only [Fin.cons_succ, ← ih j, pushConst]

private lemma piSum {Ω I : Type} (p : RandomSource Ω) {m : ℕ} (s : Finset I)
    (f : I → (Fin m → Ω) → ℝ≥0∞) :
    (∑ i ∈ s, pexpPi p (f i)) ≤ pexpPi p (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [piConst]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (piAdd _ _ _)

private lemma piAvg {Ω I : Type} [Fintype I] (p : RandomSource Ω) {m : ℕ}
    (f : I → (Fin m → Ω) → ℝ≥0∞) :
    avg (fun i => pexpPi p (f i)) ≤ pexpPi p (fun w => avg (fun i => f i w)) :=
  (mul_le_mul_right (piSum p Finset.univ f) _).trans (piMul _ _ _)

private lemma pushAvg {Ω I : Type} [Fintype I] (p : RandomSource Ω)
    (f : I → Ω → ℝ≥0∞) :
    avg (fun i => pexp p (f i)) ≤ pexp p (fun w => avg (fun i => f i w)) := by
  have aux (s : Finset I) : (∑ i ∈ s, pexp p (f i)) ≤ pexp p (fun w => ∑ i ∈ s, f i w) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [pushConst]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (add_le_add_right ih _).trans (pushAdd _ _ _)
  exact (mul_le_mul_right (aux Finset.univ) _).trans (pushMul _ _ _)

private abbrev PermArray (n k : ℕ) := Fin n → Equiv.Perm (Fin k)

private noncomputable def proposal {A : Regime} {n m : ℕ} (P : PAlloc A n m) (ω : P.Ω)
    (sc r : Fin n → Buyer m) : Fin n → Vec m := fun i => (P.loc ω sc i (r i)).1

private lemma proposalDom {A : Regime} {n m : ℕ} (P : PAlloc A n m) (ω : P.Ω)
    (sc r : Fin n → Buyer m) (i) : InDom A (proposal P ω sc r i) := (P.loc ω sc i (r i)).2

private lemma itemGood {A : Regime} {n m : ℕ} (P : PAlloc A n m) (ω : P.Ω)
    (sc : Fin n → Buyer m) (b : Buyer m) (h : b.Valid A) (i : Fin n) (j : Fin m) :
    ItemValid A (itemOf b (P.loc ω sc i b).1 j) :=
  ⟨(h.2 _ (P.loc ω sc i b).2).1 j, (P.loc ω sc i b).2 j⟩

private lemma feasibleOne {A : Regime} {n m k : ℕ} (P : PAlloc A n m) (S : KSPI A n k)
    (hv : S.Valid) (ω : P.Ω) (w : Fin m → S.Ω) (ρ : Equiv.Perm (Fin n))
    (sc : Fin n → Buyer m) (s : Fin k → Fin n → Buyer m) (r : Fin n → Buyer m)
    (hs : ∀ t i, (s t i).Valid A) (hr : ∀ i, (r i).Valid A) :
    Feasible A (alg1 P S ω w ρ sc s r) ∧ alg1 P S ω w ρ sc s r ≤ proposal P ω sc r := by
  have h (j : Fin m) := hv (w j) _ ρ _
    (fun t i => itemGood P ω sc _ (hs t i) i j) (fun i => itemGood P ω sc _ (hr i) i j)
  exact ⟨⟨fun i j => ((h j).1 i).1, fun j => (h j).2⟩, fun i j => ((h j).1 i).2⟩

private lemma optNN {A : Regime} {n : ℕ} (r : Fin n → Item) (hr : ∀ i, ItemValid A (r i)) :
    0 ≤ itemOpt A r := by
  apply le_csSup
  · refine ⟨∑ i, (r i).1 * (r i).2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy.1 i).2 (hr i).1
  · have hz : (0:ℝ) ∈ A.dom := by cases A <;> simp [Regime.dom]
    exact ⟨fun _ => 0, ⟨fun i => ⟨hz, (dom01 (hr i).2).1⟩, by simp⟩, by simp⟩

private lemma supportSum {A : Regime} {n m : ℕ} (r : Fin n → Buyer m) (x y : Fin n → Vec m)
    (hr : ∀ i, (r i).Valid A) (hx : ∀ i, InDom A (x i)) (hy : Feasible A y) (hle : y ≤ x) :
    (∑ j, ENNReal.ofReal (∑ i, (r i).q (x i) j * y i j)) ≤
      ENNReal.ofReal (∑ i, (r i).v (y i)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (((hr i).2 _ (hx i)).1 j) (dom01 (hy.1 i j)).1), Finset.sum_comm]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
    ((hr i).2 _ (hx i)).2.2 _ (hy.1 i) (hle i))

private lemma fixed {A : Regime} {n m k : ℕ} (P : PAlloc A n m) (S : KSPI A n k)
    (hv : S.Valid) (ω : P.Ω) (ρ : Equiv.Perm (Fin n)) {β : ℝ} (hc : S.Competitive β ρ)
    (sc : Fin n → Buyer m) (V : Fin n → Fin (k+1) → Buyer m) (hV : ∀ i t, (V i t).Valid A) :
    ENNReal.ofReal β * avg (fun σ : PermArray n (k+1) =>
      ENNReal.ofReal (FD A (gogReal V σ) (proposal P ω sc (gogReal V σ)))) ≤
    pexpPi S.seed (fun w : Fin m → S.Ω => avg (fun σ : PermArray n (k+1) =>
      ENNReal.ofReal (∑ i, (gogReal V σ i).v (alg1 P S ω w ρ sc (gogSamples V σ) (gogReal V σ) i)))) := by
  let U := fun (j : Fin m) i t => itemOf (V i t) (P.loc ω sc i (V i t)).1 j
  have good (j i t) := itemGood P ω sc _ (hV i t) i j
  let R := fun (j : Fin m) (z : S.Ω) (σ : PermArray n (k+1)) =>
    ENNReal.ofReal (∑ i, (gogReal (U j) σ i).1 * spiRun S z (gogSamples (U j) σ) ρ (gogReal (U j) σ) i)
  let O := fun (σ : PermArray n (k+1)) (j : Fin m) => ENNReal.ofReal (itemOpt A (gogReal (U j) σ))
  have hr (σ : PermArray n (k+1)) (i) : (gogReal V σ i).Valid A := hV i _
  have eq (σ : PermArray n (k+1)) : ENNReal.ofReal (FD A (gogReal V σ) (proposal P ω sc (gogReal V σ))) =
      ∑ j, O σ j := by
    rw [decompose _ _ (hr σ) (proposalDom P ω sc _)]
    exact ENNReal.ofReal_sum_of_nonneg (fun j _ => optNN (gogReal (U j) σ) (fun i => good j i _))
  simp_rw [eq]
  rw [avgSum O, Finset.mul_sum]
  have bound (j : Fin m) : ENNReal.ofReal β * avg (fun σ => O σ j) ≤
      pexpPi S.seed (m := m) (fun w => avg (R j (w j))) := by
    rw [← piOne S.seed j (fun z => avg (R j z))]
    exact hc.2 (U j) (good j)
  refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
  refine (piSum S.seed Finset.univ (fun j w => avg (R j (w j)))).trans ?_
  apply piLe
  intro w
  rw [← avgSum (fun σ j => R j (w j) σ)]
  apply avgLe
  intro σ
  have a := feasibleOne P S hv ω w ρ sc (gogSamples V σ) (gogReal V σ)
    (fun t i => hV i _) (hr σ)
  exact supportSum _ _ _ (hr σ) (proposalDom P ω sc _) a.1 a.2

private abbrev Toss (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

private def both {n : ℕ} (i : Fin n) (p : Toss n) : Toss n :=
  (Function.update p.1 i (!p.1 i), Function.update p.2 i (!p.2 i))

private lemma twice {n : ℕ} (i : Fin n) (p : Toss n) : both i (both i p) = p := by simp [both]

private def flipBoth {n : ℕ} (i : Fin n) : Equiv.Perm (Toss n) :=
  ⟨both i, both i, twice i, twice i⟩

private noncomputable def prob {n : ℕ} (q : ℝ) (p : Toss n) : ℝ :=
  ∏ i, bernW q (p.2 i)

private lemma probNN {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (p : Toss n) : 0 ≤ prob q p :=
  Finset.prod_nonneg fun i _ => by unfold bernW; split <;> [exact hq.1; exact sub_nonneg.mpr hq.2]

private lemma portion {n : ℕ} (q : ℝ) (p : Toss n) (i : Fin n) (h : p.2 i = false) :
    (1 - q) * (prob q p + prob q (both i p)) = prob q p := by
  have he : (∏ j ∈ Finset.univ.erase i, bernW q ((both i p).2 j)) =
      ∏ j ∈ Finset.univ.erase i, bernW q (p.2 j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [both, (Finset.mem_erase.mp hj).1]
  unfold prob
  rw [← Finset.prod_erase_mul _ (fun j => bernW q (p.2 j)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => bernW q ((both i p).2 j)) (Finset.mem_univ i), he]
  simp only [both, Function.update_self, h, Bool.not_false, bernW, Bool.false_eq_true, if_false, if_true]
  ring

private noncomputable def cap {n : ℕ} (f : Toss n → Fin n → ℝ) (s : Finset (Fin n)) (p : Toss n) :=
  min 1 (∑ j ∈ s, f p j)

private lemma cappedSplit {n : ℕ} (π : Equiv.Perm (Fin n)) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (x z : Toss n → Fin n → ℝ) (hx : ∀ p i, 0 ≤ x p i) (hz : ∀ p i, 0 ≤ z p i)
    (ht : ∀ p i, p.2 i = true → x p i = 0) (hf : ∀ p i, p.2 i = false → z p i = 0)
    (hs : ∀ p i j, π.symm j ≤ π.symm i →
       x (both i p) j + z (both i p) j = x p j + z p j) :
    (1-q) * (∑ p, prob q p * cap z Finset.univ p) ≤ ∑ p, prob q p * cap x Finset.univ p := by
  let a := fun p i => x p i + z p i
  have le (s : Finset (Fin n)) (p : Toss n) : (∑ j ∈ s, x p j) ≤ ∑ j ∈ s, a p j :=
    Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (hz p j)
  have aux (s : Finset (Fin n)) :
      (1-q) * (∑ p, prob q p * cap a s p) ≤ ∑ p, prob q p * cap x s p := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hn : s.Nonempty
      · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s π.symm hn
        let r := s.erase i
        let D := fun f p => cap f s p - cap f r p
        have hD (p : Toss n) : D a (both i p) = D a p := by
          unfold D cap
          rw [Finset.sum_congr rfl (show ∀ j ∈ s, a (both i p) j = a p j from
              fun j hj => hs p i j (hmax j hj)),
            Finset.sum_congr rfl (show ∀ j ∈ r, a (both i p) j = a p j from
              fun j hj => hs p i j (hmax j (Finset.mem_of_mem_erase hj)))]
        have hxD (p : Toss n) (h : p.2 i = false) : D a p ≤ D x p := by
          have he : a p i = x p i := by simp [a, hf p i h]
          have hp := hx p i
          have hl := le r p
          unfold D cap
          rw [← Finset.sum_erase_add s (a p) hi, ← Finset.sum_erase_add s (x p) hi, he]
          change min 1 ((∑ j ∈ r, a p j) + x p i) - _ ≤ min 1 ((∑ j ∈ r, x p j) + x p i) - _
          simp only [min_def]
          split_ifs <;> linarith
        have zero (p : Toss n) (h : p.2 i = true) : D x p = 0 := by
          unfold D cap
          rw [← Finset.sum_erase_add s (x p) hi, ht p i h, add_zero, sub_self]
        let L := fun p => (1-q) * (prob q p * D a p)
        let U := fun p => prob q p * D x p
        have localBound (p : Toss n) (h : p.2 i = false) :
            L p + L (both i p) ≤ U p + U (both i p) := by
          unfold L U
          rw [hD p, zero (both i p) (by simp [both, h]), mul_zero, add_zero,
            ← mul_add, ← add_mul, ← mul_assoc, portion _ _ _ h]
          exact mul_le_mul_of_nonneg_left (hxD p h) (probNN hq p)
        have pairs : (∑ p, (L p + L (flipBoth i p))) ≤ ∑ p, (U p + U (flipBoth i p)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          cases h : p.2 i with
          | false => exact localBound p h
          | true =>
            have lb := localBound (both i p) (by simp [both, h])
            rw [twice, add_comm, add_comm (U _)] at lb
            exact lb
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp (flipBoth i) L,
          Equiv.sum_comp (flipBoth i) U] at pairs
        have diff : ∑ p, L p ≤ ∑ p, U p := by linarith only [pairs]
        unfold L U D at diff
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at diff
        have hprev := ih r (Finset.erase_ssubset hi)
        linarith only [hprev, diff]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        simp [cap]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (sub_nonneg.mpr hq.2)) (aux Finset.univ)
  intro p _
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hx p i))) (probNN hq p)

private noncomputable def density {n m : ℕ} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (j : Fin m) (w : ℝ) (i : Fin n) : ℝ :=
  x i j * (if w ≤ (b i).q (x i) j then 1 else 0)

private lemma fdNN {A : Regime} {n m : ℕ} {b : Fin n → Buyer m} {x : Fin n → Vec m}
    (hb : ∀ i, (b i).Valid A) (hx : ∀ i, InDom A (x i)) : 0 ≤ FD A b x := by
  rw [fdCake b x (fun i j => ((hb i).2 _ (hx i)).1 j) hx]
  exact Finset.sum_nonneg fun j _ => integral_nonneg fun w => le_min zero_le_one
    (Finset.sum_nonneg fun i _ => mul_nonneg (dom01 (hx i j)).1 (by split <;> norm_num))

private lemma fdAvg {A : Regime} {n m : ℕ} (b : Toss n → Fin n → Buyer m) (x : Toss n → Fin n → Vec m)
    (hb : ∀ p i, (b p i).Valid A) (hx : ∀ p i, InDom A (x p i)) (q : ℝ) :
    let L := fun j w => ∑ p, prob q p * min 1 (∑ i, density (b p) (x p) j w i)
    (∑ p, prob q p * FD A (b p) (x p)) = (∑ j, ∫ w in Set.Ioi (0:ℝ), L j w) ∧
    ∀ j, IntegrableOn (L j) (Set.Ioi (0:ℝ)) := by
  intro L
  have hi (j : Fin m) (p : Toss n) (_ : p ∈ Finset.univ) :
      IntegrableOn (fun w => prob q p * min 1 (∑ i, density (b p) (x p) j w i)) (Set.Ioi (0:ℝ)) :=
    ((best _ _ (fun i => ((hb p i).2 _ (hx p i)).1 j) (fun i => hx p i j) 1 (oneDom A)).1).const_mul _
  refine ⟨?_, fun j => integrable_finsetSum _ (hi j)⟩
  have eq (p : Toss n) := fdCake (b p) (x p) (fun i j => ((hb p i).2 _ (hx p i)).1 j) (hx p)
  simp_rw [eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold L
  rw [integral_finsetSum _ (hi j)]
  exact Finset.sum_congr rfl fun p _ => (integral_const_mul _ _).symm

private lemma roleAvg {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (f : Toss n → ℝ)
    (hn : ∀ p, 0 ≤ f p) :
    ENNReal.ofReal (∑ p, prob q p * f p) =
      ∑ c : Fin n → Bool, bernExp q (fun H => ENNReal.ofReal (f (c,H))) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (probNN hq p) (hn p)),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun H _ =>
    ENNReal.ofReal_mul (probNN hq (c,H))

private lemma weightedFD {A : Regime} {n m : ℕ} (π : Equiv.Perm (Fin n))
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (b d : Toss n → Fin n → Buyer m) (x z : Toss n → Fin n → Vec m)
    (hb : ∀ p i, (b p i).Valid A) (hd : ∀ p i, (d p i).Valid A)
    (hx : ∀ p i, InDom A (x p i)) (hz : ∀ p i, InDom A (z p i))
    (ht : ∀ p i, p.2 i = true → b p i = Buyer.zero m)
    (hf : ∀ p i, p.2 i = false → d p i = Buyer.zero m)
    (hs : ∀ j w, 0 < w → ∀ p i k, π.symm k ≤ π.symm i →
      let a := fun r => density (b r) (x r) j w k + density (d r) (z r) j w k
      a (both i p) = a p) :
    ENNReal.ofReal (1-q) * (∑ c : Fin n → Bool, bernExp q (fun H =>
      ENNReal.ofReal (FD A (d (c,H)) (z (c,H))))) ≤
      ∑ c : Fin n → Bool, bernExp q (fun H => ENNReal.ofReal (FD A (b (c,H)) (x (c,H)))) := by
  rw [← roleAvg hq (fun p => FD A (d p) (z p)) (fun p => fdNN (hd p) (hz p)),
    ← roleAvg hq (fun p => FD A (b p) (x p)) (fun p => fdNN (hb p) (hx p)),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hq.2)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := fdAvg d z hd hz q
  have h2 := fdAvg b x hb hx q
  rw [h1.1, h2.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((h1.2 j).const_mul _) (h2.2 j) measurableSet_Ioi fun w hw => ?_
  have hneg : ¬ w ≤ 0 := not_le.mpr hw
  refine cappedSplit π hq (fun p => density (b p) (x p) j w) (fun p => density (d p) (z p) j w)
    (fun p i => mul_nonneg (dom01 (hx p i j)).1 (by split <;> norm_num))
    (fun p i => mul_nonneg (dom01 (hz p i j)).1 (by split <;> norm_num)) ?_ ?_ (hs j w hw)
  · intro p i hp; simp [density, ht p i hp, Buyer.zero, hneg]
  · intro p i hp; simp [density, hf p i hp, Buyer.zero, hneg]

private noncomputable def sc {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (p : Toss n) :=
  roleSc p.2 (fun i => (gogPair (V i) (p.1 i)).1)

private noncomputable def rr {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (p : Toss n) :=
  roleR p.2 (fun i => (gogPair (V i) (p.1 i)).2)

private lemma earlier {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (p : Toss n) {i j : Fin n} (h : j ≠ i) :
    sc V (both i p) j = sc V p j ∧ rr V (both i p) j = rr V p j := by
  simp [sc, rr, roleSc, roleR, both, h]

private lemma switchRoles {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (p : Toss n) (i : Fin n) :
    sc V (both i p) i = rr V p i ∧ rr V (both i p) i = sc V p i := by
  simp only [sc, rr, roleSc, roleR, both, Function.update_self, gogPair]
  cases p.1 i <;> cases p.2 i <;> simp

private lemma sameState {A : Regime} {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (ω : F.Ω) (π : Equiv.Perm (Fin n)) (p : Toss n) (i k : Fin n) (h : π.symm k ≤ π.symm i) :
    savedState F ω π (sc V (both i p)) k = savedState F ω π (sc V p) k := by
  have aux (t : ℕ) (ht : t ≤ (π.symm i).val) :
      fdState F ω π (sc V (both i p)) t = fdState F ω π (sc V p) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t < n := Nat.lt_trans ht (π.symm i).isLt
      have ne : π ⟨t, lt⟩ ≠ i := by
        intro hi
        have h' := congrArg π.symm hi
        rw [Equiv.symm_apply_apply] at h'
        exact (Nat.ne_of_lt ht) (congrArg Fin.val h')
      rw [fdState, fdState, dif_pos lt, dif_pos lt, ih (Nat.le_of_succ_le ht), (earlier V p ne).1]
  exact aux _ h

private lemma validRoles {A : Regime} {n m : ℕ} {V : Fin n → Fin 2 → Buyer m}
    (hv : ∀ i t, (V i t).Valid A) (p : Toss n) (i : Fin n) :
    (sc V p i).Valid A ∧ (rr V p i).Valid A := by
  have hz : (Buyer.zero m).Valid A := by
    simp [Buyer.zero, Buyer.Valid, IsValuation, IsSupporting, dot]
  simp only [sc, rr, roleSc, roleR, gogPair]
  cases p.1 i <;> cases p.2 i <;> simp [hv, hz]

private lemma oneOrder {A : Regime} {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (hv : ∀ i t, (V i t).Valid A) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (ω : F.Ω)
    (π : Equiv.Perm (Fin n)) :
    ENNReal.ofReal (1-q) * (∑ c : Fin n → Bool, bernExp q (fun H =>
      ENNReal.ofReal (FD A (sc V (c,H)) (replayZ F H π ω (fun i => (gogPair (V i) (c i)).1))))) ≤
      ∑ c : Fin n → Bool, bernExp q (fun H => ENNReal.ofReal (FD A (rr V (c,H))
        (replayX F H π ω (fun i => (gogPair (V i) (c i)).1) (fun i => (gogPair (V i) (c i)).2)))) := by
  let out := fun (v : Toss n → Fin n → Buyer m) p i =>
    (F.step (savedState F ω π (sc V p) i) i (v p i)).1
  refine weightedFD π hq (rr V) (sc V) (fun p i => (out (rr V) p i).1)
    (fun p i => (out (sc V) p i).1) (fun p i => (validRoles hv p i).2)
    (fun p i => (validRoles hv p i).1) (fun p i => (out (rr V) p i).2)
    (fun p i => (out (sc V) p i).2) ?_ ?_ ?_
  · intro p i h; simp [rr, roleR, h]
  · intro p i h; simp [sc, roleSc, h]
  · intro j w _ p i k h
    simp only [density, out, sameState F V ω π p i k h]
    by_cases he : k=i
    · subst k; rw [(switchRoles V p i).1, (switchRoles V p i).2, add_comm]
    · rw [(earlier V p he).1, (earlier V p he).2]

private lemma reorder {n : ℕ} (q : ℝ)
    (f : (Fin n → Bool) → (Fin n → Bool) → Equiv.Perm (Fin n) → ℝ≥0∞) :
    avg (fun c => bernExp q (fun H => avg (f c H))) =
      (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ *
      ∑ π, ∑ c, bernExp q (fun H => f c H π) := by
  unfold avg bernExp
  rw [Finset.sum_comm (f := fun π c => ∑ H, ENNReal.ofReal (∏ i, bernW q (H i)) * f c H π),
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm (f := fun π H => ENNReal.ofReal (∏ i, bernW q (H i)) * f c H π),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by rw [← Finset.mul_sum, mul_left_comm]

private abbrev Bits (n : ℕ) := Fin n → Bool
private abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

private noncomputable def sample {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c : Bits n) :=
  fun i => (gogPair (V i) (c i)).1

private noncomputable def realP {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c : Bits n) :=
  fun i => (gogPair (V i) (c i)).2

private noncomputable def mixAvg {n : ℕ} (q : ℝ) (f : Bits n → Bits n → Order n → ℝ≥0∞) :=
  avg fun c => bernExp q fun H => avg (f c H)

private lemma mixLe {n : ℕ} (q : ℝ) {f g : Bits n → Bits n → Order n → ℝ≥0∞}
    (h : ∀ c H π, f c H π ≤ g c H π) : mixAvg q f ≤ mixAvg q g :=
  avgLe fun c => Finset.sum_le_sum fun H _ => mul_le_mul_right (avgLe (h c H)) _

private lemma mixMul {n : ℕ} (q : ℝ) (a : ℝ≥0∞) (f : Bits n → Bits n → Order n → ℝ≥0∞) :
    a * mixAvg q f = mixAvg q (fun c H π => a * f c H π) := by
  unfold mixAvg
  rw [avgMul]
  congr 1
  funext c
  unfold bernExp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by rw [mul_left_comm, avgMul a]

private lemma piBern {Ω : Type} (p : RandomSource Ω) {n m : ℕ} (q : ℝ)
    (f : Bits n → (Fin m → Ω) → ℝ≥0∞) :
    bernExp q (fun H => pexpPi p (f H)) ≤ pexpPi p (fun w => bernExp q (fun H => f H w)) := by
  unfold bernExp
  refine (Finset.sum_le_sum fun H _ => piMul p (ENNReal.ofReal (∏ i, bernW q (H i))) (f H)).trans ?_
  exact piSum p Finset.univ (fun H w => ENNReal.ofReal (∏ i, bernW q (H i)) * f H w)

private lemma mixPi {Ω : Type} (p : RandomSource Ω) {n m : ℕ} (q : ℝ)
    (f : Bits n → Bits n → Order n → (Fin m → Ω) → ℝ≥0∞) :
    mixAvg q (fun c H π => pexpPi p (f c H π)) ≤ pexpPi p (fun w => mixAvg q (fun c H π => f c H π w)) := by
  refine le_trans ?_ (piAvg p (fun c w => bernExp q (fun H => avg (fun π => f c H π w))))
  apply avgLe
  intro c
  refine le_trans ?_ (piBern p q (fun H w => avg (fun π => f c H π w)))
  exact Finset.sum_le_sum fun H _ => mul_le_mul_right (piAvg p (f c H)) _

private def rotate {n : ℕ} (H : Bits n) (τ : PermArray n 2) (c : Bits n) : Bits n :=
  fun i => if H i ∨ τ i 0 = 0 then c i else !(c i)

private lemma rotateTwice {n : ℕ} (H : Bits n) (τ : PermArray n 2) (c : Bits n) :
    rotate H τ (rotate H τ c) = c := by
  funext i
  unfold rotate; split <;> simp

private def rotatePerm {n : ℕ} (H : Bits n) (τ : PermArray n 2) : Equiv.Perm (Bits n) :=
  ⟨rotate H τ, rotate H τ, rotateTwice H τ, rotateTwice H τ⟩

private lemma mixRotate {n : ℕ} (q : ℝ) (f : Bits n → Bits n → Order n → ℝ≥0∞) :
    mixAvg q f = mixAvg q (fun c H π => avg (fun τ => f (rotate H τ c) H π)) := by
  have rearr (g : Bits n → Bits n → Order n → ℝ≥0∞) : mixAvg q g =
      bernExp q (fun H => avg (fun π => avg (fun c => g c H π))) := by
    unfold mixAvg bernExp
    rw [avgSum (fun c H => ENNReal.ofReal (∏ i, bernW q (H i)) * avg (g c H))]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← avgMul, avgSwap (fun c π => g c H π)]
  rw [rearr, rearr]
  exact Finset.sum_congr rfl fun H _ => congrArg (fun z => ENNReal.ofReal (∏ i, bernW q (H i)) * z)
    (congrArg avg (funext fun π => avgInvar (fun c => f c H π) (rotatePerm H)))

private noncomputable def pairInput {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c H : Bits n) :=
  fun i (j : Fin 2) => if H i then Buyer.zero m else if j = 0 then sample V c i else realP V c i

private lemma rotSc {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c H : Bits n) (τ : PermArray n 2) :
    roleSc H (sample V (rotate H τ c)) = roleSc H (sample V c) := by
  funext i; by_cases h : H i = true <;> simp [roleSc, sample, rotate, h]

private lemma rotSample {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c H : Bits n) (τ : PermArray n 2) :
    (fun _ : Fin 1 => roleS1 H (sample V (rotate H τ c))) = gogSamples (pairInput V c H) τ := by
  funext k i
  have eq : k.castSucc = (0 : Fin 2) := by fin_cases k; rfl
  simp only [roleS1, sample, rotate, gogSamples, pairInput, eq, realP, gogPair]
  by_cases hh : H i = true <;> by_cases hc : c i = true <;>
    by_cases h : τ i 0 = 0 <;> simp [hh, hc, h]

private lemma rotReal {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c H : Bits n) (τ : PermArray n 2) :
    roleR H (realP V (rotate H τ c)) = gogReal (pairInput V c H) τ := by
  funext i
  have he : (τ i (Fin.last 1) = 0) ↔ ¬ τ i 0 = 0 := by
    have ne := (τ i).injective.ne (show (0:Fin 2) ≠ Fin.last 1 by decide)
    exact (show ∀ a b : Fin 2, a ≠ b → (b = 0 ↔ ¬ a = 0) by decide) _ _ ne
  simp only [roleR, realP, rotate, gogReal, pairInput, sample, gogPair, he]
  by_cases hh : H i = true <;> by_cases hc : c i = true <;>
    by_cases h : τ i 0 = 0 <;> simp [hh, hc, h]

private lemma bzero {A : Regime} {m : ℕ} : (Buyer.zero m).Valid A := by
  simp [Buyer.zero, Buyer.Valid, IsValuation, IsSupporting, dot]

private lemma feasibleThree {A : Regime} {n m : ℕ} (F : FDAlg A n m) (S : KSPI A n 1) (hv : S.Valid)
    (H : Bits n) (π : Order n) (ω : F.Ω) (w : Fin m → S.Ω) (ρ : Order n)
    (s r : Fin n → Buyer m) (hs : ∀ i, (s i).Valid A) (hr : ∀ i, (r i).Valid A) :
    Feasible A (alg3 F S H π ω w ρ s r) := by
  have a := (feasibleOne (replay F) S hv (π, ω) w ρ (roleSc H s) (fun _ => roleS1 H s) (roleR H r)
    (fun _ i => by unfold roleS1; split; exact bzero; exact hs i)
    (fun i => by unfold roleR; split; exact bzero; exact hr i)).1
  constructor
  · intro i j
    unfold alg3
    split
    · cases A <;> simp [Regime.dom]
    · exact a.1 i j
  · intro j
    refine le_trans (Finset.sum_le_sum ?_) (a.2 j)
    intro i _
    unfold alg3
    split
    · exact (dom01 (a.1 i j)).1
    · exact le_rfl

private lemma welfareThree {A : Regime} {n m : ℕ} (F : FDAlg A n m) (S : KSPI A n 1)
    (H : Bits n) (π : Order n) (ω : F.Ω) (w : Fin m → S.Ω) (ρ : Order n)
    (s r : Fin n → Buyer m) (hr : ∀ i, (r i).Valid A) :
    (∑ i, (r i).v (alg3 F S H π ω w ρ s r i)) =
    ∑ i, (roleR H r i).v (alg1 (replay F) S (π,ω) w ρ (roleSc H s) (fun _ => roleS1 H s) (roleR H r) i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : H i = true <;> simp [alg3, roleR, h, (hr i).1.1, Buyer.zero]

private noncomputable def pX {A : Regime} {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (ω : F.Ω) (c H : Bits n) (π : Order n) : ℝ≥0∞ := ENNReal.ofReal
  (FD A (roleR H (realP V c)) (proposal (replay F) (π,ω) (roleSc H (sample V c)) (roleR H (realP V c))))

private noncomputable def pZ {A : Regime} {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (ω : F.Ω) (c H : Bits n) (π : Order n) : ℝ≥0∞ := ENNReal.ofReal
  (FD A (roleSc H (sample V c)) (fdRun F ω π (roleSc H (sample V c))))

private noncomputable def rewardThree {A : Regime} {n m : ℕ} (F : FDAlg A n m) (S : KSPI A n 1)
    (V : Fin n → Fin 2 → Buyer m) (ρ : Order n) (ω : F.Ω) (w : Fin m → S.Ω)
    (c H : Bits n) (π : Order n) : ℝ≥0∞ := ENNReal.ofReal (∑ i, (realP V c i).v
      (alg3 F S H π ω w ρ (sample V c) (realP V c) i))

private lemma compThree {A : Regime} {n m : ℕ} (F : FDAlg A n m) (S : KSPI A n 1) (hv : S.Valid)
    (V : Fin n → Fin 2 → Buyer m) (hV : ∀ i t, (V i t).Valid A) (ρ : Order n)
    {β : ℝ} (hc : S.Competitive β ρ) (ω : F.Ω) (q : ℝ) :
    ENNReal.ofReal β * mixAvg q (pX F V ω) ≤ pexpPi S.seed (m := m)
      (fun w => mixAvg q (rewardThree F S V ρ ω w)) := by
  have hp (c i) : (sample V c i).Valid A ∧ (realP V c i).Valid A := by
    unfold sample realP gogPair
    cases c i <;> simp [hV]
  let rew := rewardThree F S V ρ ω
  have point (c H : Bits n) (π : Order n) :
      ENNReal.ofReal β * avg (fun τ => pX F V ω (rotate H τ c) H π) ≤
      pexpPi S.seed (m := m) (fun w => avg (fun τ => rew w (rotate H τ c) H π)) := by
    have hu (i j) : (pairInput V c H i j).Valid A := by
      unfold pairInput
      split_ifs <;> first | exact bzero | exact (hp c i).1 | exact (hp c i).2
    have eq (τ) (w : Fin m → S.Ω) := welfareThree F S H π ω w ρ
      (sample V (rotate H τ c)) (realP V (rotate H τ c)) (fun i => (hp _ i).2)
    unfold pX rew rewardThree
    simp_rw [eq, rotSc, rotSample, rotReal]
    exact fixed (replay F) S hv (π,ω) ρ hc (roleSc H (sample V c)) (pairInput V c H) hu
  rw [mixRotate q (pX F V ω), mixMul]
  refine (mixLe q point).trans ?_
  refine (mixPi S.seed q (fun c H π w => avg (fun τ => rew w (rotate H τ c) H π))).trans ?_
  exact piLe _ fun w => (mixRotate q (rew w)).symm.le

private def allFlip (n : ℕ) : Equiv.Perm (Bits n) where
  toFun := fun c i => !(c i)
  invFun := fun c i => !(c i)
  left_inv := by intro c; funext; simp
  right_inv := by intro c; funext; simp

private lemma smoothPart {A : Regime} {n m : ℕ} (F : FDAlg A n m) {C : Buyer m → Prop}
    {Γ : ℝ → ℝ} (hs : F.Smooth C Γ) (V : Fin n → Fin 2 → Buyer m) (hV : ∀ i t, C (V i t))
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ENNReal.ofReal (Γ q) * optExp1 (A := A) V ≤ pexp F.seed (fun ω => mixAvg q (pZ F V ω)) := by
  have h (c i) : C (sample V c i) := by unfold sample gogPair; cases c i <;> exact hV i _
  have eq : optExp1 (A := A) V = avg (fun c => ENNReal.ofReal (Opt A (sample V c))) := by
    have he (c : Bits n) : realP V (allFlip n c) = sample V c := by
      funext i; simp [realP, sample, allFlip, gogPair]; cases c i <;> rfl
    change avg (fun c => ENNReal.ofReal (Opt A (realP V c))) = _
    unfold avg
    rw [← Equiv.sum_comp (allFlip n) (fun c => ENNReal.ofReal (Opt A (realP V c)))]
    simp_rw [he]
  rw [eq, avgMul]
  refine le_trans ?_ (pushAvg F.seed (fun c ω => bernExp q (fun H => avg (pZ F V ω c H))))
  exact avgLe fun c => hs.2.2 _ (h c) q hq

private lemma replayPart {A : Regime} {n m : ℕ} (F : FDAlg A n m)
    (V : Fin n → Fin 2 → Buyer m) (hV : ∀ i t, (V i t).Valid A)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (ω : F.Ω) :
    ENNReal.ofReal (1-q) * mixAvg q (pZ F V ω) ≤ mixAvg q (pX F V ω) := by
  unfold mixAvg
  rw [reorder q (pZ F V ω), reorder q (pX F V ω), mul_left_comm]
  apply mul_le_mul_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun π _ => oneOrder F V hV hq ω π


private lemma fullReduction (A : Regime) {n m : ℕ} (C : Buyer m → Prop) (hC : ∀ b, C b → b.Valid A)
    (F : FDAlg A n m) (S : KSPI A n 1) (Γ : ℝ → ℝ) (β : ℝ)
    (hF : F.Smooth C Γ) (hSv : S.Valid)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (H : Fin n → Bool) (π : Equiv.Perm (Fin n)) (ω : F.Ω) (ωs : Fin m → S.Ω)
        (ρ : Equiv.Perm (Fin n)) (s' r' : Fin n → Buyer m),
        (∀ i, C (s' i)) → (∀ i, C (r' i)) → Feasible A (alg3 F S H π ω ωs ρ s' r')) ∧
    ∀ ρ : Equiv.Perm (Fin n), S.Competitive β ρ →
      ∀ V : Fin n → Fin 2 → Buyer m, (∀ i t, C (V i t)) →
      ENNReal.ofReal (β * (1 - q) * Γ q) * optExp1 (A := A) V ≤ alg3Exp F S q ρ V := by
  constructor
  · intro H π ω w ρ s r hs hr
    exact feasibleThree F S hSv H π ω w ρ s r (fun i => hC _ (hs i)) (fun i => hC _ (hr i))
  intro ρ hc V hV
  have hv (i t) := hC _ (hV i t)
  rw [mul_assoc β, ENNReal.ofReal_mul hc.1.1, ENNReal.ofReal_mul (sub_nonneg.mpr hq.2),
      mul_assoc, mul_assoc (ENNReal.ofReal (1-q))]
  have hx : ENNReal.ofReal (1-q) * (ENNReal.ofReal (Γ q) * optExp1 (A := A) V) ≤
      pexp F.seed (fun ω => mixAvg q (pX F V ω)) := by
    refine (mul_le_mul_right (smoothPart F hF V hV hq) _).trans ?_
    exact (pushMul _ _ _).trans (pushLe _ (replayPart F V hv hq))
  refine (mul_le_mul_right hx _).trans ?_
  exact (pushMul _ _ _).trans (pushLe _ (fun ω => compThree F S hSv V hv ρ hc ω q))


private lemma discrete {n : ℕ} (a : Fin n → Item) (ha : ∀ i, ItemValid .indivisible (a i)) :
    itemOpt .indivisible a = maxOrZero (Finset.univ.filter (fun i => (a i).2 = 1))
      (fun i => (a i).1) := by
  let s := Finset.univ.filter (fun i => (a i).2 = 1)
  let p := fun i => (a i).1
  let v := maxOrZero s p
  have hn : 0 ≤ v := by
    unfold v maxOrZero
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (ha i).1.trans (Finset.le_sup' p hi)
    · exact le_rfl
  apply IsGreatest.csSup_eq
  constructor
  · change ∃ y, ItemFeasible .indivisible a y ∧ v = ∑ i, (a i).1 * y i
    unfold v maxOrZero
    split_ifs with h
    · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' h p
      refine ⟨fun k => if k = i then 1 else 0, ⟨?_, by simp⟩, ?_⟩
      · intro k
        dsimp only
        split_ifs with hk
        · subst k
          exact ⟨by simp [Regime.dom], (Finset.mem_filter.mp hi).2.ge⟩
        · exact ⟨by simp [Regime.dom], (dom01 (ha k).2).1⟩
      · simpa [mul_ite] using he
    · exact ⟨fun _ => 0, ⟨fun i => ⟨by simp [Regime.dom], (dom01 (ha i).2).1⟩, by simp⟩, by simp⟩
  · rintro _ ⟨y, hy, rfl⟩
    calc
      _ ≤ ∑ i, v * y i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hd : y i = 0 ∨ y i = 1 := (hy.1 i).1
        rcases hd with h|h
        · simp [h]
        · have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            le_antisymm (dom01 (ha i).2).2 (h ▸ (hy.1 i).2)⟩
          rw [h, mul_one, mul_one]
          unfold v maxOrZero
          rw [dif_pos (show s.Nonempty from ⟨i, hi⟩)]
          exact Finset.le_sup' p hi
      _ ≤ v := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hn hy.2





private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Key := WithBot (Lex (ℝ × ℕ))
private abbrev Assign (n : ℕ) := Fin n → Perm 2
private abbrev Expmt (n : ℕ) := Ranks n × Assign n

private lemma supply {n : ℕ} {r : Fin n → Item} (hr : ∀ i, ItemValid .indivisible (r i)) (i) :
    (r i).2 = 0 ∨ (r i).2 = 1 := (hr i).2

private lemma prev {n : ℕ} (ρ : Perm n) (r : Fin n → Item) (i j : Fin n) :
    (j, r j) ∈ prefixOf ρ r i ↔ ρ.symm j < ρ.symm i := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := List.mem_map.mp h
    have eq : ρ k = j := congrArg Prod.fst he
    rw [← eq, Equiv.symm_apply_apply]
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  · intro h
    exact List.mem_map.mpr ⟨ρ.symm j, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h⟩,
      by simp⟩

private lemma valid7 (n : ℕ) : (alg7 n).Valid := by
  classical
  intro ω s ρ r _ hr
  change Ranks n at ω
  let beat := alg7Beats ω (alg7Threshold ω s)
  let win := fun i => (∀ e ∈ prefixOf ρ r i, ¬ beat e.1 e.2) ∧ beat i (r i)
  change ItemFeasible .indivisible r (fun i => if win i then 1 else 0)
  constructor
  · intro i
    dsimp only
    split_ifs with h
    · exact ⟨by simp [Regime.dom], h.2.1.ge⟩
    · exact ⟨by simp [Regime.dom], (dom01 (hr i).2).1⟩
  · by_cases h : ∃ i, win i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), if_pos hi]
      intro j _ hji
      apply if_neg
      intro hj
      rcases lt_or_gt_of_ne (ρ.symm.injective.ne hji) with hlt|hgt
      · exact hi.1 _ ((prev _ _ _ _).mpr hlt) hj.2
      · exact hj.1 _ ((prev _ _ _ _).mpr hgt) hi.2
    · push Not at h
      simp [h]

private lemma takes {n : ℕ} (ω : Ranks n) (s : Fin 1 → Fin n → Item) (ρ : Perm n) (r : Fin n → Item)
    (h : ∃ i, alg7Beats ω (alg7Threshold ω s) i (r i)) :
    ∃ i, alg7Beats ω (alg7Threshold ω s) i (r i) ∧ spiRun (alg7 n) ω s ρ r i = 1 := by
  classical
  let beat := alg7Beats ω (alg7Threshold ω s)
  let A := Finset.univ.filter fun i => beat i (r i)
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image A ρ.symm
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hwin := (Finset.mem_filter.mp hk).2
  refine ⟨k, hwin, ?_⟩
  simp only [spiRun, alg7]
  apply if_pos
  refine ⟨?_, hwin⟩
  intro e he hb
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have lt := of_decide_eq_true (List.mem_filter.mp hj).2
  have le := hmin (ρ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  rw [Equiv.symm_apply_apply] at le
  exact lt.not_ge le

private noncomputable def val7 {n : ℕ} (V : Fin n → Fin 2 → Item) (ρ : Perm n) (p : Expmt n) : ℝ :=
  ∑ i, (gogReal V p.2 i).1 * spiRun (alg7 n) p.1 (gogSamples V p.2) ρ (gogReal V p.2) i

private noncomputable def opt7 {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) : ℝ :=
  itemOpt .indivisible (gogReal V p.2)

private noncomputable def sk {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) : Key :=
  key (gogSamples V p.2 0 i) (p.1 (Sum.inl i))

private noncomputable def rk {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) : Key :=
  key (gogReal V p.2 i) (p.1 (Sum.inr i))

private def sp {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) := (gogSamples V p.2 0 i).2 = 1
private def rp {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) := (gogReal V p.2 i).2 = 1
private def high (t : ℝ) (a : Item) := a.2 = 1 ∧ t ≤ a.1
private def realHigh {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :=
  ∃ i, high t (gogReal V p.2 i)
private def sampleHigh {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :=
  ∃ i, high t (gogSamples V p.2 0 i)
private def beats {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) :=
  rp V p i ∧ ∀ j, sp V p j → sk V p j < rk V p i
private def bad {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :=
  ∃ i, beats V p i ∧ (gogReal V p.2 i).1 < t

private lemma keyLe {n : ℕ} {V : Fin n → Fin 2 → Item} {p : Expmt n} {i j : Fin n}
    (h : sk V p j < rk V p i) : (gogSamples V p.2 0 j).1 ≤ (gogReal V p.2 i).1 :=
  (Prod.Lex.le_iff'.mp (WithBot.coe_le_coe.mp h.le)).1

private lemma keyNe {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i j) : sk V p j ≠ rk V p i := by
  intro h
  have he := WithBot.coe_eq_coe.mp h
  have eq : (p.1 (Sum.inl j)).val = (p.1 (Sum.inr i)).val := congrArg (fun x => (ofLex x).2) he
  have f := p.1.injective (Fin.ext eq)
  contradiction

private lemma success {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) {p : Expmt n} {t : ℝ} (hb : ∃ i, beats V p i) (hn : ¬ bad V t p) :
    t ≤ val7 V ρ p := by
  have iff (i) : beats V p i ↔ alg7Beats p.1 (alg7Threshold p.1 (gogSamples V p.2)) i (gogReal V p.2 i) := by
    unfold beats alg7Beats alg7Threshold
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    simp [sp, rp, sk, rk]
  obtain ⟨i, hi, h⟩ := takes p.1 _ ρ _ (hb.imp fun j hj => (iff j).mp hj)
  have he : t ≤ (gogReal V p.2 i).1 := le_of_not_gt fun ht => hn ⟨i, (iff i).mpr hi, ht⟩
  have hy := valid7 n p.1 (gogSamples V p.2) ρ (gogReal V p.2) (fun _ j => hv j _) (fun j => hv j _)
  unfold val7
  refine le_trans ?_ (Finset.single_le_sum (fun j _ =>
    mul_nonneg (hv j _).1 (dom01 (hy.1 j).1).1) (Finset.mem_univ i))
  rw [h, mul_one]; exact he

private def side {n : ℕ} (H : Fin n → Bool) : Equiv.Perm (Fin n ⊕ Fin n) := by
  let f : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.elim
    (fun i => if H i then Sum.inr i else Sum.inl i)
    (fun i => if H i then Sum.inl i else Sum.inr i)
  have h : Function.Involutive f := by
    rintro (i|i) <;> cases e : H i <;> simp [f,e]
  exact ⟨f, f, h, h⟩

private def move {n : ℕ} (H : Fin n → Bool) (p : Expmt n) : Expmt n :=
  ((side H).trans p.1, fun i => if H i then (Equiv.swap 0 1).trans (p.2 i) else p.2 i)

private lemma moveTwice {n : ℕ} (H : Fin n → Bool) (p : Expmt n) : move H (move H p) = p := by
  apply Prod.ext
  · ext z; rcases z with i|i <;> cases e : H i <;> simp [move, side, e]
  · funext i; ext j; cases e : H i <;> simp [move, e]

private def movePerm {n : ℕ} (H : Fin n → Bool) : Equiv.Perm (Expmt n) :=
  ⟨move H, move H, moveTwice H, moveTwice H⟩

private lemma moved {n : ℕ} (V : Fin n → Fin 2 → Item) (H : Fin n → Bool) (p : Expmt n)
    (i : Fin n) (e : H i = true) :
    gogSamples V (move H p).2 0 i = gogReal V p.2 i ∧
    gogReal V (move H p).2 i = gogSamples V p.2 0 i ∧
    sk V (move H p) i = rk V p i ∧ rk V (move H p) i = sk V p i := by
  have h0 : (0:Fin 1).castSucc = (0:Fin 2) := rfl
  have h1 : Fin.last 1 = 1 := rfl
  simp [move, sk, rk, side, e, gogReal, gogSamples, h0, h1]

private lemma unmoved {n : ℕ} (V : Fin n → Fin 2 → Item) (H : Fin n → Bool) (p : Expmt n)
    (i : Fin n) (e : H i = false) :
    gogSamples V (move H p).2 0 i = gogSamples V p.2 0 i ∧
    gogReal V (move H p).2 i = gogReal V p.2 i := by
  simp [move, e, gogReal, gogSamples]

private abbrev allB {n : ℕ} : Fin n → Bool := fun _ => true

private lemma highFlip {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :
    realHigh V t (move allB p) ↔ sampleHigh V t p := by
  unfold realHigh sampleHigh
  simp_rw [fun i => (moved V allB p i rfl).2.1]

private noncomputable def free {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) : Fin n → Bool := by
  classical
  exact fun i => decide (∀ j, ¬ high t (V i j))

private lemma freeAct {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) (i : Fin n)
    (hr : ¬ high t (gogReal V p.2 i)) (hs : ¬ high t (gogSamples V p.2 0 i)) : free V t i = true := by
  classical
  unfold free
  apply decide_eq_true
  intro j
  obtain ⟨k,rfl⟩ := (p.2 i).surjective j
  fin_cases k
  · exact hs
  · exact hr

private lemma freeKeep {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :
    (realHigh V t (move (free V t) p) ↔ realHigh V t p) ∧
    (sampleHigh V t (move (free V t) p) ↔ sampleHigh V t p) := by
  classical
  have h (i) : (high t (gogReal V (move (free V t) p).2 i) ↔ high t (gogReal V p.2 i)) ∧
      (high t (gogSamples V (move (free V t) p).2 0 i) ↔ high t (gogSamples V p.2 0 i)) := by
    cases e : free V t i with
    | false => rw [(unmoved V _ p i e).1, (unmoved V _ p i e).2]; simp
    | true =>
      unfold free at e
      have hh := of_decide_eq_true e
      exact ⟨iff_of_false (hh _) (hh _), iff_of_false (hh _) (hh _)⟩
  exact ⟨exists_congr fun i => (h i).1, exists_congr fun i => (h i).2⟩

private lemma notBadBoth {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n)
    (hs : ¬ sampleHigh V t p) (h : bad V t p) : ¬ bad V t (move (free V t) p) := by
  intro h'
  let H := free V t
  obtain ⟨i, hi, hlow⟩ := h
  obtain ⟨j, hj, hlow'⟩ := h'
  have h1 := moved V H p i (freeAct V t p i (fun h => hlow.not_ge h.2) (fun h => hs ⟨i,h⟩))
  have h2 := moved V H (move H p) j (freeAct V t (move H p) j (fun h => hlow'.not_ge h.2)
    (fun h => hs ((freeKeep V t p).2.mp ⟨j,h⟩)))
  rw [moveTwice] at h2
  have a := hi.2 j (by unfold sp; rw [h2.1]; exact hj.1)
  have b := hj.2 i (by unfold sp; rw [h1.1]; exact hi.1)
  rw [h2.2.2.1] at a
  rw [h1.2.2.1] at b
  exact a.not_ge b.le

private lemma pairWins {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) (p : Expmt n) (t : ℝ) (hr : realHigh V t p) (hs : sampleHigh V t p) :
    t ≤ val7 V ρ p ∨ t ≤ val7 V ρ (move allB p) := by
  classical
  by_cases h : ∃ i, beats V p i
  · left
    refine success hv ρ h ?_
    rintro ⟨i, hi, hlo⟩
    obtain ⟨j,hj⟩ := hs
    exact hlo.not_ge (hj.2.trans (keyLe (hi.2 j hj.1)))
  · right
    obtain ⟨i, hi⟩ := hr
    let A := Finset.univ.filter (rp V p)
    obtain ⟨k, hk, hm⟩ := Finset.exists_max_image A (rk V p)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩
    have he : ¬ ∀ j, sp V p j → sk V p j < rk V p k :=
      fun hg => h ⟨k, (Finset.mem_filter.mp hk).2, hg⟩
    push Not at he
    obtain ⟨j, hj, hjk⟩ := he
    have e (i) := moved V allB p i rfl
    apply success hv ρ (p := move allB p)
    · refine ⟨j, ?_, ?_⟩
      · unfold rp; rw [(e j).2.1]; exact hj
      · intro l hl
        unfold sp at hl
        rw [(e l).1] at hl
        rw [(e l).2.2.1, (e j).2.2.2]
        exact (hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)).trans_lt
          (lt_of_le_of_ne hjk (keyNe V p k j).symm)
    · rintro ⟨l, hl, hlo⟩
      have hh := keyLe (hl.2 i (by unfold sp; rw [(e i).1]; exact hi.1))
      rw [(e i).1] at hh
      exact hlo.not_ge (hi.2.trans hh)

private lemma aloneWins {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) (p : Expmt n) (t : ℝ) (hr : realHigh V t p) (hs : ¬ sampleHigh V t p) :
    t ≤ val7 V ρ p ∨ t ≤ val7 V ρ (move (free V t) p) := by
  have beat (z : Expmt n) (h1 : realHigh V t z) (h2 : ¬ sampleHigh V t z) : ∃ i, beats V z i := by
    obtain ⟨i,hi⟩ := h1
    refine ⟨i, hi.1, ?_⟩
    intro j hj
    have ht : (gogSamples V z.2 0 j).1 < t := lt_of_not_ge (fun h => h2 ⟨j,hj,h⟩)
    exact WithBot.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inl (ht.trans_le hi.2)))
  by_cases h : bad V t p
  · have he := freeKeep V t p
    exact Or.inr (success hv ρ (beat _ (he.1.mpr hr) (mt he.2.mp hs)) (notBadBoth V t p hs h))
  · exact Or.inl (success hv ρ (beat p hr hs) h)

private lemma benchHigh {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (p : Expmt n) (t : ℝ) (ht : 0 < t) (ho : t ≤ opt7 V p) : realHigh V t p := by
  unfold opt7 at ho
  rw [discrete (gogReal V p.2) (fun i => hv i _), maxOrZero] at ho
  split at ho
  · rename_i h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' h (fun i => (gogReal V p.2 i).1)
    exact ⟨i, (Finset.mem_filter.mp hi).2, ho.trans_eq he⟩
  · exact (not_lt_of_ge ho ht).elim

private noncomputable def mark (t a : ℝ) : ℝ := if t ≤ a then 1 else 0

private lemma duo {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) (t : ℝ) (ht : 0 < t) (p : Expmt n) :
    let f := fun z => mark t (val7 V ρ z)
    let g := fun z => mark t (opt7 V z)
    let A := move (allB (n := n))
    let B := move (free V t)
    g p + g (A p) ≤ f p + f (A p) + f (B p) + f (B (A p)) := by
  intro f g A B
  have mm : B (A p) = A (B p) := by
    apply Prod.ext
    · ext z; rcases z with i|i <;> cases e : free V t i <;> simp [A, B, move, side, e, allB]
    · funext i; ext j; cases e : free V t i <;> simp [A, B, move, e, allB]
  have alt : realHigh V t (A p) ↔ sampleHigh V t p := highFlip _ _ _
  have alt' : sampleHigh V t (A p) ↔ realHigh V t p := by
    have h := highFlip V t (A p)
    unfold A at h
    rw [moveTwice] at h
    exact h.symm
  have hpair : realHigh V t p → sampleHigh V t p →
      (t ≤ val7 V ρ p ∨ t ≤ val7 V ρ (A p)) ∧
      (t ≤ val7 V ρ (B p) ∨ t ≤ val7 V ρ (B (A p))) := by
    intro hr hs
    rw [mm]
    exact ⟨pairWins hv ρ p t hr hs, pairWins hv ρ (B p) t ((freeKeep V t p).1.mpr hr)
      ((freeKeep V t p).2.mpr hs)⟩
  have ha := aloneWins hv ρ p t
  have hb := aloneWins hv ρ (A p) t
  have h1 := benchHigh hv p t ht
  have h2 := benchHigh hv (A p) t ht
  change realHigh V t p → ¬ sampleHigh V t p → t ≤ val7 V ρ p ∨ t ≤ val7 V ρ (B p) at ha
  change realHigh V t (A p) → ¬ sampleHigh V t (A p) →
    t ≤ val7 V ρ (A p) ∨ t ≤ val7 V ρ (B (A p)) at hb
  unfold f g mark
  grind

private lemma markBound {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) (t : ℝ) (ht : 0 < t) :
    (∑ p, mark t (opt7 V p)) ≤ 2 * ∑ p, mark t (val7 V ρ p) := by
  let A := movePerm (allB (n := n))
  let B := movePerm (free V t)
  let g := fun z => mark t (opt7 V z)
  let f := fun z => mark t (val7 V ρ z)
  have h : ∑ p, (g p + g (A p)) ≤ ∑ p, (f p + f (A p) + f (B p) + f ((A.trans B) p)) :=
    Finset.sum_le_sum fun p _ => duo hv ρ t ht p
  simp only [Finset.sum_add_distrib, Equiv.sum_comp] at h
  change (∑ p, g p) ≤ 2 * ∑ p, f p
  linarith only [h]

private lemma markInt (a : ℝ) : IntegrableOn (fun t => mark t a) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), mark t a) = max a 0 := by
  have e : (fun t => mark t a) = (Set.Iic a).indicator (fun _ => (1:ℝ)) := by
    funext t; simp [mark, Set.indicator]
  rw [e]
  constructor
  · apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  · rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_one]

private lemma expectation {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) : ENNReal.ofReal (1/2) * ∑ p, ENNReal.ofReal (opt7 V p) ≤
      ∑ p, ENNReal.ofReal (val7 V ρ p) := by
  have hi (a : Expmt n → ℝ) (p) (_ : p ∈ Finset.univ) := (markInt (a p)).1
  have h := setIntegral_mono_on (integrable_finsetSum _ (hi (opt7 V)))
    ((integrable_finsetSum _ (hi (val7 V ρ))).const_mul 2) measurableSet_Ioi
    (fun t ht => markBound hv ρ t ht)
  rw [integral_finsetSum _ (hi (opt7 V)), integral_const_mul, integral_finsetSum _ (hi (val7 V ρ))] at h
  simp_rw [fun a => (markInt a).2] at h
  have e (a : Expmt n → ℝ) : (∑ p, ENNReal.ofReal (a p)) = ENNReal.ofReal (∑ p, max (a p) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => le_max_right _ _)]
    simp
  rw [e (opt7 V), e (val7 V ρ), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h])

private lemma uniformAvg {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ≥0∞) :
    pexp (RandomSource.ofPMF (PMF.uniformOfFintype Ω)) f = avg f := by
  letI : MeasurableSpace Ω := ⊤
  haveI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  change (∫⁻ i, f i ∂(PMF.uniformOfFintype Ω).toMeasure) = _
  rw [lintegral_fintype]
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.uniformOfFintype_apply, mul_comm]

private lemma half7 (n : ℕ) (ρ : Perm n) : (alg7 n).Competitive (1/2) ρ := by
  refine ⟨by norm_num, ?_⟩
  intro V hv
  let f := fun σ : Assign n => ENNReal.ofReal (itemOpt .indivisible (gogReal V σ))
  let g := fun ω : Ranks n => fun σ : Assign n => ENNReal.ofReal (val7 V ρ (ω,σ))
  change ENNReal.ofReal (1/2) * avg f ≤ pexp (RandomSource.ofPMF (PMF.uniformOfFintype (Ranks n)))
    (fun ω => avg (g ω))
  rw [uniformAvg, ← avgConst (X := Ranks n) (avg f)]
  have e (z : Ranks n → Assign n → ℝ≥0∞) : avg (fun ω => avg (z ω)) =
      (Fintype.card (Ranks n) : ℝ≥0∞)⁻¹ * (Fintype.card (Assign n) : ℝ≥0∞)⁻¹ *
        (∑ p : Expmt n, z p.1 p.2) := by
    unfold avg; rw [Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]
  rw [e (fun _ => f), e g, mul_left_comm]
  exact mul_le_mul_right (expectation hv ρ) _



private lemma emono {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avgR f ≤ avgR g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

private lemma ec {X : Type} [Fintype X] [Nonempty X] (c : ℝ) : avgR (fun _ : X => c) = c := by
  have h : (Fintype.card X:ℝ) ≠ 0 := by positivity
  simp [avgR, ← mul_assoc, h]



private lemma ereindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avgR (fun x => f (e x)) = avgR f := by unfold avgR; rw [Equiv.sum_comp, Fintype.card_congr e]

private lemma ofAvg {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (avgR f) = avg (fun x => ENNReal.ofReal (f x)) := by
  unfold avgR avg
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun x _ => h x)]



namespace Greedy
open MeasureTheory

private noncomputable def rev {m : ℕ} (p : Vec m) := ∑ j, p j
private noncomputable def gain {m : ℕ} (b : Buyer m) (p : Vec m) :=
  b.v (ind (b.d p)) - ∑ j ∈ b.d p, p j

private lemma priceUpdate {m : ℕ} {b : Buyer m} (hb : XOSBuyer b) {p : Vec m} (hp : 0 ≤ p) :
    p ≤ (alg4Step p b).2 ∧ rev (alg4Step p b).2 = rev p + gain b p := by
  let S := b.d p
  let a := b.q (ind S)
  have eq (T : Finset (Fin m)) (u : Vec m) : dot u (ind T) = ∑ j ∈ T, u j := by
    simp [dot, ind, mul_ite, Finset.sum_ite_mem]
  have h := hb.2.1.2 _ (ind_inDom S)
  have ha : ∑ j ∈ S, a j = b.v (ind S) := (eq S a).symm.trans h.2.1
  constructor
  · intro j
    change p j ≤ if j ∈ S then a j else p j
    split_ifs with hj
    · have sub : ind (S.erase j) ≤ ind S := by
        intro k; simp only [ind, Finset.mem_erase]; split_ifs <;> grind
      have hl := h.2.2 _ (ind_inDom _) sub
      rw [eq] at hl
      have hd := hb.2.2 p hp (S.erase j)
      change b.v (ind (S.erase j)) - _ ≤ b.v (ind S) - ∑ k ∈ S, p k at hd
      change ∑ k ∈ S.erase j, a k ≤ _ at hl
      linarith only [hd, hl, ha, Finset.sum_erase_add S p hj, Finset.sum_erase_add S a hj]
    · exact le_rfl
  · change (∑ j, if j ∈ S then a j else p j) = (∑ j, p j) + (b.v (ind S) - ∑ j ∈ S, p j)
    rw [← Finset.sum_sdiff (f := fun j => if j ∈ S then a j else p j) (Finset.subset_univ S),
      ← Finset.sum_sdiff (f := p) (Finset.subset_univ S)]
    have e1 : (∑ j ∈ Finset.univ \ S, if j ∈ S then a j else p j) = ∑ j ∈ Finset.univ \ S, p j :=
      Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_sdiff.mp hj).2
    have e2 : (∑ j ∈ S, if j ∈ S then a j else p j) = ∑ j ∈ S, a j :=
      Finset.sum_congr rfl fun j hj => if_pos hj
    rw [e1,e2,ha]; ring

private lemma anti {m : ℕ} {b : Buyer m} (hb : XOSBuyer b) {p r : Vec m} (hp : 0 ≤ p) (h : p ≤ r) :
    gain b r ≤ gain b p := by
  unfold gain
  exact (sub_le_sub le_rfl (Finset.sum_le_sum fun j _ => h j)).trans (hb.2.2 p hp (b.d r))

private lemma welfareBound {n m : ℕ} (b : Fin n → Buyer m) (hb : ∀ i, XOSBuyer (b i))
    (p : Vec m) (hp : 0 ≤ p) : Opt .indivisible b ≤ (∑ i, gain (b i) p) + rev p := by
  apply csSup_le
  · exact ⟨_, 0, ⟨fun _ _ => by simp [Regime.dom], fun _ => by simp⟩, rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  have h (i) : (b i).v (x i) ≤ gain (b i) p + dot p (x i) := by
    let T := Finset.univ.filter fun j => x i j = 1
    have e : x i = ind T := by
      funext j
      rcases (show x i j = 0 ∨ x i j = 1 from hx.1 i j) with h|h <;> simp [ind,T,h]
    rw [e]
    have hd := (hb i).2.2 p hp T
    unfold gain
    have he : dot p (ind T) = ∑ j ∈ T, p j := by simp [dot, ind, mul_ite, Finset.sum_ite_mem]
    rw [he]; linarith
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add_right
  unfold dot
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hp j) (hx.2 j)

private noncomputable def run {n m : ℕ} (b : Fin n → Buyer m) (π : Perm n) (I : Finset (Fin n)) : ℕ → Vec m
  | 0 => 0
  | t+1 => if ht : t < n then if (⟨t,ht⟩ : Fin n) ∈ I then
      (alg4Step (run b π I t) (b (π ⟨t,ht⟩))).2 else run b π I t else run b π I t

private noncomputable def finalP {n m : ℕ} (b : Fin n → Buyer m) (π : Perm n) (I : Finset (Fin n)) := run b π I n

private lemma maskEq {n m : ℕ} (b : Fin n → Buyer m) (π : Perm n) (I : Finset (Fin n))
    (J : Finset (Fin n)) (t : ℕ) (he : ∀ i : Fin n, i.val < t → (i ∈ I ↔ i ∈ J)) :
    run b π I t = run b π J t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := ih fun i hi => he i (by omega)
    rw [run, run, h]
    split_ifs with ht hi hj <;> first | rfl | grind

private lemma stable {n m : ℕ} (b : Fin n → Buyer m) (π : Perm n) (I : Finset (Fin n))
    (t : ℕ) (he : ∀ i ∈ I, i.val < t) : finalP b π I = run b π I t := by
  have h (k : ℕ) : run b π I (t+k) = run b π I t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ,run]
      split_ifs with h1 h2
      · have := he _ h2; simp at this
      · exact ih
      · exact ih
  by_cases ht : t ≤ n
  · simpa [Nat.add_sub_of_le ht, finalP] using h (n-t)
  · have h' : ∀ k, run b π I (n+k) = run b π I n := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Nat.add_succ, run, dif_neg (by omega)]; exact ih
    simpa [Nat.add_sub_of_le (le_of_not_ge ht), finalP] using (h' (t-n)).symm

private lemma lastStep {n m : ℕ} (b : Fin n → Buyer m) (π : Perm n) (I : Finset (Fin n))
    (i : Fin n) (hi : ∀ j ∈ I, j < i) :
    finalP b π (insert i I) = (alg4Step (finalP b π I) (b (π i))).2 := by
  rw [stable b π _ (i.val+1) (by intro j hj; rcases Finset.mem_insert.mp hj with rfl|h; omega; exact Nat.lt_succ_of_lt (hi j h)),
    stable b π I i.val (fun j hj => hi j hj), run, dif_pos i.isLt]
  simp only [Fin.eta, Finset.mem_insert_self, if_true]
  rw [maskEq b π _ I i.val (by intro j hj; simp [show j ≠ i by omega])]

private lemma permEq {n m : ℕ} (b : Fin n → Buyer m) (π σ : Perm n) (I : Finset (Fin n))
    (he : ∀ i ∈ I, π i = σ i) : finalP b π I = finalP b σ I := by
  suffices aux : ∀ t, run b π I t = run b σ I t from aux n
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih]
    split_ifs with h1 h2
    · rw [he _ h2]
    all_goals rfl

private lemma invariant {n m : ℕ} (b : Fin n → Buyer m) (hb : ∀ i, XOSBuyer (b i))
    (π : Perm n) (I : Finset (Fin n)) : 0 ≤ finalP b π I ∧
    (∑ i ∈ I, gain (b (π i)) (finalP b π I)) ≤ rev (finalP b π I) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases he : I.Nonempty
    · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image I id he
      let J := I.erase i
      have ht (j) (h : j ∈ J) : j < i := lt_of_le_of_ne (hm j (Finset.mem_of_mem_erase h)) (Finset.mem_erase.mp h).1
      obtain ⟨hp,hs⟩ := ih J (Finset.erase_ssubset hi)
      have hh := priceUpdate (hb (π i)) hp
      rw [← Finset.insert_erase hi, lastStep b π J i ht, Finset.sum_insert (Finset.notMem_erase _ _), hh.2]
      refine ⟨hp.trans hh.1, ?_⟩
      rw [add_comm]
      exact add_le_add ((Finset.sum_le_sum fun j _ => anti (hb (π j)) hp hh.1).trans hs)
        (anti (hb (π i)) hp hh.1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, stable b π ∅ 0 (by simp)]; simp [run,rev]

private noncomputable def mean {n m : ℕ} (b : Fin n → Buyer m) (I : Finset (Fin n)) :=
  avgR fun π => rev (finalP b π I)

private lemma stepBound {n m : ℕ} (b : Fin n → Buyer m) (hb : ∀ i, XOSBuyer (b i))
    (I : Finset (Fin n)) (i : Fin n) (hi : ∀ j ∈ I, j < i) :
    mean b I ≤ mean b (insert i I) ∧
    Opt .indivisible b ≤ 2 * mean b I + ((n:ℝ)-I.card) * (mean b (insert i I)-mean b I) := by
  let X := fun (π : Perm n) => rev (finalP b π I)
  let g := fun j (π : Perm n) => gain (b (π j)) (finalP b π I)
  have eq : mean b (insert i I) = mean b I + avgR (g i) := by
    unfold mean avgR
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun π _ => by dsimp only; rw [lastStep b π I i hi]; exact (priceUpdate (hb _) (invariant b hb π I).1).2
  let J := Finset.univ \ I
  have hs (j) (hj : j ∈ J) : avgR (g j) = avgR (g i) := by
    let e := Equiv.mulRight (Equiv.swap i j)
    have h (π : Perm n) : g i (e π) = g j π := by
      have h1 : e π i = π j := by simp [e]
      have h2 := permEq b (e π) π I (by
        intro k hk
        have hki := (hi k hk).ne
        have hkj : k ≠ j := by intro e; subst k; exact (Finset.mem_sdiff.mp hj).2 hk
        simp [e, Equiv.swap_apply_of_ne_of_ne hki hkj])
      unfold g; rw [h1,h2]
    simpa only [h] using ereindex e (g i)
  have point (π : Perm n) : Opt .indivisible b ≤ 2 * X π + ∑ j ∈ J, g j π := by
    obtain ⟨hp,hs⟩ := invariant b hb π I
    have hw := welfareBound b hb _ hp
    rw [← Equiv.sum_comp π (fun j => gain (b j) (finalP b π I)),
      ← Finset.sum_sdiff (Finset.subset_univ I)] at hw
    unfold X J g
    linarith
  have h := emono point
  rw [ec] at h
  have et : avgR (fun π => 2 * X π + ∑ j ∈ J, g j π) = 2 * mean b I + ∑ j ∈ J, avgR (g j) := by
    unfold avgR mean
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_comm (s := Finset.univ) (t := J),
      ← Finset.mul_sum, mul_left_comm]
    rfl
  rw [et, Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul] at h
  have card : (J.card:ℝ) = (n:ℝ)-I.card := by
    unfold J; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_univ I)]
  rw [card] at h
  constructor
  · apply emono
    intro π
    rw [lastStep b π I i hi]
    exact Finset.sum_le_sum fun j _ => (priceUpdate (hb _) (invariant b hb π I).1).1 j
  · rw [eq, add_sub_cancel_left]; exact h

private lemma optPos {n m : ℕ} (b : Fin n → Buyer m) (hb : ∀ i, XOSBuyer (b i)) :
    0 ≤ Opt .indivisible b := by
  apply le_csSup
  · refine ⟨∑ i, (b i).v 1, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact Finset.sum_le_sum fun i _ => (hb i).2.1.1.2.2 _ _ (hx.1 i) (fun _ => oneDom _)
      (fun j => (dom01 (hx.1 i j)).2)
  · exact ⟨0, ⟨fun _ _ => by simp [Regime.dom], fun _ => by simp⟩, by simp [fun i => (hb i).2.1.1.1]⟩

private lemma coeff {n m : ℕ} (b : Fin n → Buyer m) (hb : ∀ i, XOSBuyer (b i))
    (a : ℝ) (ha : a = (n:ℝ)-1 ∨ (n = 1 ∧ a = 1)) (ha0 : 0 < a) (I : Finset (Fin n)) :
    (2*a*I.card - I.card*((I.card:ℝ)-1)) * Opt .indivisible b ≤ 2*a*n * mean b I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases he : I.Nonempty
    · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image I id he
      let J := I.erase i
      have ht (j) (h : j ∈ J) : j < i := lt_of_le_of_ne (hm j (Finset.mem_of_mem_erase h)) (Finset.mem_erase.mp h).1
      have h := ih J (Finset.erase_ssubset hi)
      obtain ⟨mono,st⟩ := stepBound b hb J i ht
      have ei : insert i J = I := Finset.insert_erase hi
      rw [ei] at mono st
      have hj : (I.card:ℝ) = J.card + 1 := by exact_mod_cast (Finset.card_erase_add_one hi).symm
      have hn : I.card ≤ n := by simpa using Finset.card_le_univ I
      rw [hj]
      have hlt : J.card < n := by have := Finset.card_erase_add_one hi; unfold J; omega
      have h1 : (0:ℝ) < n - J.card := sub_pos.mpr (by exact_mod_cast hlt)
      rcases ha with ha|⟨ha,ha'⟩
      · subst a
        by_cases h2 : J.card + 2 ≤ n
        · have h3 : (0:ℝ) ≤ n - J.card - 2 := by
            have h' : (J.card:ℝ)+2 ≤ n := by exact_mod_cast h2
            linarith
          apply le_of_mul_le_mul_left _ h1
          linarith only [mul_le_mul_of_nonneg_left h h3,
            mul_le_mul_of_nonneg_left st (show 0 ≤ 2*((n:ℝ)-1)*n by positivity)]
        · have heq : (J.card:ℝ) = n-1 := by
            have : J.card+1 = n := by omega
            have h' : (J.card:ℝ)+1 = n := by exact_mod_cast this
            linarith
          rw [heq] at h ⊢
          linarith only [h, mul_le_mul_of_nonneg_left mono (show 0 ≤ 2*((n:ℝ)-1)*n by positivity)]
      · have heq : J.card = 0 := by omega
        have zero : mean b J = 0 := by rw [Finset.card_eq_zero.mp heq]; simp [mean, stable b _ ∅ 0 (by simp), run, rev, ec]
        rw [heq, zero] at st
        rw [heq, ha']; subst n; norm_num at st ⊢; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp [mean, stable b _ ∅ 0 (by simp), run, rev, ec]

private def kept {n : ℕ} (H : Bits n) := Finset.univ.filter (fun j => H j = true)
private noncomputable def active {n m : ℕ} (b : Fin n → Buyer m) (π : Perm n) (H : Bits n) :=
  keepIf (H ∘ π.symm) b

private lemma algValue {n m : ℕ} (b : Fin n → Buyer m) (hb : ∀ i, XOSBuyer (b i))
    (π : Perm n) (H : Bits n) : rev (finalP b π (kept H)) ≤
    FD .indivisible (active b π H) (fdRun (alg4 n m) () π (active b π H)) := by
  let r := active b π H
  let x := fdRun (alg4 n m) () π r
  have hr (i) : (r i).Valid .indivisible := by
    unfold r active keepIf; split <;> [exact (hb i).2.1; exact bzero]
  have hx (i) : InDom .indivisible (x i) := ( (alg4 n m).step (savedState (alg4 n m) () π r i) i (r i)).1.2
  have st (t) : fdState (alg4 n m) () π r t = run b π (kept H) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      by_cases ht : t < n
      · have he : r (π ⟨t,ht⟩) = if H ⟨t,ht⟩ then b (π ⟨t,ht⟩) else Buyer.zero m := by simp [r,active,keepIf]
        have hstep : fdState (alg4 n m) () π r (t+1) =
            (alg4Step (fdState (alg4 n m) () π r t) (r (π ⟨t,ht⟩))).2 := by
          simp only [alg4,fdState,dif_pos ht]
        rw [hstep,ih,he,run,dif_pos ht]
        cases h : H ⟨t,ht⟩ <;> simp [h,kept,alg4Step, Buyer.zero] <;> rfl
      · rw [run,dif_neg ht,← ih]; simp only [alg4, fdState, dif_neg ht]
  have bound (t : ℕ) (ht : t ≤ n) (j : Fin m) :
      run b π (kept H) t j ≤ itemOpt .indivisible (itemsAt r x j) := by
    have valid (i) : ItemValid .indivisible (itemsAt r x j i) := ⟨((hr i).2 _ (hx i)).1 j, hx i j⟩
    induction t with
    | zero => exact optNN _ valid
    | succ t ih =>
      let i := π ⟨t,ht⟩
      let p := run b π (kept H) t
      have eq : x i = ind ((r i).d p) := by
        change ind ((r i).d (fdState (alg4 n m) () π r (π.symm i).val)) = _
        rw [st]; simp [p,i]
      have e : run b π (kept H) (t+1) = (alg4Step p (r i)).2 := by
        rw [← st]
        unfold p i
        rw [← st]
        simp only [alg4, fdState, dif_pos (show t < n from ht)]
      rw [e]
      change (if j ∈ (r i).d p then (r i).q (ind ((r i).d p)) j else p j) ≤ _
      split_ifs with h
      · let s := Finset.univ.filter fun k => (itemsAt r x j k).2 = 1
        have hm : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change x i j = 1
          rw [eq]; simp [ind,h]⟩
        rw [← eq, discrete _ valid, maxOrZero, dif_pos (show s.Nonempty from ⟨i,hm⟩)]
        exact Finset.le_sup' (fun k => (itemsAt r x j k).1) hm
      · exact ih (Nat.le_of_succ_le ht)
  rw [decompose _ _ hr hx]
  exact Finset.sum_le_sum fun j _ => bound n le_rfl j

private noncomputable def w {n : ℕ} (q : ℝ) (H : Bits n) := ∏ i, bernW q (H i)
private noncomputable def bit (a : Bool) : ℝ := if a then 1 else 0

private lemma moments {n : ℕ} (q : ℝ) (a : ℝ) :
    (∑ H : Bits n, w q H * (2*a*(kept H).card - (kept H).card*((kept H).card-1:ℝ))) =
      2*a*n*q - (n:ℝ)*(n-1)*q^2 := by
  have one (i : Fin n) : ∑ H : Bits n, w q H * bit (H i) = q := by
    let f := fun j (b : Bool) => bernW q b * (if j = i then bit b else 1)
    have eq (H : Bits n) : w q H * bit (H i) = ∏ j, f j (H j) := by
      simp only [w,f,Finset.prod_mul_distrib]
      simp
    simp_rw [eq]
    rw [← Fintype.prod_sum f]
    have e (j) : (∑ b, f j b) = if j=i then q else 1 := by
      by_cases h : j=i <;> simp [Fintype.sum_bool,f,bernW,bit,h] <;> ring
    simp_rw [e]
    simp
  have two (i j : Fin n) (hij : i ≠ j) : ∑ H : Bits n, w q H * (bit (H i) * bit (H j)) = q^2 := by
    let f := fun k (b : Bool) => bernW q b * ((if k = i then bit b else 1)*(if k=j then bit b else 1))
    have eq (H : Bits n) : w q H * (bit (H i)*bit (H j)) = ∏ k, f k (H k) := by
      simp only [w,f,Finset.prod_mul_distrib]
      simp
    simp_rw [eq]
    rw [← Fintype.prod_sum f]
    have e (k) : (∑ b, f k b) = (if k=i then q else 1)*(if k=j then q else 1) := by
      by_cases h : k=i <;> by_cases g : k=j <;> simp [Fintype.sum_bool,f,bernW,bit,h,g] <;> grind
    simp_rw [e,Finset.prod_mul_distrib]
    simp [pow_two]
  have c (H : Bits n) : ((kept H).card:ℝ) = ∑ i, bit (H i) := by simp [bit,kept,Finset.sum_boole]
  have pair (H : Bits n) : ((kept H).card:ℝ)*((kept H).card-1:ℝ) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, bit (H i)*bit (H j) := by
    rw [c, mul_sub, mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    cases h : H i <;> simp [bit]
  simp_rw [pair, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · calc
      _ = 2*a * ∑ i, ∑ H : Bits n, w q H * bit (H i) := by
        rw [Finset.sum_comm (s := Finset.univ (α := Fin n)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun H _ => by rw [← Finset.mul_sum, c]; ring
      _ = _ := by simp [one]; ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have each (i : Fin n) : (∑ H : Bits n, ∑ j ∈ Finset.univ.erase i, w q H * (bit (H i)*bit (H j))) =
        (n-1:ℝ)*q^2 := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun j hj => two i j (Finset.mem_erase.mp hj).1.symm)]
      simp [Nat.cast_sub (show 1 ≤ n from Nat.zero_lt_of_lt i.isLt)]
    simp_rw [each]
    simp; ring

private lemma smooth (n m : ℕ) : (alg4 n m).Smooth XOSBuyer (fun q => q-q^2/2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb h
    dsimp only
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb.2),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha.2)]
  · intro q hq; constructor <;> dsimp only <;> nlinarith [hq.1,hq.2]
  intro b hb q hq
  let W := Opt .indivisible b
  have hw : 0 ≤ W := optPos b hb
  have hq' : 0 ≤ q-q^2/2 := by nlinarith [hq.1,hq.2]
  let R := fun (H : Bits n) (π : Perm n) => ENNReal.ofReal (FD .indivisible (keepIf H b)
    (fdRun (alg4 n m) () π (keepIf H b)))
  change ENNReal.ofReal (q-q^2/2) * ENNReal.ofReal W ≤
    pexp (alg4 n m).seed (fun _ => bernExp q (fun H => avg (R H)))
  rw [pushConst]
  by_cases hn : n = 0
  · subst n
    have hz := welfareBound b hb 0 le_rfl
    simp [rev] at hz
    have e : W = 0 := le_antisymm hz hw
    simp [e]
  let a := if n=1 then (1:ℝ) else n-1
  have ha : a = (n:ℝ)-1 ∨ (n = 1 ∧ a = 1) := by unfold a; split <;> simp_all
  have hap : 0 < a := by
    unfold a; split <;> [norm_num; exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))]
  have nn (H : Bits n) : 0 ≤ w q H := probNN hq (H,H)
  have bound : (q-q^2/2)*W ≤ ∑ H : Bits n, w q H * mean b (kept H) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*a*n by positivity)
    calc
      _ ≤ (2*a*n*q - (n:ℝ)*(n-1)*q^2) * W := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hw
        rcases ha with e|⟨e,h⟩
        · rw [e]; exact le_of_eq (by ring)
        · rw [e,h]; push_cast; nlinarith [sq_nonneg q]
      _ ≤ _ := by
        rw [← moments, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun H _ => ?_
        rw [mul_assoc, mul_left_comm (2*a*n)]
        exact mul_le_mul_of_nonneg_left (coeff b hb a ha hap _) (nn H)
  have eq : bernExp q (fun H => avg (R H)) = bernExp q (fun H => avg (fun π => R (H ∘ π.symm) π)) := by
    have mix (f : Bits n → Perm n → ℝ≥0∞) : bernExp q (fun H => avg (f H)) =
        avg (fun π => bernExp q (fun H => f H π)) := by
      unfold bernExp avg
      rw [Finset.sum_comm (f := fun π H => ENNReal.ofReal (∏ i, bernW q (H i))* f H π), Finset.mul_sum]
      exact Finset.sum_congr rfl fun H _ => by rw [← Finset.mul_sum, mul_left_comm]
    rw [mix R, mix]
    congr 1; funext π
    symm
    apply Fintype.sum_equiv (π.arrowCongr (Equiv.refl Bool))
    intro H
    change ENNReal.ofReal (∏ i, bernW q (H i)) * R (H ∘ π.symm) π =
      ENNReal.ofReal (∏ i, bernW q (H (π.symm i))) * R (H ∘ π.symm) π
    rw [Equiv.prod_comp π.symm (fun i => bernW q (H i))]
  rw [eq, ← ENNReal.ofReal_mul hq']
  refine (ENNReal.ofReal_le_ofReal bound).trans ?_
  have hp (H : Bits n) (π : Perm n) : 0 ≤ rev (finalP b π (kept H)) :=
    Finset.sum_nonneg fun j _ => (invariant b hb π _).1 j
  have hm (H) : 0 ≤ mean b (kept H) := by
    unfold mean avgR; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun π _ => hp H π))
  rw [ENNReal.ofReal_sum_of_nonneg (fun H _ => mul_nonneg (nn H) (hm H))]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [ENNReal.ofReal_mul (nn H), mean, ofAvg _ (hp H)]
  exact mul_le_mul_right (avgLe (fun π => ENNReal.ofReal_le_ofReal (algValue b hb π H))) _

private lemma star : qStar ∈ Set.Icc (0:ℝ) 1 := by
  have h : 1 ≤ Real.sqrt 3 := by norm_num [Real.one_le_sqrt]
  unfold qStar
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr h), sub_le_self _ (by positivity)⟩

private lemma starEq : 1 / (6 * Real.sqrt 3) = 1/2 * (1-qStar) * (qStar-qStar^2/2) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold qStar
  field_simp
  nlinarith

private lemma efficiency (n m : ℕ) (H : Bits n) (π : Perm n) (ωs : Fin m → Ranks n)
    (ρ : Perm n) (s r : Fin n → Buyer m) :
    Cost.PolyBounded (alg3Cost (alg4 n m) (alg7 n) H π () ωs ρ s r) 10 (n+m) := by
  have h (f : Fin n → Item) (i) : (prefixOf ρ f i).length ≤ n := by
    unfold prefixOf
    rw [List.length_map]
    simpa using (List.length_filter_le (p := fun t => decide (t < ρ.symm i)) (List.finRange n))
  have bound (f : Fin n → Fin m → Fin n → Item) :
      (∑ i, (m+1 + 2*m + ∑ j, (n + (prefixOf ρ (f i j) i).length + 2))) ≤
      n*(m+1+2*m+m*(n+n+2)) := by
    have e (i) : (∑ j, (n + (prefixOf ρ (f i j) i).length + 2)) ≤ m*(n+n+2) := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j => fun _ =>
        show n + (prefixOf ρ (f i j) i).length + 2 ≤ n+n+2 by have := h (f i j) i; omega))
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ => add_le_add_right (e i) (m+1+2*m)))
  have pow : (n+m+1)^3 ≤ (n+m+1)^10 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [Cost.PolyBounded, alg3Cost, alg4, alg7, Prod.fst_add, Prod.snd_add,
    Prod.fst_sum, Prod.snd_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans (add_le_add_right (bound _) _)
    apply le_trans _ (Nat.mul_le_mul_left 10 pow)
    nlinarith [Nat.zero_le (n*m^2), Nat.zero_le (n^2*m), Nat.zero_le (m^3), Nat.zero_le (n^3)]
  · apply le_trans _ (Nat.mul_le_mul_left 10 pow)
    nlinarith [Nat.zero_le (n*m^2), Nat.zero_le (n^2*m), Nat.zero_le (m^3), Nat.zero_le (n^3)]
  · apply le_trans _ (Nat.mul_le_mul_left 10 pow)
    nlinarith [Nat.zero_le (n*m^2), Nat.zero_le (n^2*m), Nat.zero_le (m^3), Nat.zero_le (n^3)]

end Greedy

theorem solution :
    (∀ (n m : ℕ) (H : Fin n → Bool) (π : Equiv.Perm (Fin n)) (ωs : Fin m → Ranks n)
        (ρ : Equiv.Perm (Fin n)) (s' r' : Fin n → Buyer m),
        (∀ i, XOSBuyer (s' i)) → (∀ i, XOSBuyer (r' i)) →
        Feasible .indivisible (witnessOut n m H π ωs ρ s' r')) ∧
    (∀ (n m : ℕ) (ρ : Equiv.Perm (Fin n)) (V : Fin n → Fin 2 → Buyer m),
        (∀ i t, XOSBuyer (V i t)) →
        ENNReal.ofReal (1 / (6 * Real.sqrt 3)) * optExp1 (A := .indivisible) V ≤
          alg3Exp (alg4 n m) (alg7 n) qStar ρ V) ∧
    ∃ K : ℕ, ∀ (n m : ℕ) (H : Fin n → Bool) (π : Equiv.Perm (Fin n)) (ωs : Fin m → Ranks n)
      (ρ : Equiv.Perm (Fin n)) (s' r' : Fin n → Buyer m),
      Cost.PolyBounded (alg3Cost (alg4 n m) (alg7 n) H π () ωs ρ s' r') K (n + m) := by
  have reduction (n m : ℕ) := fullReduction .indivisible XOSBuyer (fun b h => h.2.1) (alg4 n m) (alg7 n)
    _ (1/2) (Greedy.smooth n m) (valid7 n) qStar Greedy.star
  refine ⟨fun n m H π ωs ρ s r hs hr => (reduction n m).1 H π () ωs ρ s r hs hr, ?_,
    ⟨10, Greedy.efficiency⟩⟩
  intro n m ρ V hV
  rw [Greedy.starEq]
  exact (reduction n m).2 ρ (half7 n ρ) V hV
