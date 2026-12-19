-- Prove2me | solution 1 for SingleSampleCombPI.XOS.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:38.831697+00:00
-- url     : https://prove2.me/submissions/7d0d82e9-37cd-4a36-8958-76be51702ebc

import Mathlib
import Definitions.hex_59.hex_08.Def_SingleSampleCombPI_XOS_Online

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

private def liftOrder {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) : Equiv.Perm (Fin (k+2)) :=
  (finSuccEquiv (k+1)).trans (σ.optionCongr.trans (finSuccEquiv (k+1)).symm)

private lemma liftZero {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) : liftOrder σ 0 = 0 := by
  simp [liftOrder]

private lemma liftSucc {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) (i : Fin (k+1)) :
    liftOrder σ i.succ = (σ i).succ := by simp [liftOrder]

private def coordSwitch {n : ℕ} (k : ℕ) (c : Fin n → Bool) : PermArray n (k+2) :=
  fun i => if c i then Equiv.swap (slotC k) (slotR k) else 1

private noncomputable def coord {n m k : ℕ} (V : Fin n → Fin (k+2) → Buyer m)
    (σ : PermArray n (k+2)) := fun i => V i (σ i (slotC k))

private noncomputable def competition {n m k : ℕ} (V : Fin n → Fin (k+2) → Buyer m)
    (σ : PermArray n (k+2)) := fun t : Fin k => fun i => V i (σ i (slotS t))

private noncomputable def realType {n m k : ℕ} (V : Fin n → Fin (k+2) → Buyer m)
    (σ : PermArray n (k+2)) := fun i => V i (σ i (slotR k))

private noncomputable def provisional {A : Regime} {n m k : ℕ} (P : PAlloc A n m)
    (V : Fin n → Fin (k+2) → Buyer m) (ω : P.Ω) (σ : PermArray n (k+2)) : ℝ≥0∞ :=
  ENNReal.ofReal (FD A (realType V σ) (proposal P ω (coord V σ) (realType V σ)))

private lemma provisionalBound {A : Regime} {n m k : ℕ} (P : PAlloc A n m) {C : Buyer m → Prop}
    {α : ℝ} (hp : P.FDCompetitive C α) (V : Fin n → Fin (k+2) → Buyer m) (hV : ∀ i t, C (V i t)) :
    ENNReal.ofReal α * optExpK (A := A) V ≤ pexp P.seed (fun ω => avg (provisional P V ω)) := by
  let U := fun (σ : PermArray n (k+2)) i (j : Fin 2) =>
    V i (σ i (if j = 0 then slotC k else slotR k))
  let e := fun c => Equiv.mulRight (coordSwitch (n := n) k c)
  let opt := fun σ => ENNReal.ofReal (Opt A (realType V σ))
  have point (σ : PermArray n (k+2)) :
      ENNReal.ofReal α * avg (fun c => opt (e c σ)) ≤
        pexp P.seed (fun ω => avg (fun c => provisional P V ω (e c σ))) := by
    have sc (c : Fin n → Bool) : coord V (e c σ) = fun i => (gogPair (U σ i) (c i)).1 := by
      funext i
      change V i (σ i (coordSwitch k c i (slotC k))) = _
      cases hc : c i <;> simp [coordSwitch, gogPair, U, hc]
    have r (c : Fin n → Bool) : realType V (e c σ) = fun i => (gogPair (U σ i) (c i)).2 := by
      funext i
      change V i (σ i (coordSwitch k c i (slotR k))) = _
      cases hc : c i <;> simp [coordSwitch, gogPair, U, hc]
    unfold opt provisional
    simp_rw [sc, r]
    exact hp.2 (U σ) (fun i _ => hV i _)
  change ENNReal.ofReal α * avg opt ≤ _
  rw [avgInvar opt e, avgMul]
  refine (avgLe point).trans ?_
  refine (pushAvg P.seed (fun σ ω => avg (fun c => provisional P V ω (e c σ)))).trans ?_
  exact pushLe _ fun ω => (avgInvar (provisional P V ω) e).symm.le

private lemma composeBound {A : Regime} {n m k : ℕ} (P : PAlloc A n m) (S : KSPI A n k)
    (hv : S.Valid) (ω : P.Ω) (ρ : Equiv.Perm (Fin n)) {β : ℝ} (hc : S.Competitive β ρ)
    (V : Fin n → Fin (k+2) → Buyer m) (hV : ∀ i t, (V i t).Valid A) :
    ENNReal.ofReal β * avg (provisional P V ω) ≤ pexpPi S.seed (fun w : Fin m → S.Ω =>
      avg (fun σ => ENNReal.ofReal (∑ i, (realType V σ i).v
        (alg1 P S ω w ρ (coord V σ) (competition V σ) (realType V σ) i)))) := by
  let U := fun (σ : PermArray n (k+2)) i (j : Fin (k+1)) => V i (σ i j.succ)
  let e := fun τ : PermArray n (k+1) => Equiv.mulRight (fun i => liftOrder (τ i))
  let rew := fun (w : Fin m → S.Ω) σ => ENNReal.ofReal (∑ i, (realType V σ i).v
    (alg1 P S ω w ρ (coord V σ) (competition V σ) (realType V σ) i))
  have point (σ : PermArray n (k+2)) :
      ENNReal.ofReal β * avg (fun τ => provisional P V ω (e τ σ)) ≤
        pexpPi S.seed (m := m) (fun w => avg (fun τ => rew w (e τ σ))) := by
    have sc (τ) : coord V (e τ σ) = coord V σ := by
      funext i
      change V i (σ i (liftOrder (τ i) 0)) = _
      rw [liftZero]; rfl
    have r (τ) : realType V (e τ σ) = gogReal (U σ) τ := by
      funext i
      change V i (σ i (liftOrder (τ i) (Fin.last k).succ)) = _
      rw [liftSucc]; rfl
    have s (τ) : competition V (e τ σ) = gogSamples (U σ) τ := by
      funext t i
      change V i (σ i (liftOrder (τ i) (slotS t))) = _
      rw [slotS, ← Fin.succ_castSucc, liftSucc]; rfl
    unfold provisional rew
    simp_rw [sc, r, s]
    exact fixed P S hv ω ρ hc (coord V σ) (U σ) (fun i _ => hV i _)
  rw [avgInvar (provisional P V ω) e, avgMul]
  refine (avgLe point).trans ?_
  refine (piAvg S.seed (m := m) (fun σ w => avg (fun τ => rew w (e τ σ)))).trans ?_
  exact piLe _ fun w => (avgInvar (rew w) e).symm.le

theorem solution (A : Regime) {n m k : ℕ} (C : Buyer m → Prop) (hC : ∀ b, C b → b.Valid A)
    (P : PAlloc A n m) (S : KSPI A n k) (α β : ℝ)
    (hP : P.FDCompetitive C α) (hSv : S.Valid) :
    (∀ (ω : P.Ω) (ωs : Fin m → S.Ω) (ρ : Equiv.Perm (Fin n)) (sc : Fin n → Buyer m)
        (s : Fin k → Fin n → Buyer m) (r : Fin n → Buyer m),
        (∀ t i, C (s t i)) → (∀ i, C (r i)) → Feasible A (alg1 P S ω ωs ρ sc s r)) ∧
    ∀ ρ : Equiv.Perm (Fin n), S.Competitive β ρ →
      ∀ V : Fin n → Fin (k + 2) → Buyer m, (∀ i t, C (V i t)) →
      ENNReal.ofReal (α * β) * optExpK (A := A) V ≤ alg1Exp P S ρ V := by
  constructor
  · intro ω w ρ sc s r hs hr
    exact (feasibleOne P S hSv ω w ρ sc s r (fun t i => hC _ (hs t i)) (fun i => hC _ (hr i))).1
  intro ρ hc V hV
  rw [mul_comm α β, ENNReal.ofReal_mul hc.1.1, mul_assoc]
  refine (mul_le_mul_right (provisionalBound P hP V hV) _).trans ?_
  refine (pushMul _ _ _).trans ?_
  exact pushLe _ fun ω => composeBound P S hSv ω ρ hc V fun i t => hC _ (hV i t)
