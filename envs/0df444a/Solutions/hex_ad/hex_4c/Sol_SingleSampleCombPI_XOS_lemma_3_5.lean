-- Prove2me | solution 1 for SingleSampleCombPI.XOS.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:37.507975+00:00
-- url     : https://prove2.me/submissions/689140d0-46bf-4592-b06c-db85d1a67581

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

theorem solution (A : Regime) {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (hV : ∀ i t, (V i t).Valid A) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - q) *
        pexp F.seed (fun ω => avg (fun c : Fin n → Bool => bernExp q (fun H =>
          avg (fun π : Equiv.Perm (Fin n) =>
            ENNReal.ofReal (FD A (roleSc H (fun i => (gogPair (V i) (c i)).1))
              (replayZ F H π ω (fun i => (gogPair (V i) (c i)).1))))))) ≤
      pexp F.seed (fun ω => avg (fun c : Fin n → Bool => bernExp q (fun H =>
        avg (fun π : Equiv.Perm (Fin n) =>
          ENNReal.ofReal (FD A (roleR H (fun i => (gogPair (V i) (c i)).2))
            (replayX F H π ω (fun i => (gogPair (V i) (c i)).1)
              (fun i => (gogPair (V i) (c i)).2))))))) := by
  unfold pexp
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono ?_)
  intro ω
  dsimp only
  rw [reorder, reorder, mul_left_comm]
  apply mul_le_mul_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun π _ => oneOrder F V hV hq ω π
