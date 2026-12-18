-- Prove2me | solution 2 for AutobidShopping.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:44:43.0425+00:00
-- url     : https://prove2.me/submissions/2c525528-0c7a-4d21-a1b9-4015901df5c1

import Theorems.hex_52.hex_ab.Thm_Plasticity_Ext_Brouwer
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets
open AutobidShopping
private theorem decreasing {K : ℕ} {c : Fin K → ℝ} (hc : Antitone c) (hn : ∀ i, 0 ≤ c i) :
    Antitone (ctr c) := by
  intro s t h
  unfold ctr
  split <;> split
  · exact hc h
  · omega
  · apply hn
  · rfl

private theorem individual {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (M : Mechanism) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) (i : Fin n) (hi : α i = 1) :
    payment M c (uniformBids α v) a i ≤ bidderValue v c a i := by
  classical
  let b := uniformBids α v
  have hn (x) : 0 ≤ b x := mul_nonneg (zero_le_one.trans (hα _)) (hI.1 _)
  have hc (t) : 0 ≤ ctr c t := by unfold ctr; split; exact (hI.2.2.2 _).1; rfl
  have hv (t : Fin (n*m)) (h : (a t).1=i) : b (a t) = v (a t) := by simp [b,uniformBids,h,hi]
  cases M
  · unfold payment gspPayment bidderValue
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : (a t).1=i
    · simp only [if_pos ht]
      apply mul_le_mul_of_nonneg_left _ (hc _)
      rw [← hv t ht,gspPrice]
      split
      · apply Finset.sup'_le; intro s hs
        exact ha _ _ (Finset.mem_filter.mp hs).2.1.le
      · exact hn _
    · simp [ht]
  · change optBidWelfareWithout c b i - othersBidWelfare c b a i ≤ _
    have sorted : ∀ q : Alloc n m, bidWelfare c b q ≤ bidWelfare c b a := by
      intro q
      have hc' : Antitone (fun t : Fin (n*m) => ctr c t) :=
        fun _ _ h => decreasing hI.2.2.1 (fun j => (hI.2.2.2 j).1) h
      have hb : Antitone (fun t => b (a t)) := fun _ _ h => ha _ _ h
      simpa [bidWelfare] using (hc'.monovary hb).sum_mul_comp_perm_le_sum_mul (σ := q.trans a.symm)
    have ub : optBidWelfareWithout c b i ≤ bidWelfare c b a := by
      apply Finset.sup'_le; intro q _
      apply le_trans _ (sorted q)
      apply Finset.sum_le_sum; intro t _
      apply mul_le_mul_of_nonneg_left _ (hc _)
      dsimp [removeBidder]; split; apply hn; rfl
    have total : bidWelfare c b a = othersBidWelfare c b a i + bidderValue v c a i := by
      unfold bidWelfare othersBidWelfare bidderValue
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t _
      by_cases h : (a t).1=i <;> simp [h,hv]
    linarith

private theorem payCont {n m K : ℕ} (M : Mechanism) (c : Fin K → ℝ) (a : Alloc n m) (i : Fin n) :
    Continuous (fun b : Item n m → ℝ => payment M c b a i) := by
  cases M
  · unfold payment gspPayment
    apply continuous_finset_sum; intro t _
    by_cases h : (a t).1=i
    · simp only [if_pos h]; apply Continuous.mul continuous_const
      unfold gspPrice
      split
      · apply Continuous.finset_sup'_apply; intro j _; exact continuous_apply _
      · exact continuous_const
    · simp only [if_neg h]; exact continuous_const
  · unfold payment vcgPayment optBidWelfareWithout othersBidWelfare
    apply Continuous.sub
    · apply Continuous.finset_sup'_apply; intro q _
      unfold bidWelfare
      apply continuous_finset_sum; intro t _
      unfold removeBidder
      split <;> fun_prop
    · apply continuous_finset_sum; intro t _
      split <;> fun_prop

private def loss {n m : ℕ} (a : Alloc n m) (b : Item n m → ℝ) :=
  ∑ s : Fin (n*m), ∑ t : Fin (n*m), if s ≤ t then max 0 (b (a t)-b (a s)) else 0

private theorem lossnn {n m} (a : Alloc n m) (b : Item n m → ℝ) : 0 ≤ loss a b := by
  apply Finset.sum_nonneg; intro s _
  apply Finset.sum_nonneg; intro t _
  split; apply le_max_left; rfl

private theorem loss_zero {n m} (a : Alloc n m) (b : Item n m → ℝ) : loss a b = 0 ↔ IsValid b a := by
  constructor
  · intro h s t hst
    have hn (s t : Fin (n*m)) : 0 ≤ (if s ≤ t then max 0 (b (a t)-b (a s)) else 0) := by
      split; apply le_max_left; rfl
    have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => hn j l))).mp h s (Finset.mem_univ _)
    have h'' := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hn s l)).mp h' t (Finset.mem_univ _)
    simpa [hst,max_eq_left_iff] using h''
  · intro h
    apply Finset.sum_eq_zero; intro s _
    apply Finset.sum_eq_zero; intro t _
    split
    next ht => exact max_eq_left (sub_nonpos.mpr (h _ _ ht))
    · rfl

private theorem lossCont {n m} (a : Alloc n m) : Continuous (loss a) := by
  unfold loss
  apply continuous_finset_sum; intro s _
  apply continuous_finset_sum; intro t _
  split <;> fun_prop

private noncomputable def massUpdate {ι : Type*} [Fintype ι] (w l : ι → ℝ) : ι → ℝ :=
  let d := max 1 (∑ i, w i)
  let s := fun i => w i / d / (1 + l i)
  fun i => s i + (1 - ∑ j, s j) / Fintype.card ι

private theorem update_dist {ι : Type*} [Fintype ι] [Nonempty ι] (w l : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 ≤ l i) :
    (∀ i, 0 ≤ massUpdate w l i) ∧ ∑ i, massUpdate w l i = 1 := by
  classical
  let d := max 1 (∑ i, w i)
  let s := fun i => w i / d / (1+l i)
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left ..)
  have hs (i) : 0 ≤ s i := by dsimp [s]; exact div_nonneg (div_nonneg (hw i) hd.le) (by linarith [hl i])
  have total : ∑ i, s i ≤ 1 := by
    calc
      _ ≤ ∑ i, w i / d := Finset.sum_le_sum fun i _ =>
        div_le_self (div_nonneg (hw i) hd.le) (by linarith [hl i])
      _ ≤ 1 := by rw [← Finset.sum_div]; exact (div_le_one hd).mpr (le_max_right ..)
  have card : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro i; exact add_nonneg (hs i) (div_nonneg (sub_nonneg.mpr total) (Nat.cast_nonneg _))
  · change (∑ i, (s i + (1-∑ j,s j)/(Fintype.card ι))) = 1
    rw [Finset.sum_add_distrib]; simp [nsmul_eq_mul]; field_simp; ring

private theorem update_support {ι : Type*} [Fintype ι] [Nonempty ι] (w l : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 ≤ l i) (hzero : ∃ i, l i = 0)
    (hfix : ∀ i, massUpdate w l i = w i) : ∀ i, w i ≠ 0 → l i = 0 := by
  have total := (update_dist w l hw hl).2
  simp only [hfix] at total
  obtain ⟨z,hz⟩ := hzero
  have h := hfix z
  simp only [massUpdate,total,max_self,div_one,hz,add_zero] at h
  have rem : (1 - ∑ j, w j / (1+l j)) / (Fintype.card ι) = 0 := by linarith
  intro i hi
  have he := hfix i
  simp only [massUpdate,total,max_self,div_one,rem,add_zero] at he
  have h' := (div_eq_iff (by linarith [hl i] : 1+l i ≠ 0)).mp he
  rcases mul_eq_zero.mp (show w i * l i = 0 by linarith only [h']) with h | h
  · contradiction
  · exact h

private theorem cont_update {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (w l : X → ι → ℝ) (hw : ∀ i, Continuous fun x => w x i)
    (hl : ∀ i, Continuous fun x => l x i) (hn : ∀ x i, 0 ≤ l x i) (i : ι) :
    Continuous fun x => massUpdate (w x) (l x) i := by
  unfold massUpdate
  have hd (x : X) : max 1 (∑ j,w x j) ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left ..))
  have he (x : X) (j : ι) : 1+l x j ≠ 0 := by linarith [hn x j]
  have hs (j) : Continuous fun x => w x j / max 1 (∑ k,w x k) / (1+l x j) :=
    ((hw j).div (continuous_const.max (continuous_finset_sum _ fun k _ => hw k)) hd).div
      (continuous_const.add (hl j)) (fun x => he x j)
  exact (hs i).add ((continuous_const.sub (continuous_finset_sum _ fun j _ => hs j)).div_const _)

theorem solution {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (A : ℝ) (hA : 1 ≤ A) (M : Mechanism) :
    ∃ (α : Fin n → ℝ) (π : Alloc n m → ℝ), IsAutobidEq v c A M α π := by
  classical
  let J := Fin n ⊕ Alloc n m
  let clip := fun t : ℝ => max 1 (min A t)
  have clipmem (t) : clip t ∈ Set.Icc 1 A := ⟨le_max_left ..,max_le hA (min_le_left ..)⟩
  have idclip {t} (ht : t ∈ Set.Icc 1 A) : clip t = t := by simp [clip,min_eq_right ht.2,max_eq_right ht.1]
  let al := fun (x : J → ℝ) (i : Fin n) => clip (A*x (.inl i))
  let w := fun (x : J → ℝ) (a : Alloc n m) => max 0 (x (.inr a))
  let b := fun x => uniformBids (al x) v
  let l := fun x a => loss a (b x)
  let P := fun x => massUpdate (w x) (l x)
  have wd (x a) : 0 ≤ w x a := le_max_left .. 
  have ln (x a) : 0 ≤ l x a := lossnn ..
  have pd (x) : IsDistribution (P x) := update_dist _ _ (wd x) (ln x)
  have bc : Continuous b := by apply continuous_pi; intro y; change Continuous (fun x : J → ℝ => max 1 (min A (A*x (.inl y.1))) * v y); fun_prop
  have pc (a) : Continuous (fun x => P x a) :=
    cont_update _ _ (fun i => continuous_const.max (continuous_apply _))
      (fun i => (lossCont i).comp bc) ln a
  let surplus := fun x i => expValue v c (P x) i - expPayment M c (b x) (P x) i
  have sc (i) : Continuous (fun x => surplus x i) := by
    unfold surplus expValue expPayment expect
    apply Continuous.sub <;> apply continuous_finset_sum <;> intro a _ <;> apply (pc a).mul
    · exact continuous_const
    · exact (payCont M c a i).comp bc
  let F := fun (x : J → ℝ) (j : J) => Sum.elim
    (fun i => clip (al x i + surplus x i) / A) (P x) j
  have fc : Continuous F := by
    apply continuous_pi; intro j
    cases j with
    | inl i =>
      change Continuous (fun x => clip (al x i + surplus x i) / A)
      dsimp only [clip,al]
      fun_prop
    | inr a => exact pc a
  have apos := zero_lt_one.trans_le hA
  have maps : Set.MapsTo F (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
    intro x _
    have hh (j) : F x j ∈ Set.Icc (0:ℝ) 1 := by
      cases j with
      | inl i =>
        exact ⟨div_nonneg (zero_le_one.trans (clipmem _).1) apos.le,
          (div_le_one apos).mpr (clipmem _).2⟩
      | inr a =>
        refine ⟨(pd x).1 _,?_⟩
        exact (Finset.single_le_sum (fun j _ => (pd x).1 j) (Finset.mem_univ a)).trans (pd x).2.le
    exact ⟨fun j => (by linarith [(hh j).1] : (-1:ℝ) ≤ F x j),fun j => (hh j).2⟩
  obtain ⟨x,_,hfix⟩ := Plasticity.Ext.Brouwer F fc.continuousOn maps
  have eqw (a) : P x a = w x a := by
    have he : P x a = x (.inr a) := congrFun hfix (.inr a)
    unfold w
    rw [← he, max_eq_right ((pd x).1 a)]
  have zero : ∃ a, l x a = 0 := by
    refine ⟨optAlloc (b x) (canonAlloc n m), (loss_zero ..).2 ?_⟩
    exact fun _ _ h => Tuple.monotone_sort (fun t => OrderDual.toDual (b x (canonAlloc n m t))) h
  have supp : IsValidDist (b x) (P x) := by
    intro a ha
    exact (loss_zero ..).1 (update_support _ _ (wd x) (ln x) zero eqw a (eqw a ▸ ha))
  have eqa (i) : clip (al x i + surplus x i) = al x i := by
    have he : clip (al x i + surplus x i) / A = x (.inl i) := congrFun hfix (.inl i)
    let z := clip (al x i + surplus x i)
    have hz : A*x (.inl i) = z := by
      calc
        _ = A*(z/A) := congrArg (A*·) he.symm
        _ = z := mul_div_cancel₀ _ apos.ne'
    change z = clip (A*x (.inl i))
    rw [hz, idclip (clipmem _)]
  have roi (i) : 0 ≤ surplus x i := by
    by_contra! hn
    have bound := (clipmem (A*x (.inl i))).1
    change 1 ≤ al x i at bound
    have one : al x i = 1 := by
      have h := eqa i
      dsimp only [clip] at h
      rcases max_choice 1 (min A (al x i + surplus x i)) with h' | h' <;> rw [h'] at h
      · exact h.symm
      · linarith [min_le_right A (al x i + surplus x i)]
    apply hn.not_ge
    apply sub_nonneg.mpr
    apply Finset.sum_le_sum; intro a _
    by_cases hz : P x a = 0
    · simp [hz]
    · apply mul_le_mul_of_nonneg_left _ ((pd x).1 a)
      exact individual v c hI (al x) (fun j => (clipmem _).1) M a (supp a hz) i one
  refine ⟨al x,P x,fun i => clipmem _,pd x,supp,fun i => sub_nonneg.mp (roi i),?_⟩
  intro i h
  have pos : 0 < surplus x i := sub_pos.mpr h
  have he := eqa i
  have hb : al x i ∈ Set.Icc 1 A := clipmem _
  have ht : 1 ≤ min A (al x i + surplus x i) := le_min hA (by linarith [hb.1])
  rw [show clip (al x i + surplus x i) = min A (al x i + surplus x i) from max_eq_right ht] at he
  rcases min_choice A (al x i + surplus x i) with hh | hh <;> rw [hh] at he <;> linarith
