-- Prove2me | solution 2 for AutobidShopping.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:45:17.189326+00:00
-- url     : https://prove2.me/submissions/c0bcbaa3-9eb5-4fe1-9e65-07507e618340

import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets
open AutobidShopping Filter Topology

private theorem claim_2 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (A : ℝ) (M : Mechanism) (α : Fin n → ℝ) (π : Alloc n m → ℝ)
    (hEq : IsAutobidEq v c A M α π) :
    ∑ i : Fin n, expPayment M c (uniformBids α v) π i ≤ expect π (welfare v c) := by
  classical
  calc
    _ ≤ ∑ i, expValue v c π i := Finset.sum_le_sum fun i _ => hEq.2.2.2.1 i
    _ = _ := by
      simp only [expValue, expect, welfare, Finset.mul_sum]
      exact Finset.sum_comm

private theorem claim_4 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) (k : ℕ) :
    ∀ x ∈ topSet a k \ topSet (optAlloc v a) k,
      ∀ y ∈ topSet (optAlloc v a) k \ topSet a k, x.1 ≠ y.1 := by
  classical
  intro x hx y hy howner
  let f := fun t => OrderDual.toDual (v (a t))
  let σ := Tuple.sort f
  have sx := Finset.mem_sdiff.mp hx
  have sy := Finset.mem_sdiff.mp hy
  simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at sx sy
  have hxy : a.symm x < a.symm y := Fin.mk_lt_mk.mpr (lt_of_lt_of_le sx.1 sy.2)
  have hyx : (optAlloc v a).symm y < (optAlloc v a).symm x := Fin.mk_lt_mk.mpr (lt_of_lt_of_le sy.1 sx.2)
  let u := (optAlloc v a).symm y
  let w := (optAlloc v a).symm x
  have hu : σ u = a.symm y := σ.apply_symm_apply _
  have hw : σ w = a.symm x := σ.apply_symm_apply _
  have hbid := ha _ _ hxy.le
  simp only [Equiv.apply_symm_apply, uniformBids, howner] at hbid
  have hval := (mul_le_mul_iff_right₀ (hα y.1)).mp hbid
  have hs := Tuple.eq_sort_iff.mp (rfl : σ = Tuple.sort f)
  have hv := hs.1 (show u ≤ w from hyx.le)
  change v (a (σ w)) ≤ v (a (σ u)) at hv
  simp only [hu, hw, Equiv.apply_symm_apply] at hv
  have tie : f (σ u) = f (σ w) := by simp [f,hu,hw,hval.antisymm hv]
  have bad := hs.2 u w hyx tie
  rw [hu,hw] at bad
  exact hxy.not_gt bad

private theorem layer {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) :
    welfare v c a = ∑ k : Fin K, (c k - ctr c (k+1)) *
      ∑ x ∈ topSet a (k+1), v x := by
  classical
  have coeff (t : ℕ) : (∑ k : Fin K, if t ≤ k.val then c k - ctr c (k+1) else 0) = ctr c t := by
    let f := fun j => ctr c (max t j)
    have step (k : Fin K) : (if t ≤ k.val then c k - ctr c (k+1) else 0) =
        f k - f (k+1) := by
      by_cases h : t ≤ k.val
      · simp only [if_pos h, f, max_eq_right h, max_eq_right (by omega : t ≤ k.val+1)]
        simp [ctr]
      · simp [f, h, max_eq_left (by omega : k.val ≤ t), max_eq_left (by omega : k.val+1 ≤ t)]
    simp_rw [step]
    rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
    simp only [f, max_eq_left (Nat.zero_le t)]
    rw [show ctr c (max t K) = 0 by simp [ctr]]
    simp
  unfold welfare bidderValue
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [topSet, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp a]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Equiv.symm_apply_apply, Nat.lt_succ_iff]
  rw [← coeff t]
  simp only [Finset.sum_mul, ite_mul, zero_mul]


private theorem flat {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) :
    welfare v c a = ∑ t : Fin (n*m), ctr c t * v (a t) := by
  unfold welfare bidderValue
  rw [Finset.sum_comm]
  simp


private theorem decreasing {K : ℕ} {c : Fin K → ℝ} (hc : Antitone c) (hn : ∀ i, 0 ≤ c i) :
    Antitone (ctr c) := by
  intro s t h
  unfold ctr
  split <;> split
  · exact hc h
  · omega
  · apply hn
  · rfl


private theorem optimal {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ)
    (hI : IsInstance v c) (o : Alloc n m) (ho : IsValid v o) : welfare v c o = optWelfare v c := by
  apply le_antisymm (Finset.le_sup' _ (Finset.mem_univ o))
  apply Finset.sup'_le
  intro a _
  have hc : Antitone (fun t : Fin (n*m) => ctr c t) :=
    fun _ _ h => decreasing hI.2.2.1 (fun i => (hI.2.2.2 i).1) h
  have hv : Antitone (fun t => v (o t)) := fun _ _ h => ho _ _ h
  simpa [flat] using (hc.monovary hv).sum_mul_comp_perm_le_sum_mul (σ := a.trans o.symm)


private theorem lemma_3 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    ∃ aopt : Alloc n m, welfare v c aopt = optWelfare v c ∧
      ∑ k : Fin K, (c k - ctr c ((k : ℕ) + 1)) *
          ∑ x ∈ topSet aopt ((k : ℕ) + 1) \ topSet a ((k : ℕ) + 1), v x ≤
        revenue Mechanism.GSP c (uniformBids α v) a := by
  classical
  let o := optAlloc v a
  have ho : IsValid v o := fun _ _ h => Tuple.monotone_sort (fun t => OrderDual.toDual (v (a t))) h
  refine ⟨o,optimal v c hI o ho,?_⟩
  let b := uniformBids α v
  let p := fun x => gspPrice b a (a.symm x)
  have hp (x) : 0 ≤ p x := by
    dsimp [p,gspPrice]
    split
    next h =>
      obtain ⟨s,hs⟩ := h
      exact (mul_nonneg ((zero_le_one.trans (hα _))) (hI.1 _)).trans (Finset.le_sup' (fun t => b (a t)) hs)
    · rfl
  have heq : revenue Mechanism.GSP c b a = welfare p c a := by
    simp [revenue, payment,gspPayment,welfare,bidderValue,p]
  change _ ≤ revenue Mechanism.GSP c b a
  rw [heq,layer]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by
    have h := decreasing hI.2.2.1 (fun i => (hI.2.2.2 i).1) (Nat.le_succ k.val)
    simpa [ctr] using h))
  let S := topSet a (k+1)
  let T := topSet o (k+1)
  have card (d : Alloc n m) : (topSet d (k+1)).card =
      (Finset.univ.filter fun t : Fin (n*m) => t.val < k.val+1).card := by
    apply Finset.card_bij' (fun x _ => d.symm x) (fun t _ => d t)
    all_goals simp [topSet]
  have hcard : (T \ S).card = (S \ T).card := by
    have h := Finset.card_sdiff_add_card_inter T S
    have h' := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at h'
    have hst : S.card = T.card := (card a).trans (card o).symm
    omega
  let e : ↥(T \ S) ≃ ↥(S \ T) := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard)
  calc
    ∑ y ∈ T \ S, v y = ∑ y : ↥(T \ S), v y := (Finset.sum_coe_sort ..).symm
    _ ≤ ∑ y : ↥(T \ S), p (e y) := by
      apply Finset.sum_le_sum
      intro y _
      let x := e y
      have hne := claim_4 v c hI α (fun i => lt_of_lt_of_le zero_lt_one (hα i))
        a ha (k+1) x x.property y y.property
      have hx := (Finset.mem_sdiff.mp x.property).1
      have hy := (Finset.mem_sdiff.mp y.property).2
      change x.val ∈ topSet a _ at hx
      change y.val ∉ topSet a _ at hy
      simp only [topSet,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hx hy
      have hr : a.symm x.val < a.symm y.val := Fin.mk_lt_mk.mpr (lt_of_lt_of_le hx hy)
      have hm : a.symm y.val ∈ Finset.univ.filter (fun s => a.symm x.val < s ∧
          (a s).1 ≠ (a (a.symm x.val)).1) := by simp [hr,Ne.symm hne]
      change v y.val ≤ gspPrice b a (a.symm x.val)
      rw [gspPrice,dif_pos ⟨_,hm⟩]
      apply le_trans _ (Finset.le_sup' _ hm)
      simp only [Equiv.apply_symm_apply]
      exact le_mul_of_one_le_left (hI.1 _) (hα _)
    _ = ∑ x ∈ S \ T, p x := (e.sum_comp (fun x => p x.val)).trans (Finset.sum_coe_sort ..)
    _ ≤ ∑ x ∈ S, p x := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hp x)

private theorem card_prefix {n m : ℕ} (d : Alloc n m) (k : ℕ) :
    (topSet d k).card = (Finset.univ.filter fun t : Fin (n*m) => t.val < k).card := by
  apply Finset.card_bij' (fun x _ => d.symm x) (fun t _ => d t)
  all_goals simp [topSet]


private theorem match_diff {ι : Type*} [DecidableEq ι] (S T : Finset ι) (h : S.card = T.card) :
    Nonempty (↥(S \ T) ≃ ↥(T \ S)) := by
  apply Fintype.card_eq.mp
  simp only [Fintype.card_coe]
  have h₁ := Finset.card_sdiff_add_card_inter S T
  have h₂ := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at h₂
  omega


private theorem prefix_best {n m : ℕ} (b : Item n m → ℝ) (d : Alloc n m) (hd : IsValid b d)
    (k : ℕ) (S : Finset (Item n m)) (hc : S.card = (topSet d k).card) :
    ∑ x ∈ S, b x ≤ ∑ x ∈ topSet d k, b x := by
  classical
  let T := topSet d k
  obtain ⟨e⟩ := match_diff S T hc
  have h : ∑ x ∈ S \ T, b x ≤ ∑ y ∈ T \ S, b y := by
    rw [← Finset.sum_coe_sort (S \ T) b, ← Finset.sum_coe_sort (T \ S) b, ← e.sum_comp (fun y => b y.val)]
    apply Finset.sum_le_sum
    intro x _
    have hx := (Finset.mem_sdiff.mp x.property).2
    have hy := (Finset.mem_sdiff.mp (e x).property).1
    simp only [T,topSet,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hx hy
    simpa using hd (d.symm (e x).val) (d.symm x.val) (Fin.le_def.mpr (hy.le.trans hx))
  change _ ≤ ∑ y ∈ T, b y
  rw [← S.sum_inter_add_sum_sdiff T, ← T.sum_inter_add_sum_sdiff S, Finset.inter_comm T S]
  linarith


private theorem vcg_prefix {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m) (ha : IsValid (uniformBids α v) a)
    (k : ℕ) :
    ∑ y ∈ topSet (optAlloc v a) k \ topSet a k, v y ≤
      ∑ i : Fin n, ((∑ y ∈ topSet (optAlloc (removeBidder (uniformBids α v) i) a) k,
        removeBidder (uniformBids α v) i y) - ∑ y ∈ topSet a k, removeBidder (uniformBids α v) i y) := by
  classical
  let b := uniformBids α v
  let S := topSet a k
  let T := topSet (optAlloc v a) k
  obtain ⟨e⟩ := match_diff T S ((card_prefix _ _).trans (card_prefix _ _).symm)
  let owner := fun y : ↥(T \ S) => (e y).val.1
  have each (i : Fin n) :
      ∑ y : ↥(T \ S), (if owner y = i then v y.val else 0) ≤
      (∑ y ∈ topSet (optAlloc (removeBidder b i) a) k, removeBidder b i y) -
        ∑ y ∈ S, removeBidder b i y := by
    let U := Finset.univ.filter (fun y : ↥(T \ S) => owner y = i)
    let Y := U.image (fun y => y.val)
    let X := U.image (fun y => (e y).val)
    have inj : Function.Injective (fun y => (e y).val) := Subtype.val_injective.comp e.injective
    have hXS : X ⊆ S := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_sdiff.mp (e y).property).1
    have hd : Disjoint (S \ X) Y := by
      apply Finset.disjoint_left.mpr
      intro y hy h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_sdiff.mp z.property).2 (Finset.mem_sdiff.mp hy).1
    let d := optAlloc (removeBidder b i) a
    have valid : IsValid (removeBidder b i) d := fun _ _ h =>
      Tuple.monotone_sort (fun t => OrderDual.toDual (removeBidder b i (a t))) h
    have hc : ((S \ X) ∪ Y).card = (topSet d k).card := by
      rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset hXS]
      have h1 : X.card = U.card := Finset.card_image_of_injective _ inj
      have h2 : Y.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
      have h3 := Finset.card_le_card hXS
      have h4 : S.card = (topSet d k).card := (card_prefix _ _).trans (card_prefix _ _).symm
      omega
    have best := prefix_best _ d valid k _ hc
    rw [Finset.sum_union hd] at best
    have xzero : ∑ x ∈ X, removeBidder b i x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact if_pos (Finset.mem_filter.mp hy).2
    have orig := Finset.sum_sdiff hXS (f := removeBidder b i)
    have ys : ∑ y ∈ U, v y.val ≤ ∑ x ∈ Y, removeBidder b i x := by
      rw [Finset.sum_image Subtype.val_injective.injOn]
      apply Finset.sum_le_sum
      intro y hy
      have ne := claim_4 v c hI α (fun j => zero_lt_one.trans_le (hα j)) a ha k
        (e y) (e y).property y y.property
      have hi := (Finset.mem_filter.mp hy).2
      change (e y).val.1 = i at hi
      change (e y).val.1 ≠ y.val.1 at ne
      rw [hi] at ne
      rw [removeBidder, if_neg ne.symm]
      exact le_mul_of_one_le_left (hI.1 _) (hα _)
    change (∑ y : ↥(T \ S), if owner y = i then v y.val else 0) ≤ _ - _
    rw [← Finset.sum_filter]
    linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
  rw [Finset.sum_comm] at hs
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_coe_sort] using hs


private theorem lemma_4 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    ∃ aopt : Alloc n m, welfare v c aopt = optWelfare v c ∧
      ∑ k : Fin K, (c k - ctr c ((k : ℕ) + 1)) *
          ∑ x ∈ topSet aopt ((k : ℕ) + 1) \ topSet a ((k : ℕ) + 1), v x ≤
        revenue Mechanism.VCG c (uniformBids α v) a := by
  classical
  let b := uniformBids α v
  let o := optAlloc v a
  have ho : IsValid v o := fun _ _ h => Tuple.monotone_sort (fun t => OrderDual.toDual (v (a t))) h
  refine ⟨o,optimal v c hI o ho,?_⟩
  have each (i : Fin n) : vcgPayment c b a i =
      ∑ k : Fin K, (c k - ctr c (k+1)) * (
      (∑ x ∈ topSet (optAlloc (removeBidder b i) a) (k+1), removeBidder b i x) -
      ∑ x ∈ topSet a (k+1), removeBidder b i x) := by
    let r := removeBidder b i
    let d := optAlloc r a
    have hdr : IsValid r d := fun _ _ h => Tuple.monotone_sort (fun t => OrderDual.toDual (r (a t))) h
    have hbest : optBidWelfareWithout c b i = welfare r c d := by
      rw [← show optWelfare r c = optBidWelfareWithout c b i by simp [optWelfare,optBidWelfareWithout,bidWelfare,flat,r]]
      symm
      apply le_antisymm (Finset.le_sup' _ (Finset.mem_univ d))
      apply Finset.sup'_le
      intro q _
      have hc : Antitone (fun t : Fin (n*m) => ctr c t) :=
        fun _ _ h => decreasing hI.2.2.1 (fun j => (hI.2.2.2 j).1) h
      have hv : Antitone (fun t => r (d t)) := fun _ _ h => hdr _ _ h
      simpa [flat] using (hc.monovary hv).sum_mul_comp_perm_le_sum_mul (σ := q.trans d.symm)
    have hother : othersBidWelfare c b a i = welfare r c a := by
      simp only [othersBidWelfare, flat,r,removeBidder,mul_ite,mul_zero,ite_not]
    rw [vcgPayment,hbest,hother,layer,layer,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (mul_sub ..).symm
  change _ ≤ ∑ i, vcgPayment c b a i
  simp_rw [each]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left (vcg_prefix v c hI α hα a ha _)
  exact sub_nonneg.mpr (by
    have h := decreasing hI.2.2.1 (fun i => (hI.2.2.2 i).1) (Nat.le_succ k.val)
    simpa [ctr] using h)

private theorem lemma_2 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (M : Mechanism) (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    ∃ aopt : Alloc n m, welfare v c aopt = optWelfare v c ∧
      ∑ k : Fin K, (c k - ctr c ((k : ℕ) + 1)) *
          ∑ x ∈ topSet aopt ((k : ℕ) + 1) \ topSet a ((k : ℕ) + 1), v x ≤
        revenue M c (uniformBids α v) a := by
  cases M with
  | GSP => exact lemma_3 v c hI α hα a ha
  | VCG => exact lemma_4 v c hI α hα a ha

private theorem claim_3 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (M : Mechanism) (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    optWelfare v c ≤ welfare v c a + revenue M c (uniformBids α v) a := by
  classical
  obtain ⟨o,ho,hr⟩ := lemma_2 v c hI M α hα a ha
  rw [← ho, layer v c o, layer v c a]
  apply le_trans _ (add_le_add_right hr _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left
  · let S := topSet a (k+1)
    let T := topSet o (k+1)
    change ∑ x ∈ T, v x ≤ ∑ x ∈ S, v x + ∑ x ∈ T \ S, v x
    rw [← Finset.sum_union (show Disjoint S (T \ S) by exact Finset.disjoint_left.mpr fun _ h hm => (Finset.mem_sdiff.mp hm).2 h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      by_cases h : x ∈ S <;> simp [h,hx]
    · exact fun x _ _ => hI.1 x
  · unfold ctr
    split
    · exact sub_nonneg.mpr (hI.2.2.1 (by exact Nat.le_succ _))
    · simpa using (hI.2.2.2 k).1

private theorem example_2 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let v : Item 2 K → ℝ := fun x => if x.1 = 0 then (if (x.2 : ℕ) = 0 then (K : ℝ) else ε) else 1
    let c : Fin K → ℝ := fun _ => 1
    let α : Fin 2 → ℝ := ![1 / ε, 1]
    let π : Alloc 2 K → ℝ := pointMass (canonAlloc 2 K)
    IsInstance v c ∧
    (∀ j : Fin K, uniformBids α v (0, j) = (if (j : ℕ) = 0 then (K : ℝ) / ε else 1) ∧
      uniformBids α v (1, j) = 1) ∧
    (∀ t : Fin (2 * K), (t : ℕ) < K → (canonAlloc 2 K t).1 = 0) ∧
    expValue v c π 0 = K + ((K : ℝ) - 1) * ε ∧ expValue v c π 1 = 0 ∧
    (∀ M : Mechanism, IsAutobidEq v c (1 / ε) M α π ∧
      expPayment M c (uniformBids α v) π 0 = K ∧ expPayment M c (uniformBids α v) π 1 = 0) ∧
    expect π (welfare v c) = K + ((K : ℝ) - 1) * ε ∧
    optWelfare v c = 2 * (K : ℝ) - 1 ∧
    optWelfare v c / expect π (welfare v c) = (2 * (K : ℝ) - 1) / (K + ((K : ℝ) - 1) * ε) ∧
    (∀ K' : ℕ, 1 ≤ K' →
      Filter.Tendsto (fun e : ℝ => (2 * (K' : ℝ) - 1) / (K' + ((K' : ℝ) - 1) * e))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * (K' : ℝ) - 1) / K'))) ∧
    Filter.Tendsto (fun K' : ℕ => (2 * (K' : ℝ) - 1) / K') Filter.atTop (nhds 2) := by
  classical
  letI : NeZero K := ⟨by omega⟩
  let v : Item 2 K → ℝ := fun x => if x.1 = 0 then (if x.2.val = 0 then K else ε) else 1
  let c : Fin K → ℝ := fun _ => 1
  let α : Fin 2 → ℝ := ![1/ε,1]
  let a := canonAlloc 2 K
  let π := pointMass a
  let b := uniformBids α v
  let H : ℝ := K + (K-1 : ℝ)*ε
  have kk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have large : 1 ≤ (K:ℝ)/ε := (one_le_div hε).mpr (hε1.trans kk)
  have bi (j : Fin K) : b (0,j) = (if j.val=0 then K/ε else 1) ∧ b (1,j) = 1 := by
    simp [b,uniformBids,α,v, mul_ite, hε.ne',div_eq_mul_inv,mul_comm]
  have nonneg (x) : 0 ≤ b x := by
    obtain ⟨i,j⟩ := x
    fin_cases i
    · change 0 ≤ b (0,j); rw [(bi j).1]; split <;> positivity
    · change 0 ≤ b (1,j); rw [(bi j).2]; norm_num
  have instanceOK : IsInstance v c := by
    refine ⟨?_,?_,fun _ _ _ => le_rfl,fun _ => ⟨zero_le_one,le_rfl⟩⟩
    · intro x; dsimp [v]; split <;> (first | positivity | split <;> positivity)
    · intro i j l hj
      dsimp [v]
      split <;> try rfl
      split <;> split <;> first | rfl | linarith | omega
  have wt (x : Item 2 K) : ctr c (a.symm x) = if x.1 = 0 then 1 else 0 := by
    obtain ⟨i,j⟩ := x
    fin_cases i <;> simp [a,canonAlloc,ctr,finProdFinEquiv,c,j.isLt]
  have sumR (f : Item 2 K → ℝ) :
      (∑ t : Fin (2*K), ctr c t * f (a t)) = ∑ j : Fin K, f (0,j) := by
    rw [← a.symm.sum_comp (fun t => ctr c t * f (a t))]
    simp only [wt,Equiv.apply_symm_apply,Fintype.sum_prod_type]
    rw [Fin.sum_univ_two]
    simp
  have sumJ (x y : ℝ) : (∑ j : Fin K, if j.val=0 then x else y) = x + (K-1 : ℝ)*y := by
    have hx (j : Fin K) : (if j.val=0 then x else y) = y + if j=0 then x-y else 0 := by
      by_cases h : j=0
      · simp [h]
      · have hh : j.val ≠ 0 := fun h' => h (Fin.ext h')
        simp [h,hh]
    simp_rw [hx]
    simp [Finset.sum_add_distrib]
    <;> ring
  have rank (t : Fin (2*K)) (ht : t.val<K) : (a t).1 = 0 := by
    have h := wt (a t)
    simp [ctr,c,ht] at h
    exact h
  have valid : IsValid b a := by
    intro s t h
    have formula (u : Fin (2*K)) : b (a u) = if u.val=0 then K/ε else 1 := by
      obtain ⟨⟨i,j⟩,rfl⟩ := a.symm.surjective u
      simp only [Equiv.apply_symm_apply]
      fin_cases i
      · simpa [a,canonAlloc,finProdFinEquiv] using (bi j).1
      · simpa [a,canonAlloc,finProdFinEquiv,show K ≠ 0 by omega] using (bi j).2
    rw [formula,formula]
    split <;> split <;> first | exact large | rfl | omega
  have exp (f : Alloc 2 K → ℝ) : expect π f = f a := by simp [π,pointMass,expect]
  have values (i : Fin 2) : bidderValue v c a i = if i=0 then H else 0 := by
    unfold bidderValue
    simp_rw [show ∀ t : Fin (2*K), (if (a t).1=i then ctr c t*v (a t) else 0) =
        ctr c t*(if (a t).1=i then v (a t) else 0) by intro t; split <;> simp_all]
    rw [sumR (fun x => if x.1=i then v x else 0)]
    fin_cases i <;> simp [v,H]
    simpa using sumJ K ε
  have prices (j : Fin K) : gspPrice b a (a.symm (0,j)) = 1 := by
    let r := a.symm ((1:Fin 2),(0:Fin K))
    have lt : a.symm (0,j) < r := by
      change j.val + K*0 < (0:Fin K).val + K*1
      simpa using j.isLt
    have mem : r ∈ Finset.univ.filter (fun s => a.symm (0,j) < s ∧
        (a s).1 ≠ (a (a.symm (0,j))).1) := by simp [lt,r]
    rw [gspPrice,dif_pos ⟨r,mem⟩]
    apply le_antisymm
    · apply Finset.sup'_le
      intro t ht
      have ne := (Finset.mem_filter.mp ht).2.2
      simp only [Equiv.apply_symm_apply] at ne
      have own : (a t).1=1 := by omega
      simpa [← own] using (bi (a t).2).2.le
    · simpa [r,(bi 0).2] using Finset.le_sup' (fun s => b (a s)) mem
  have gsp (i : Fin 2) : gspPayment c b a i = if i=0 then K else 0 := by
    unfold gspPayment
    rw [← a.symm.sum_comp]
    simp only [wt,Equiv.apply_symm_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
    fin_cases i <;> simp [prices]
  have bound (q : Alloc 2 K) (f : Item 2 K → ℝ) (hf : ∀ x, 0 ≤ f x) :
      bidWelfare c f q ≤ ∑ x, f x := by
    rw [← q.sum_comp f]
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_of_le_one_left (hf _) (by simp [ctr,c]; split <;> norm_num)
  have vopt (i : Fin 2) : optBidWelfareWithout c b i = ∑ x, removeBidder b i x := by
    apply le_antisymm (Finset.sup'_le _ _ (fun q _ => bound q _ (fun x => by
      dsimp [removeBidder]; split <;> first | exact le_rfl | apply nonneg)))
    let E := Equiv.prodCongr (Equiv.swap (0:Fin 2) 1) (Equiv.refl (Fin K))
    fin_cases i
    · apply le_trans _ (Finset.le_sup' (fun q => bidWelfare c (removeBidder b 0) q)
          (Finset.mem_univ (a.trans E)))
      change _ ≤ ∑ t : Fin (2*K), ctr c t * removeBidder b 0 (E (a t))
      rw [sumR (fun x => removeBidder b 0 (E x))]
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,E,removeBidder]
    · apply le_trans _ (Finset.le_sup' (fun q => bidWelfare c (removeBidder b 1) q)
          (Finset.mem_univ a))
      rw [bidWelfare,sumR]
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,removeBidder]
  have vcg (i : Fin 2) : vcgPayment c b a i = if i=0 then K else 0 := by
    rw [vcgPayment,vopt,othersBidWelfare,← a.symm.sum_comp (fun t =>
      if (a t).1 ≠ i then ctr c t * b (a t) else 0)]
    simp only [wt,Equiv.apply_symm_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
    fin_cases i <;> simp [removeBidder,(bi _).2]
  have payment_eq (M : Mechanism) (i : Fin 2) : expPayment M c b π i = if i=0 then K else 0 := by
    rw [expPayment,exp]
    cases M
    · exact gsp i
    · exact vcg i
  have value_eq (i : Fin 2) : expValue v c π i = if i=0 then H else 0 := by
    rw [expValue,exp,values]
  have eqm (M : Mechanism) : IsAutobidEq v c (1/ε) M α π := by
    have inv : 1 ≤ 1/ε := (one_le_div hε).2 hε1
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [α] <;> simpa using inv
    · constructor <;> simp [π,pointMass,apply_ite]
    · intro q h; have : q=a := by simpa [π,pointMass] using h
      subst q; exact valid
    · intro i; change expPayment M c b π i ≤ _
      rw [payment_eq,value_eq]
      split
      · dsimp [H]; nlinarith [mul_nonneg (sub_nonneg.mpr kk) hε.le]
      · simp
    · intro i; change expPayment M c b π i < _ → _
      rw [payment_eq,value_eq]
      split
      next h => simp [h,α]
      · simp
  have wel : expect π (welfare v c) = H := by rw [exp,welfare,Fin.sum_univ_two,values,values]; simp
  have flat (q : Alloc 2 K) : welfare v c q = bidWelfare c v q := by
    unfold welfare bidderValue bidWelfare; rw [Finset.sum_comm]; simp
  have wopt : optWelfare v c = 2*K-1 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro q _
      let extra := fun x : Item 2 K => if x=(0,0) then (K:ℝ)-1 else 0
      have hv (x : Item 2 K) : v x ≤ 1 + extra x := by
        obtain ⟨i,j⟩ := x; fin_cases i <;> by_cases h : j=0 <;> simp [v,extra,h,hε1]
      have h1 := Finset.sum_le_sum (s := Finset.univ) (fun t (_ : t ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hv (q t)) (show 0 ≤ ctr c t by simp [ctr,c]; split <;> norm_num))
      simp only [mul_add,mul_one,Finset.sum_add_distrib] at h1
      have total : (∑ t : Fin (2*K), ctr c t) = K := by simpa using sumR (fun _ => 1)
      have he := bound q extra (by intro x; dsimp [extra]; split <;> linarith)
      simp [extra] at he
      rw [flat,bidWelfare]; rw [bidWelfare] at he
      linarith
    · let E := Equiv.prodCongrLeft (fun j : Fin K => if j=0 then Equiv.refl (Fin 2) else Equiv.swap 0 1)
      apply le_trans _ (Finset.le_sup' (welfare v c) (Finset.mem_univ (a.trans E)))
      rw [flat]
      change _ ≤ ∑ t : Fin (2*K), ctr c t * v (E (a t))
      rw [sumR (fun x => v (E x))]
      have val (j : Fin K) : v (E (0,j)) = if j.val=0 then (K:ℝ) else 1 := by
        by_cases h : j=0 <;> simp [E,Equiv.prodCongrLeft_apply,h,v]
      simp_rw [val]; rw [sumJ]; linarith
  refine ⟨instanceOK,bi,rank,?_,?_,?_,wel,wopt,?_,?_,?_⟩
  · simpa [v,c,π,a,H] using value_eq 0
  · simpa [v,c,π,a,H] using value_eq 1
  · intro M; exact ⟨eqm M,by simpa [b,α,v,c,π,a] using payment_eq M 0,by simpa [b,α,v,c,π,a] using payment_eq M 1⟩
  · change optWelfare v c / expect π (welfare v c) = _; rw [wopt,wel]
  · intro j hj
    have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have h : ContinuousAt (fun e : ℝ => (2*(j:ℝ)-1)/((j:ℝ)+(j-1:ℝ)*e)) 0 := by
      fun_prop (disch := simpa using hj')
    simpa using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  · have lim : Tendsto (fun t : ℕ => 2 - 1/(t:ℝ)) atTop (𝓝 (2-0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    simp only [sub_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp

theorem solution :
    (∀ {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ), IsInstance v c →
      ∀ (A : ℝ) (M : Mechanism) (α : Fin n → ℝ) (π : Alloc n m → ℝ),
        IsAutobidEq v c A M α π → optWelfare v c ≤ 2 * expect π (welfare v c)) ∧
    (∀ (M : Mechanism) (δ : ℝ), 0 < δ →
      ∃ (n m K : ℕ) (v : Item n m → ℝ) (c : Fin K → ℝ) (A : ℝ) (α : Fin n → ℝ)
        (π : Alloc n m → ℝ),
        IsInstance v c ∧ IsAutobidEq v c A M α π ∧ 0 < expect π (welfare v c) ∧
          (2 - δ) * expect π (welfare v c) < optWelfare v c) := by
  classical
  constructor
  · intro n m K v c hI A M α π h
    have hroi := claim_2 v c hI A M α π h
    have hrev : expect π (revenue M c (uniformBids α v)) =
        ∑ i, expPayment M c (uniformBids α v) π i := by
      simp only [expect, revenue, expPayment, Finset.mul_sum]
      exact Finset.sum_comm
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
      show π a * optWelfare v c ≤ π a * (welfare v c a + revenue M c (uniformBids α v) a) from by
        by_cases hz : π a = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left
            (claim_3 v c hI M α (fun i => (h.1 i).1) a (h.2.2.1 a hz)) (h.2.1.1 a))
    rw [← Finset.sum_mul, h.2.1.2, one_mul] at bound
    simp only [mul_add, Finset.sum_add_distrib] at bound
    change optWelfare v c ≤ expect π (welfare v c) + expect π (revenue M c (uniformBids α v)) at bound
    linarith
  · intro M δ hd
    obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (3 / δ))
    have hk : 1 < (K : ℝ) := (le_max_left ..).trans_lt hK
    have hkd : 3 < (K : ℝ) * δ := (div_lt_iff₀ hd).mp ((le_max_right ..).trans_lt hK)
    let ε := 1 / (K : ℝ)
    have he : 0 < ε := by dsimp [ε]; positivity
    have he' : ε ≤ 1 := (div_le_one (by linarith)).2 hk.le
    obtain ⟨hi, _, _, _, _, hm, hw, ho, _⟩ := example_2 K (by exact_mod_cast hk.le) ε he he'
    refine ⟨2,K,K,_,_,_,_,_,hi,(hm M).1,?_,?_⟩
    · rw [hw]; positivity
    · rw [hw,ho]
      have hv : (K : ℝ) * ε = 1 := by dsimp [ε]; field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) he.le,
        mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hk.le) he.le)]
