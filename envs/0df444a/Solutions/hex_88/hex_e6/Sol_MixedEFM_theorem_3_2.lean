-- Prove2me | solution 1 for MixedEFM.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:35.878095+00:00
-- url     : https://prove2.me/submissions/e26c8d79-b36a-41e2-b647-9778dbc77fb4

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

open MixedEFM
noncomputable section

open MeasureTheory Set Filter Topology

variable {Agent : Type} [Fintype Agent] [Nonempty Agent]

private theorem compress {ι : Type} [Fintype ι] (v : ι → Agent → ℝ)
    (w : ι → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) :
    ∃ u : ι → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∑ j, u j * v j i = ∑ j, w j * v j i) ∧
      (Finset.univ.filter fun j => 0 < u j ∧ u j < 1).card ≤ Fintype.card Agent := by
  classical
  let L := fun u : ι → ℝ => ∑ j, u j • v j
  let K := Icc (0 : ι → ℝ) 1 ∩ {u | L u = L w}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (show Continuous L by unfold L; fun_prop) continuous_const)
  have hwK : w ∈ K := ⟨⟨fun j => (hw j).1,fun j => (hw j).2⟩,rfl⟩
  obtain ⟨u,hu⟩ := hK.extremePoints_nonempty ⟨w,hwK⟩
  have hb (j : ι) : u j ∈ Icc (0 : ℝ) 1 := ⟨hu.1.1.1 j,hu.1.1.2 j⟩
  have he : L u = L w := hu.1.2
  refine ⟨u,hb,fun i => ?_,?_⟩
  · simpa [L,Finset.sum_apply] using congrFun he i
  let J := Finset.univ.filter fun j => 0 < u j ∧ u j < 1
  suffices LinearIndependent ℝ (fun j : J => v j.val) by
    simpa only [Module.finrank_pi,Fintype.card_coe] using this.fintype_card_le_finrank
  by_contra hlin
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hlin
  let d := fun a => if h : a ∈ J then c ⟨a,h⟩ else 0
  have hd : L d = 0 := by
    calc
      L d = ∑ a ∈ J, d a • v a := (Finset.sum_subset (Finset.subset_univ _)
        (fun a _ ha => by simp [d,ha])).symm
      _ = ∑ a : J, c a • v a.val := by
        rw [← Finset.sum_finset_coe (fun a => d a • v a) J]
        apply Finset.sum_congr rfl
        intro a _; simp [d]
      _ = 0 := hc
  let x := fun t : ℝ => fun a => u a + t * d a
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), x t ∈ K := by
    have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, x t a ∈ Icc (0:ℝ) 1 := by
      apply eventually_all.mpr
      intro a
      by_cases ha : a ∈ J
      · have hai := (Finset.mem_filter.mp ha).2
        have cont : ContinuousAt (fun t => x t a) 0 := by unfold x; fun_prop
        apply cont.eventually
        exact Icc_mem_nhds (by simpa [x] using hai.1) (by simpa [x] using hai.2)
      · exact Eventually.of_forall fun t => by simpa [x,d,ha] using hb a
    filter_upwards [h] with t ht
    refine ⟨⟨fun a => (ht a).1,fun a => (ht a).2⟩,?_⟩
    change L (x t) = L w
    calc
      L (x t) = L u + t • L d := by
        simp only [L,x,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
      _ = L w := by rw [hd,smul_zero,add_zero,he]
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), x (-t) ∈ K := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    exact hneg.eventually hx
  obtain ⟨t,ht,htx,htn⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hx.and hn).filter_mono nhdsWithin_le_nhds)).exists
  have eq : x t = u := by
    apply hu.2 htx htn
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext a; simp [x]; ring
  have hz := congrFun eq j.val
  simp [x,d,j.property,ht.ne',hj] at hz

private abbrev cake := Icc (0:ℝ) 1

private def total (C : Cake Agent) (S : Set ℝ) : ℝ := ∑ i, C.utility i S

private theorem valueNN {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hs : MeasurableSet S) (hsub : S ⊆ cake) (i : Agent) : 0 ≤ C.utility i S :=
  setIntegral_nonneg hs fun x hx => (hC i).2.2 _ (hsub hx)

private theorem bisect {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hs : MeasurableSet S) (hsub : S ⊆ cake) :
    ∃ R : Bool → Set ℝ, (∀ b, MeasurableSet (R b) ∧ R b ⊆ S ∧ total C (R b) = total C S / 2) ∧
      Disjoint (R false) (R true) ∧ ∀ i, C.utility i (R false) + C.utility i (R true) = C.utility i S := by
  let f := fun x => total C (Icc 0 x ∩ S)
  have cont : ContinuousOn f cake := by
    unfold f total
    apply continuousOn_finsetSum
    intro i _
    have hi : IntegrableOn (S.indicator (C.density i)) cake := (hC i).2.1.indicator hs
    simpa only [Cake.utility, setIntegral_indicator hs] using
      intervalIntegral.continuousOn_primitive_Icc hi
  have nn : 0 ≤ total C S := Finset.sum_nonneg fun i _ => valueNN hC hs hsub i
  have h0 : f 0 = 0 := by
    unfold f total
    apply Finset.sum_eq_zero
    intro i _
    apply setIntegral_measure_zero
    exact measure_mono_null inter_subset_left (by simp)
  have h1 : f 1 = total C S := by simp only [f,inter_eq_self_of_subset_right hsub]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) cont
    (show total C S / 2 ∈ Icc (f 0) (f 1) by rw [h0,h1]; constructor <;> linarith)
  let A := Icc 0 x ∩ S
  have hm : MeasurableSet A := measurableSet_Icc.inter hs
  have ha : A ⊆ S := inter_subset_right
  have he (i : Agent) : C.utility i (S \ A) = C.utility i S - C.utility i A :=
    setIntegral_sdiff hm ((hC i).2.1.mono_set hsub) ha
  change total C A = total C S / 2 at hx
  refine ⟨fun b => if b then S \ A else A,?_,?_,?_⟩
  · rintro (_ | _)
    · exact ⟨hm,ha,hx⟩
    · refine ⟨hs.diff hm,sdiff_subset,?_⟩
      change total C (S \ A) = _
      unfold total at *
      simp_rw [he,Finset.sum_sub_distrib]; linarith
  · exact disjoint_sdiff_right
  · intro i; simp [he]

private def Ready (C : Cake Agent) (S : Set ℝ) (goal : Agent → ℝ) (e : ℝ) (Y : Set ℝ) : Prop :=
  MeasurableSet Y ∧ Y ⊆ S ∧
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → Set ℝ) (w : ι → ℝ),
    Fintype.card ι ≤ Fintype.card Agent ∧
    (∀ j, MeasurableSet (R j) ∧ R j ⊆ S ∧ Disjoint Y (R j) ∧ total C (R j) ≤ e) ∧
    (∀ a b, a ≠ b → Disjoint (R a) (R b)) ∧
    (∀ j, w j ∈ Icc (0:ℝ) 1) ∧
    ∀ i, C.utility i Y + ∑ j, w j * C.utility i (R j) = goal i

private theorem compressCells {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hy : MeasurableSet Y) (hys : Y ⊆ S)
    {ι : Type} [Fintype ι] (R : ι → Set ℝ) (w : ι → ℝ)
    (hR : ∀ j, MeasurableSet (R j) ∧ R j ⊆ S ∧ Disjoint Y (R j) ∧ total C (R j) ≤ e)
    (hd : ∀ a b, a ≠ b → Disjoint (R a) (R b)) (hw : ∀ j, w j ∈ Icc (0:ℝ) 1)
    (heq : ∀ i, C.utility i Y + ∑ j, w j * C.utility i (R j) = goal i) :
    ∃ Z, Y ⊆ Z ∧ Ready C S goal e Z := by
  classical
  obtain ⟨u,hu,he,hcard⟩ := compress (fun j i => C.utility i (R j)) w hw
  let A := Finset.univ.filter fun j => u j = 1
  let B := Finset.univ.filter fun j => 0 < u j ∧ u j < 1
  let T := ⋃ j : A, R j.val
  have ht : MeasurableSet T := MeasurableSet.iUnion fun j => (hR _).1
  have hts : T ⊆ S := iUnion_subset fun j => (hR _).2.1
  have hyt : Disjoint Y T := disjoint_iUnion_right.mpr fun j => (hR _).2.2.1
  refine ⟨Y ∪ T, subset_union_left, hy.union ht, union_subset hys hts,
    B, inferInstance, fun j => R j.val, fun j => u j.val, ?_,?_,?_,fun j => hu _,?_⟩
  · rw [Fintype.card_coe]; exact hcard
  · intro j
    refine ⟨(hR _).1,(hR _).2.1, disjoint_union_left.mpr ⟨(hR _).2.2.1,?_⟩,(hR _).2.2.2⟩
    apply disjoint_iUnion_left.mpr
    intro a
    apply hd
    intro h
    have h1 : u a.val = 1 := (Finset.mem_filter.mp a.property).2
    have h2 : u j.val < 1 := (Finset.mem_filter.mp j.property).2.2
    exact h2.ne (h ▸ h1)
  · exact fun a b ne => hd _ _ (fun h => ne (Subtype.ext h))
  · intro i
    have add : C.utility i (Y ∪ T) = C.utility i Y + C.utility i T :=
      setIntegral_union hyt ht ((hC i).2.1.mono_set (hys.trans hs))
        ((hC i).2.1.mono_set (hts.trans hs))
    have exactT : C.utility i T = ∑ j ∈ A, C.utility i (R j) := by
      rw [← Finset.sum_finset_coe (fun j => C.utility i (R j)) A]
      apply integral_iUnion_fintype (fun j => (hR j.val).1)
        (fun a b ne => hd _ _ (fun h => ne (Subtype.ext h)))
        (fun j => (hC i).2.1.mono_set ((hR j.val).2.1.trans hs))
    have split : (∑ j ∈ A, C.utility i (R j)) + (∑ j ∈ B, u j * C.utility i (R j)) =
        ∑ j, u j * C.utility i (R j) := by
      unfold A B
      rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨h0,h1⟩ := hu j
      rcases h0.eq_or_lt with h | h
      · simp [← h]
      rcases h1.eq_or_lt with h' | h'
      · simp [h']
      · simp [h,h',h'.ne]
    rw [add,exactT,add_assoc,← heq i,← he i,← split]
    exact congrArg (fun x => C.utility i Y + ((∑ j ∈ A, C.utility i (R j)) + x))
      (Finset.sum_finset_coe (fun j => u j * C.utility i (R j)) B)

private theorem refineCells {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hy : Ready C S goal e Y) :
    ∃ Z, Y ⊆ Z ∧ Ready C S goal (e / 2) Z := by
  obtain ⟨hy,hys,ι,inst,R,w,_,hR,hd,hw,he⟩ := hy
  have h (j : ι) := bisect hC (hR j).1 ((hR j).2.1.trans hs)
  choose T hT using h
  refine compressCells hC hs hy hys (fun a : ι × Bool => T a.1 a.2) (fun a => w a.1)
    ?_ ?_ (fun a => hw a.1) ?_
  · rintro ⟨j,b⟩
    obtain ⟨hm,hsub,hval⟩ := (hT j).1 b
    exact ⟨hm,hsub.trans (hR j).2.1,(hR j).2.2.1.mono_right hsub,
      hval.trans_le (by linarith [(hR j).2.2.2])⟩
  · rintro ⟨j,b⟩ ⟨k,c⟩ ne
    by_cases h : j = k
    · subst k
      cases b <;> cases c
      · exact (ne rfl).elim
      · exact (hT j).2.1
      · exact (hT j).2.1.symm
      · exact (ne rfl).elim
    · exact (hd j k h).mono ((hT j).1 b).2.1 ((hT k).1 c).2.1
  · intro i
    rw [← he i, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    dsimp only
    rw [add_comm,← mul_add,(hT j).2.2 i]

private theorem readyBound {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hn : 0 ≤ e) (hy : Ready C S goal e Y) (i : Agent) :
    goal i - Fintype.card Agent * e ≤ C.utility i Y ∧ C.utility i Y ≤ goal i := by
  obtain ⟨_,_,ι,inst,R,w,hcard,hR,_,hw,he⟩ := hy
  have hnn (j : ι) (a : Agent) : 0 ≤ C.utility a (R j) :=
    valueNN hC (hR j).1 ((hR j).2.1.trans hs) a
  have bound (j : ι) : C.utility i (R j) ≤ e :=
    (Finset.single_le_sum (fun a _ => hnn j a) (Finset.mem_univ i)).trans (hR j).2.2.2
  have up : (∑ j, w j * C.utility i (R j)) ≤ Fintype.card Agent * e := by
    calc
      _ ≤ ∑ _ : ι, e := Finset.sum_le_sum fun j _ =>
        (mul_le_of_le_one_left (hnn j i) (hw j).2).trans (bound j)
      _ = (Fintype.card ι : ℝ) * e := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hn
  have low : 0 ≤ ∑ j, w j * C.utility i (R j) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).1 (hnn j i)
  constructor <;> linarith [he i]

private theorem proportional {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hm : MeasurableSet S) (hs : S ⊆ cake) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ Y ⊆ S ∧ ∀ i, C.utility i Y = p * C.utility i S := by
  classical
  let goal := fun i => p * C.utility i S
  let e := fun n : ℕ => total C S * (1/2:ℝ)^n
  let P := fun (n : ℕ) (Y : Set ℝ) => Ready C S goal (e n) Y
  have start : P 0 ∅ := by
    refine ⟨MeasurableSet.empty,empty_subset _,Unit,inferInstance,fun _ => S,fun _ => p,
      ?_,?_,?_,fun _ => hp,?_⟩
    · rw [Fintype.card_unit]; exact Fintype.card_pos
    · exact fun _ => ⟨hm,Subset.rfl,by simp,by simp [e]⟩
    · exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
    · intro i; simp [Cake.utility,goal]
  have step (n : ℕ) (y : {Y // P n Y}) : ∃ z : {Z // P (n+1) Z}, y.val ⊆ z.val := by
    obtain ⟨Z,hz,h⟩ := refineCells hC hs y.property
    exact ⟨⟨Z,by simpa only [P,e,pow_succ,div_eq_mul_inv,one_mul,mul_assoc] using h⟩,hz⟩
  choose next hnext using step
  let seq : (n : ℕ) → {Y // P n Y} := Nat.rec ⟨∅,start⟩ next
  let Y := fun n => (seq n).val
  have hy (n : ℕ) : Ready C S goal (e n) (Y n) := (seq n).property
  have mono : Monotone Y := monotone_nat_of_le_succ fun n => hnext n (seq n)
  have sub : (⋃ n, Y n) ⊆ S := iUnion_subset fun n => (hy n).2.1
  refine ⟨⋃ n, Y n,MeasurableSet.iUnion fun n => (hy n).1,sub,?_⟩
  intro i
  have ht := tendsto_setIntegral_of_monotone (fun n => (hy n).1) mono
    ((hC i).2.1.mono_set (sub.trans hs))
  have nonneg : 0 ≤ total C S := Finset.sum_nonneg fun j _ => valueNN hC hm hs j
  have b (n : ℕ) := readyBound hC hs (show 0 ≤ e n by unfold e; positivity) (hy n) i
  have te : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (total C S)
  have tl : Tendsto (fun n => goal i - Fintype.card Agent * e n) atTop (𝓝 (goal i)) := by
    simpa using (tendsto_const_nhds (x := goal i)).sub (te.const_mul (Fintype.card Agent : ℝ))
  exact tendsto_nhds_unique ht (tendsto_of_tendsto_of_tendsto_of_le_of_le tl tendsto_const_nhds
    (fun n => (b n).1) (fun n => (b n).2))

variable [DecidableEq Agent]

private theorem partition {C : Cake Agent} (hC : C.Valid) (p : Agent → ℝ) (A : Finset Agent)
    (hne : A.Nonempty) (hp : ∀ j ∈ A, 0 ≤ p j) (R : Set ℝ) (hm : MeasurableSet R) (hs : R ⊆ cake)
    (he : ∀ i, C.utility i R = (∑ j ∈ A, p j) * C.utility i cake) :
    ∃ Y : Agent → Set ℝ, (∀ i, MeasurableSet (Y i)) ∧ (∀ i, Y i ⊆ R) ∧
      (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧ (⋃ i, Y i) = R ∧
      (∀ i, i ∉ A → Y i = ∅) ∧ ∀ i j, j ∈ A → C.utility i (Y j) = p j * C.utility i cake := by
  classical
  induction A using Finset.induction_on generalizing R with
  | empty => simp at hne
  | @insert a A ha ih =>
    have pa := hp a (Finset.mem_insert_self _ _)
    have hpa : ∀ j ∈ A, 0 ≤ p j := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha] at he
    by_cases hn : A.Nonempty
    · let d := p a + ∑ j ∈ A, p j
      have hd : p a ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg hpa)
      have hd0 := pa.trans hd
      have hr : p a / d ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg pa hd0,div_le_one_of_le₀ hd hd0⟩
      obtain ⟨Z,hzm,hzs,hz⟩ := proportional hC hm hs _ hr
      have hzval (i : Agent) : C.utility i Z = p a * C.utility i cake := by
        rw [hz,he]
        change p a / d * (d * _) = _
        rw [← mul_assoc]
        by_cases hd' : d = 0
        · have hpa' : p a = 0 := by linarith
          simp [hpa']
        · rw [div_mul_cancel₀ _ hd']
      have hrem (i : Agent) : C.utility i (R \ Z) = (∑ j ∈ A, p j) * C.utility i cake := by
        rw [show C.utility i (R \ Z) = C.utility i R - C.utility i Z from
          setIntegral_sdiff hzm ((hC i).2.1.mono_set hs) hzs,he,hzval]
        ring
      obtain ⟨Y,hY,hsub,hdis,hcov,hout,hval⟩ := ih hn hpa (R \ Z) (hm.diff hzm)
        (sdiff_subset.trans hs) hrem
      refine ⟨Function.update Y a Z,?_,?_,?_,?_,?_,?_⟩
      · intro i; by_cases h : i = a
        · subst i; simpa using hzm
        · simpa [h] using hY i
      · intro i; by_cases h : i = a
        · subst i; simpa using hzs
        · simpa [h] using (hsub i).trans sdiff_subset
      · intro i j ne
        by_cases hi : i = a
        · subst i; rw [Function.update_self,Function.update_of_ne ne.symm]
          exact disjoint_sdiff_right.mono_right (hsub j)
        by_cases hj : j = a
        · subst j; rw [Function.update_of_ne hi,Function.update_self]
          exact disjoint_sdiff_right.symm.mono_left (hsub i)
        · simpa [hi,hj] using hdis i j ne
      · ext x
        rw [mem_iUnion]
        constructor
        · rintro ⟨i,hx⟩
          by_cases hi : i = a
          · subst i; rw [Function.update_self] at hx; exact hzs hx
          · rw [Function.update_of_ne hi] at hx; exact (hsub i hx).1
        · intro hx
          by_cases h : x ∈ Z
          · exact ⟨a,by simpa using h⟩
          · have hx' : x ∈ ⋃ i, Y i := hcov.symm ▸ (show x ∈ R \ Z from ⟨hx,h⟩)
            obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
            have hne : i ≠ a := by intro e; subst i; simp [hout a ha] at hi
            exact ⟨i,by simpa [hne] using hi⟩
      · intro i hi
        simp only [Finset.mem_insert,not_or] at hi
        simp [hi.1,hout i hi.2]
      · intro i j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hzval i
        · have h : j ≠ a := fun e => ha (e ▸ hj)
          simpa [h] using hval i j hj
    · have heA := Finset.not_nonempty_iff_eq_empty.mp hn
      subst A
      refine ⟨fun i => if i = a then R else ∅,?_,?_,?_,?_,?_,?_⟩
      · intro i; by_cases h : i = a <;> simp [h,hm]
      · intro i; by_cases h : i = a <;> simp [h]
      · intro i j hij; dsimp only; split_ifs <;> simp <;> grind
      · ext x; simp
      · intro i hi; simp at hi; simp [hi]
      · intro i j hj; simp at hj; subst j; simpa using he i

variable {Item : Type} [Fintype Item] [DecidableEq Item]

private theorem clip (B : Finset Agent) (hne : B.Nonempty) (p : Agent → ℝ)
    (hp : ∀ i, 0 ≤ p i) : ∃ t : ℝ, ∑ i ∈ B, max (p i - t) 0 = 1 := by
  let f := fun t : ℝ => ∑ i ∈ B, max (p i - t) 0
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image B p hne
  have cont : Continuous f := by unfold f; fun_prop
  have lo : 1 ≤ f (-1) := by
    have h : max (p b - -1) 0 ≤ f (-1) := Finset.single_le_sum
      (f := fun i => max (p i - -1) 0) (fun _ _ => le_max_right _ _) hb
    exact le_trans ((show 1 ≤ p b - -1 by linarith [hp b]).trans (le_max_left _ _)) h
  have hi : f (p b) = 0 := Finset.sum_eq_zero fun i hi =>
    max_eq_right (sub_nonpos.mpr (hmax i hi))
  obtain ⟨t,_,h⟩ := intermediate_value_Icc' (show -1 ≤ p b by linarith [hp b]) cont.continuousOn
    (show 1 ∈ Icc (f (p b)) (f (-1)) from ⟨by rw [hi];norm_num,lo⟩)
  exact ⟨t,h⟩

private theorem extendItems (I : Model Agent Item) (C : Cake Agent) (A : Allocation Agent Item)
    (hC : C.Valid) (hEF1 : Fairness.EF1 I A) (p : Agent → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hfree : ∀ i j, 0 < C.utility i cake →
      I.utility i (A.bundle i) + C.utility i cake * p i ≥
      I.utility i (A.bundle j) + C.utility i cake * p j) :
    ∃ X : MixedAllocation Agent Item, X.items = A ∧ Fairness.EFM I C X := by
  let P := Finset.univ.filter fun i => 0 < C.utility i cake
  let B := if P.Nonempty then P else Finset.univ
  have hne : B.Nonempty := by unfold B; split; assumption; exact Finset.univ_nonempty
  obtain ⟨t,ht⟩ := clip B hne p hp
  let q := fun i => max (p i - t) 0
  obtain ⟨Y,hm,hs,hd,hcov,hout,hval⟩ := partition hC q B hne
    (fun _ _ => le_max_right _ _) cake measurableSet_Icc Subset.rfl
    (fun i => by change _ = (∑ j ∈ B, max (p j - t) 0) * _; rw [ht,one_mul])
  refine ⟨⟨A,Y,hm,hs,hd,hcov⟩,rfl,?_⟩
  intro i j
  by_cases hz : C.utility i (Y j) = 0
  · rcases hEF1 i j with h | h
    · left
      change I.utility i (A.bundle i) + C.utility i (Y i) ≥ I.utility i (A.bundle j) + C.utility i (Y j)
      linarith [valueNN hC (hm i) (hs i) i]
    · exact Or.inr ⟨hz,h⟩
  have hj : j ∈ B := by
    by_contra nh; exact hz (by simp [hout j nh,Cake.utility])
  have cn : 0 ≤ C.utility i cake := valueNN hC measurableSet_Icc Subset.rfl i
  have cp : 0 < C.utility i cake := cn.lt_of_ne fun h => hz (by rw [hval i j hj,← h,mul_zero])
  have hi : i ∈ B := by
    have h : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, cp⟩
    simpa [B,show P.Nonempty from ⟨i,h⟩] using h
  have hq : q j = p j - t := by
    unfold q
    apply max_eq_left
    by_contra! h
    exact hz (by rw [hval i j hj,show q j = 0 from max_eq_right h.le,zero_mul])
  left
  change I.utility i (A.bundle i) + C.utility i (Y i) ≥ I.utility i (A.bundle j) + C.utility i (Y j)
  rw [hval i i hi,hval i j hj,hq]
  linarith [hfree i j cp,mul_le_mul_of_nonneg_right (show p i - t ≤ q i from le_max_left _ _) cn]

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (C : Cake Agent) (A : Allocation Agent Item)
    (hC : C.Valid) (hnorm : C.Normalized)
    (hEF1 : Fairness.EF1 I A) (hfree : Fairness.EnvyFreeable I A) :
    ∃ X : MixedAllocation Agent Item, X.items = A ∧ Fairness.EFM I C X := by
  obtain ⟨p,hp,hfree'⟩ := hfree
  refine extendItems I C A hC hEF1 p hp ?_
  intro i j hi
  rcases hnorm i with he | he
  · exact (hi.ne' he).elim
  · rw [he,one_mul,one_mul]; exact hfree' i j
