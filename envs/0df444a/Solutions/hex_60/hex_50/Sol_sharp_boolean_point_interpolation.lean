-- Prove2me | solution 1 for sharp_boolean_point_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:22:02.744498+00:00
-- url     : https://prove2.me/submissions/9f1e6c26-24a0-4d38-95b8-d610aa7a7819

import Definitions.hex_53.hex_4b.Def_B66P0610

open BooleanPointInterpolation

private theorem monoDeg {ι K : Type} [DecidableEq ι] [Field K] {a b : ℕ} (h : a≤b) : polys ι K a≤polys ι K b :=
  Submodule.span_mono fun _ ⟨T,hT,e⟩ => ⟨T,hT.trans h,e⟩
private def gate {ι K : Type} [DecidableEq ι] [Field K] (i : ι) : (Finset ι → K) →ₗ[K] (Finset ι → K) where
  toFun f x := if i∈x then f x else 0
  map_add' f g := by ext x; by_cases h : i∈x <;> simp [h]
  map_smul' t f := by ext x; by_cases h : i∈x <;> simp [h]
private theorem gated {ι K : Type} [DecidableEq ι] [Field K] (i : ι) {d : ℕ} {f : Finset ι → K}
    (hf : f∈polys ι K d) : gate i f∈polys ι K (d+1) := by
  apply (show polys ι K d≤(polys ι K (d+1)).comap (gate i) from ?_) hf
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  have e : gate i (mon (K:=K) T)=mon (insert i T) := by
    ext x; by_cases hi : i∈x <;> simp [gate,mon,Finset.insert_subset_iff,hi]
  change gate i (mon T)∈polys ι K (d+1)
  rw [e]; exact Submodule.subset_span ⟨insert i T,(Finset.card_insert_le ..).trans (by omega),rfl⟩
private theorem interpolate {ι K : Type} [DecidableEq ι] [Field K] (S : Finset (Finset ι)) (d : ℕ)
    (bound : S.card<2^(d+1)) (f : Finset ι → K) : ∃ p∈polys ι K d, ∀ x∈S,p x=f x := by
  classical
  by_cases single : S.card≤1
  · rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · exact ⟨0,(polys ι K d).zero_mem,by simp⟩
    · refine ⟨f a • mon (∅ : Finset ι),(polys ι K d).smul_mem _ (Submodule.subset_span ⟨∅,by simp,rfl⟩),?_⟩
      intro x hx; rw [(Finset.card_le_one.mp single) x hx a ha]; simp [mon]
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge single)
  obtain ⟨i,hi⟩ : ∃ i : ι, decide (i∈a)≠decide (i∈b) := by
    by_contra! eq; exact ne (Finset.ext fun i => by simpa using eq i)
  let bit := fun x : Finset ι => decide (i∈x)
  let cut := fun v : Bool => S.filter fun x => bit x=v
  have pos (v : Bool) : 0<(cut v).card := by
    apply Finset.card_pos.mpr; change bit a≠bit b at hi
    rcases Bool.eq_false_or_eq_true (bit a) with h|h <;> rcases Bool.eq_false_or_eq_true (bit b) with g|g <;> cases v <;> first | exact ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩⟩ | exact ⟨b,Finset.mem_filter.mpr ⟨hb,g⟩⟩ | exact (hi (h.trans g.symm)).elim
  have sum : (cut true).card+(cut false).card=S.card := by
    simpa [cut] using Finset.card_filter_add_card_filter_not (s:=S) (fun x => bit x=true)
  let v := decide ((cut true).card≤(cut false).card)
  have small : (cut v).card≤(cut (!v)).card := by by_cases h : (cut true).card≤(cut false).card <;> simp [v,h] <;> omega
  have total : (cut v).card+(cut (!v)).card=S.card := by cases v <;> simpa [add_comm] using sum
  have hl : (cut v).card<S.card := by have := pos (!v); omega
  have hr : (cut (!v)).card<S.card := by have := pos v; omega
  cases d with
  | zero => simp at bound; omega
  | succ d =>
    have low : (cut v).card<2^(d+1) := by rw [Nat.pow_succ] at bound; omega
    obtain ⟨p,hp,hpval⟩ := interpolate (cut (!v)) (d+1) (hr.trans bound) f
    obtain ⟨q,hq,hqval⟩ := interpolate (cut v) d low (fun x => f x-p x)
    let corr := if v then gate i q else q-gate i q
    have hc : corr∈polys ι K (d+1) := by dsimp [corr]; split <;> first | exact gated i hq | exact (polys ι K _).sub_mem (monoDeg (Nat.le_succ _) hq) (gated i hq)
    refine ⟨p+corr,(polys ι K _).add_mem hp hc,?_⟩
    intro x hx
    by_cases same : bit x=v
    · have H := hqval x (Finset.mem_filter.mpr ⟨hx,same⟩)
      by_cases h : i∈x <;> simp_all [bit,corr,gate]
    · have op : bit x=(!v) := Bool.eq_not_of_ne same
      have H := hpval x (Finset.mem_filter.mpr ⟨hx,op⟩)
      by_cases h : i∈x <;> simp_all [bit,corr,gate]
termination_by S.card
decreasing_by all_goals first | exact hr | exact hl
private theorem sparse {ι K : Type} [DecidableEq ι] [Field K] (S : Finset (Finset ι)) :
    ∃ B : Finset (S → K), B.card≤S.card ∧ (∀ v∈B, v∈rows K S S.card.log2) ∧ Submodule.span K (B : Set (S → K))=⊤ := by
  classical
  let res : (Finset ι → K) →ₗ[K] (S → K) := LinearMap.funLeft K K Subtype.val
  let W := Submodule.span K (rows K S S.card.log2)
  have incl : polys ι K S.card.log2≤W.comap res := by
    apply Submodule.span_le.mpr; rintro _ ⟨T,hT,rfl⟩
    exact show res (mon T)∈W from Submodule.subset_span ⟨T,hT,fun _ => rfl⟩
  have top : W=⊤ := by
    apply top_unique; intro f _; let F := fun x : Finset ι => if h : x∈S then f ⟨x,h⟩ else 0
    obtain ⟨p,hp,val⟩ := interpolate S S.card.log2 Nat.lt_log2_self F
    have eq : res p=f := funext fun x => by change p x.1=_; rw [val x.1 x.2]; simp [F]
    exact eq ▸ (show res p∈W from incl hp)
  obtain ⟨B,sub,card,sp,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (rows K S S.card.log2)
  exact ⟨B,by change B.card=Module.finrank K W at card; rw [card,top]; simp,fun _ h => sub h,sp.trans top⟩
private def alt {ι K : Type} [DecidableEq ι] [Field K] (T : Finset ι) : (Finset ι → K) →ₗ[K] K where
  toFun f := ∑ x∈T.powerset, (-1:K)^x.card*f x
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.mul_sum,mul_left_comm]
private theorem killing {ι K : Type} [DecidableEq ι] [Field K] (T : Finset ι) (d : ℕ) (lt : d<T.card) :
    polys ι K d ≤ LinearMap.ker (alt T) := by
  classical
  apply Submodule.span_le.mpr; rintro _ ⟨U,hU,rfl⟩
  obtain ⟨i,hi,out⟩ := Finset.not_subset.mp (show ¬T⊆U from fun h => Nat.not_lt_of_ge (Finset.card_le_card h) (hU.trans_lt lt))
  change ∑ x∈T.powerset, (-1:K)^x.card*mon U x=0
  conv_lhs => rw [←Finset.insert_erase hi,Finset.sum_powerset_insert (Finset.notMem_erase _ _)]
  rw [←Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro x hx
  have ix : i∉x := fun h => (Finset.notMem_erase i T) (Finset.mem_powerset.mp hx h)
  have sub : U⊆insert i x ↔ U⊆x := by
    refine ⟨fun h j hj => (Finset.mem_insert.mp (h hj)).resolve_left (fun eq => out (eq ▸ hj)),fun h => h.trans (Finset.subset_insert ..)⟩
  by_cases h : U⊆x <;> simp [Finset.card_insert_of_notMem ix,mon,sub,pow_succ,h]
private theorem expandBasis {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (S : Finset (Finset ι)) (d : ℕ) (B : Finset (S → K))
    (orig : ∀ v∈B, v∈rows K S d) (sp : Submodule.span K (B : Set (S → K))=Submodule.span K (rows K S d)) :
    (nextRows B).card≤(Fintype.card ι+1)*B.card ∧ ∃ C⊆nextRows B, C.card≤S.card ∧
    (∀ v∈C, v∈rows K S (d+1)) ∧ Submodule.span K (C : Set (S → K))=Submodule.span K (rows K S (d+1)) := by
  classical
  let R := nextRows B
  have inB {v : S → K} (hv : v∈B) : v∈R := Finset.mem_union_left _ hv
  have inMask (i : ι) {v : S → K} (hv : v∈B) : stepMask i v∈R :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hv⟩)
  have lim := Finset.card_biUnion_le_card_mul (Finset.univ : Finset ι) (fun i => B.image (stepMask i)) B.card (fun _ _ => Finset.card_image_le)
  have eqrow (T : Finset ι) (i : ι) : stepMask (S:=S) i (fun x => mon (K:=K) T x.1)=(fun x => mon (insert i T) x.1) := by
    ext x; by_cases h : i∈x.1 <;> simp [stepMask,mon,Finset.insert_subset_iff,h]
  have sound : (R : Set (S → K)) ⊆ rows K S (d+1) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · obtain ⟨T,hT,val⟩ := orig v h; exact ⟨T,by omega,val⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨T,hT,val⟩ := orig w hw; rw [show w=(fun x => mon T x.1) from funext val,eqrow]
      exact ⟨insert i T,(Finset.card_insert_le ..).trans (by omega),fun _ => rfl⟩
  have complete : Submodule.span K (R : Set (S → K))=Submodule.span K (rows K S (d+1)) := by
    apply le_antisymm (Submodule.span_mono sound); apply Submodule.span_le.mpr
    rintro v ⟨T,hT,val⟩
    by_cases small : T.card≤d
    · apply (Submodule.span_mono (show (B : Set (S → K)) ⊆ R from fun _ hx => inB hx))
      rw [sp]; exact Submodule.subset_span ⟨T,small,val⟩
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<T.card by omega)
      have lift : Submodule.span K (B : Set (S → K)) ≤ (Submodule.span K (R : Set (S → K))).comap (stepMask i) :=
        Submodule.span_le.mpr fun _ h => Submodule.subset_span (inMask i h)
      have h : (fun x : S => mon (K:=K) (T.erase i) x.1) ∈ Submodule.span K (B : Set (S → K)) := by
        rw [sp]; exact Submodule.subset_span ⟨T.erase i,by rw [Finset.card_erase_of_mem hi]; omega,fun _ => rfl⟩
      have g : stepMask i (fun x : S => mon (K:=K) (T.erase i) x.1) ∈ Submodule.span K (R : Set (S → K)) := lift h
      rw [eqrow,Finset.insert_erase hi,←funext val] at g; exact g
  obtain ⟨C,sub,num,span,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (R : Set (S → K))
  refine ⟨(Finset.card_union_le ..).trans (by simp only [Finset.card_univ] at lim; rw [Nat.add_mul,Nat.one_mul]; omega),C,sub,?_,fun _ h => sound (sub h),span.trans complete⟩
  rw [num]; simpa using (Submodule.finrank_le (Submodule.span K (R : Set (S → K))))
private theorem dualBound {ι K : Type} [DecidableEq ι] [Field K] (S : Finset (Finset ι)) (d : ℕ) (w : S → K)
    (nonzero : ∃ x,w x≠0) (null : ∀ T : Finset ι, T.card≤d → ∑ x : S,w x*mon T x.1=0) : 2^(d+1)≤S.card := by
  classical
  by_contra! h; obtain ⟨x,hx⟩ := nonzero
  let F := fun y : Finset ι => if y=x.1 then (1:K) else 0
  obtain ⟨p,hp,val⟩ := interpolate S d h F
  let test : (Finset ι → K) →ₗ[K] K := {
    toFun := fun q => ∑ y : S,w y*q y.1
    map_add' := fun a b => by simp [mul_add,Finset.sum_add_distrib]
    map_smul' := fun t q => by simp [Finset.mul_sum,mul_left_comm] }
  have le : polys ι K d≤LinearMap.ker test := Submodule.span_le.mpr (fun _ ⟨T,hT,e⟩ => e ▸ null T hT)
  have z := LinearMap.mem_ker.mp (le hp)
  change ∑ y : S,w y*p y.1=0 at z
  rw [Finset.sum_congr rfl (fun y _ => congrArg (w y * ·) (val y.1 y.2))] at z
  apply hx; simpa [F,mul_ite,←Subtype.ext_iff] using z
theorem solution {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (S : Finset (Finset ι)) :
    (∃ B : Finset (S → K), B.card≤S.card ∧ (∀ v∈B, v∈BooleanPointInterpolation.rows K S S.card.log2) ∧ Submodule.span K (B : Set (S → K))=⊤) ∧
    (∀ d (w : S → K), (∃ x,w x≠0) → (∀ T : Finset ι, T.card≤d → ∑ x : S,w x*BooleanPointInterpolation.mon T x.1=0) → 2^(d+1)≤S.card) ∧
    (∀ d (B : Finset (S → K)), (∀ v∈B,v∈BooleanPointInterpolation.rows K S d) → Submodule.span K (B : Set (S → K))=Submodule.span K (BooleanPointInterpolation.rows K S d) →
      (BooleanPointInterpolation.nextRows B).card≤(Fintype.card ι+1)*B.card ∧ ∃ C⊆BooleanPointInterpolation.nextRows B, C.card≤S.card ∧
      (∀ v∈C,v∈BooleanPointInterpolation.rows K S (d+1)) ∧ Submodule.span K (C : Set (S → K))=Submodule.span K (BooleanPointInterpolation.rows K S (d+1))) ∧
    (∀ (N : ℕ), 2≤N → ∃ (U : Finset (Finset ℕ)) (t : Finset ℕ), U.card=N ∧ t∈U ∧
       ∀ d<N.log2, ¬∃ p∈BooleanPointInterpolation.polys ℕ K d, ∀ x∈U, p x=if x=t then 1 else 0) := by
  classical
  refine ⟨sparse S,dualBound S,expandBasis S,?_⟩; intro N hn
  let T := Finset.range N.log2
  have hp : T.powerset.card≤N := by simpa [T] using (Nat.le_log2 (show N≠0 by omega)).1 (le_refl N.log2)
  obtain ⟨U,sub,_,card⟩ := Finset.exists_subsuperset_card_eq (t:=(Finset.range N).powerset)
    (Finset.powerset_mono.mpr (Finset.range_mono (Nat.log2_le_self N))) hp (by simp; exact (Nat.lt_two_pow_self).le)
  refine ⟨U,T,card,sub (Finset.mem_powerset.mpr (Finset.Subset.refl _)),?_⟩
  rintro d lt ⟨p,hp,vals⟩
  have vanish := LinearMap.mem_ker.mp (killing (K:=K) T d (by simpa [T] using lt) hp)
  change ∑ x∈T.powerset, (-1:K)^x.card*p x=0 at vanish
  rw [Finset.sum_congr rfl (fun x hx => congrArg (fun z : K => (-1:K)^x.card*z) (vals x (sub hx)))] at vanish
  simpa [mul_ite,T] using vanish
