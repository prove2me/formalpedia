-- Prove2me | solution 1 for exact_hard_query_recovery_by_weight_cuts
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:27:47.054142+00:00
-- url     : https://prove2.me/submissions/b8469aca-c692-49e2-8a6f-794e711a0f14

import Definitions.hex_61.hex_0b.Def_B66P0202

open HardBudget
open scoped BigOperators

namespace HardBudget

private theorem memFamily {n : ℕ} (K : Finset ℕ) (x : Word n) :
    x ∈ family n K ↔ weight x ∈ K := by
  unfold family
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩⟩

private theorem memNeighbors {q m : ℕ} (K : Finset ℕ) (r : Word q) :
    r ∈ neighbors q m K ↔ ∃ x : Word (q+m), weight x ∈ K ∧ reply x = r := by
  simp only [neighbors, Finset.mem_image, memFamily]

private theorem weightEq {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Word n) :
    weight (reorder e x) = weight x := by
  classical
  let f : {i : Fin n // reorder e x i = true} ≃ {j : Fin n // x j = true} :=
    { toFun := fun i => ⟨e i.1,i.2⟩
      invFun := fun j => ⟨e.symm j.1,by simpa only [reorder,Equiv.apply_symm_apply] using j.2⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.1)
      right_inv := fun j => Subtype.ext (e.apply_symm_apply j.1) }
  simpa only [Fintype.card_subtype,weight] using Fintype.card_congr f

private theorem sameWeight {n : ℕ} (x y : Word n) (h : weight x = weight y) :
    ∃ e : Equiv.Perm (Fin n), reorder e x = y := by
  classical
  let px := fun i : Fin n => x i = true
  let py := fun i : Fin n => y i = true
  have T : Fintype.card {i // py i} = Fintype.card {i // px i} := by
    simpa only [Fintype.card_subtype,px,py,weight] using h.symm
  have F : Fintype.card {i // ¬py i} = Fintype.card {i // ¬px i} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,T]
  let t := Fintype.equivOfCardEq T
  let f := Fintype.equivOfCardEq F
  let e := (Equiv.sumCompl py).symm.trans ((Equiv.sumCongr t f).trans (Equiv.sumCompl px))
  refine ⟨e,funext fun i => ?_⟩
  obtain ⟨z,rfl⟩ := (Equiv.sumCompl py).surjective i
  cases z with
  | inl j =>
    change x (e ((Equiv.sumCompl py) (Sum.inl j))) = y ((Equiv.sumCompl py) (Sum.inl j))
    calc
      _ = x (t j).1 := congrArg x (by
        simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
        rfl)
      _ = _ := (t j).2.trans j.2.symm
  | inr j =>
    change x (e ((Equiv.sumCompl py) (Sum.inr j))) = y ((Equiv.sumCompl py) (Sum.inr j))
    have E : e ((Equiv.sumCompl py) (Sum.inr j))=(f j).1 := by
      simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [E]
    change x (f j).1=y j.1
    cases hx : x (f j).1 <;> cases hy : y j.1
    · rfl
    · exact (j.2 hy).elim
    · exact ((f j).2 hx).elim
    · rfl

private def hits {q m : ℕ} (p : Plan q m) (S : Finset (Word (q+m))) : ℕ :=
  (S.filter fun x => result p x = x).card

private theorem hitsBound {q m : ℕ} (U : Finset ℕ) (p : Plan q m) :
    hits p (family (q+m) U) ≤ (neighbors q m U).card := by
  classical
  unfold hits
  let obs := fun x : Word (q+m) => reply (reorder (p.order x) x)
  apply Finset.card_le_card_of_injOn obs
  · intro x hx
    have V := (Finset.mem_filter.mp hx).1
    refine (memNeighbors U _).2 ⟨reorder (p.order x) x,?_,rfl⟩
    rw [weightEq]
    exact (memFamily U x).1 V
  · intro x hx y hy eq
    have wx : p.guess (obs x)=x := (Finset.mem_filter.mp hx).2
    have wy : p.guess (obs y)=y := (Finset.mem_filter.mp hy).2
    exact wx.symm.trans ((congrArg p.guess eq).trans wy)

private theorem doubleCount {q m : ℕ} {I : Type} [Fintype I]
    (p : I → Plan q m) (S : Finset (Word (q+m))) :
    (∑ x ∈ S,wins p x) = ∑ i,hits (p i) S := by
  classical
  simpa only [wins,hits,Finset.card_filter] using
    (Finset.sum_comm (s:=S) (t:=Finset.univ) (f:=fun x i => if result (p i) x=x then (1:ℕ) else 0))

private theorem upper {q m : ℕ} {I : Type} [Fintype I] (pos : 0<Fintype.card I)
    (K : Finset ℕ) (a b : ℕ) (p : I → Plan q m)
    (success : ∀ x ∈ family (q+m) K, a*Fintype.card I ≤ b*wins p x)
    (U : Finset ℕ) (inc : U ⊆ K) :
    a*(family (q+m) U).card ≤ b*(neighbors q m U).card := by
  classical
  have h : (∑ x ∈ family (q+m) U, a*Fintype.card I) ≤
      ∑ x ∈ family (q+m) U,b*wins p x :=
    Finset.sum_le_sum fun x hx => success x ((memFamily K _).2 (inc ((memFamily U _).1 hx)))
  have h' : (∑ i : I,hits (p i) (family (q+m) U)) ≤ ∑ _ : I,(neighbors q m U).card :=
    Finset.sum_le_sum fun i _ => hitsBound U (p i)
  rw [← Finset.mul_sum (family (q+m) U) (wins p) b,doubleCount] at h
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ] at h h'
  have hc := h.trans (Nat.mul_le_mul_left b h')
  apply Nat.le_of_mul_le_mul_left _ pos
  simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hc

private def possible {q m : ℕ} (k : ℕ) (r : Word q) : Prop :=
  ∃ x : Word (q+m), weight x=k ∧ reply x=r

private theorem transport {q m : ℕ} (K : Finset ℕ) (a b : ℕ)
    (caps : ∀ U ⊆ K, a*(family (q+m) U).card ≤ b*(neighbors q m U).card) :
    ∃ g : Fin b → Word q → Word (q+m), ∀ k ∈ K,
      a*(family (q+m) {k}).card ≤
        ∑ x ∈ family (q+m) {k}, wins (fun j => (⟨fun _ => Equiv.refl _,g j⟩ : Plan q m)) x := by
  classical
  let L := (family (q+m) K : Type) × Fin a
  let R := Word q × Fin b
  let key := fun z : L => weight z.1.1
  let t := fun z : L => (Finset.univ : Finset R).filter fun y => possible (m:=m) (key z) y.1
  have mem (z : L) (y : R) : y∈t z ↔ possible (m:=m) (key z) y.1 :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have Hall (S : Finset L) : S.card ≤ (S.biUnion t).card := by
    let U := S.image key
    have sub : U ⊆ K := by
      intro k hk
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hk
      exact (memFamily K _).1 z.1.2
    have cov : S.biUnion t = (neighbors q m U) ×ˢ (Finset.univ : Finset (Fin b)) := by
      ext y
      constructor
      · intro h
        obtain ⟨z,hz,hzy⟩ := Finset.mem_biUnion.mp h
        obtain ⟨x,hx,eq⟩ := (mem z y).1 hzy
        exact Finset.mem_product.mpr ⟨(memNeighbors U _).2 ⟨x,hx ▸ Finset.mem_image_of_mem key hz,eq⟩,Finset.mem_univ _⟩
      · intro h
        obtain ⟨x,hx,eq⟩ := (memNeighbors U _).1 (Finset.mem_product.mp h).1
        obtain ⟨z,hz,hk⟩ := Finset.mem_image.mp hx
        exact Finset.mem_biUnion.mpr ⟨z,hz,(mem z y).2 ⟨x,hk.symm,eq⟩⟩
    have cS : S.card ≤ (family (q+m) U).card*a := by
      suffices S.card ≤ ((family (q+m) U) ×ˢ (Finset.univ : Finset (Fin a))).card by
        simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fin] using this
      apply Finset.card_le_card_of_injOn (fun z : L => (z.1.1,z.2))
      · intro z hz
        exact Finset.mem_product.mpr ⟨(memFamily U _).2 (Finset.mem_image_of_mem key hz),Finset.mem_univ _⟩
      · intro z _ w _ eq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst eq))
          (congrArg (fun p : Word (q+m) × Fin a => p.2) eq)
    rw [cov,Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact cS.trans (by simpa only [Nat.mul_comm] using caps U sub)
  obtain ⟨f,inj,isEdge⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp Hall
  have gExists : ∀ y : R, ∃ x : Word (q+m),
      ∀ z : L, f z=y → weight x=key z ∧ reply x=y.1 := by
    intro y
    by_cases h : ∃ z, f z=y
    · obtain ⟨z,rfl⟩ := h
      obtain ⟨x,k,r⟩ := (mem z _).1 (isEdge z)
      exact ⟨x,fun z' eq => by rw [inj eq]; exact ⟨k,r⟩⟩
    · exact ⟨fun _ => false,fun z hz => (h ⟨z,hz⟩).elim⟩
  choose dec hdec using gExists
  let g := fun (j : Fin b) (r : Word q) => dec (r,j)
  refine ⟨g,?_⟩
  intro k hk
  let C := family (q+m) {k}
  let goals := (C ×ˢ (Finset.univ : Finset (Fin b))).filter fun z => g z.2 (reply z.1)=z.1
  have decode (z : L) : weight (dec (f z))=key z ∧ reply (dec (f z))=(f z).1 := hdec (f z) z rfl
  let src := fun z : (↥C) × Fin a =>
    (⟨⟨z.1.1,(memFamily K _).2 (by
      have h := (memFamily {k} _).1 z.1.2
      rw [Finset.mem_singleton] at h
      exact h ▸ hk)⟩,z.2⟩ : L)
  let f' := fun z : (↥C) × Fin a => f (src z)
  let lifted : (↥C) × Fin a → ↥goals := fun z => ⟨(dec (f' z),(f' z).2),by
    apply Finset.mem_filter.mpr
    have h := decode (src z)
    refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
    · apply (memFamily {k} _).2
      exact h.1.symm ▸ (memFamily {k} _).1 z.1.2
    · change dec (reply (dec (f' z)),(f' z).2)=dec (f' z)
      rw [h.2]
  ⟩
  have I : Function.Injective lifted := by
    intro x y h
    have W := congrArg (fun z : ↥goals => z.1.1) h
    have J := congrArg (fun z : ↥goals => z.1.2) h
    have E : f' x=f' y := Prod.ext ((decode (src x)).2.symm.trans
      ((congrArg reply W).trans (decode (src y)).2)) J
    have A := inj E
    exact Prod.ext (Subtype.ext (congrArg (fun z : L => z.1.1) A)) (congrArg (fun z : L => z.2) A)
  have c : C.card*a ≤ goals.card := by
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
      using Fintype.card_le_of_injective lifted I
  have eq : goals.card = ∑ x ∈ C,
      wins (fun j => (⟨fun _ => Equiv.refl _,g j⟩ : Plan q m)) x := by
    unfold goals
    rw [Finset.card_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    unfold wins
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    change (if g j (reply x)=x then (1:ℕ) else 0) = (if g j (reply x)=x then 1 else 0)
    by_cases h : g j (reply x)=x <;> simp [h]
  exact (Nat.mul_comm _ _).trans_le (c.trans_eq eq)

private theorem undo {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Word n) :
    reorder e (reorder e.symm x)=x := by funext i; simp [reorder]

private def fixed {q m : ℕ} (g : Word q → Word (q+m)) (e : Equiv.Perm (Fin (q+m))) :
    Plan q m := ⟨fun _ => e,fun r => reorder e.symm (g r)⟩

private theorem fixedWin {q m : ℕ} (g : Word q → Word (q+m))
    (e : Equiv.Perm (Fin (q+m))) (x : Word (q+m)) :
    result (fixed g e) x=x ↔ g (reply (reorder e x))=reorder e x := by
  change reorder e.symm (g (reply (reorder e x)))=x ↔ _
  exact ⟨fun h => (undo e _).symm.trans (congrArg (reorder e) h),
    fun h => (congrArg (reorder e.symm) h).trans (undo e.symm _)⟩

private theorem fixedHit {q m : ℕ} (K : Finset ℕ) (g : Word q → Word (q+m))
    (e : Equiv.Perm (Fin (q+m))) :
    hits (fixed g e) (family (q+m) K) =
      hits ⟨fun _ => Equiv.refl _,g⟩ (family (q+m) K) := by
  classical
  unfold hits
  symm
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn (reorder e.symm)
    · intro x hx
      obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨(memFamily K _).2 ((weightEq _ _).symm ▸ (memFamily K _).1 hm),?_⟩
      apply (fixedWin _ _ _).2
      rw [undo e x]
      exact hw
    · intro x _ y _ h
      exact (undo e x).symm.trans ((congrArg (reorder e) h).trans (undo e y))
  · apply Finset.card_le_card_of_injOn (reorder e)
    · intro x hx
      obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(memFamily K _).2 ((weightEq _ _).symm ▸ (memFamily K _).1 hm),
        (fixedWin g e x).1 hw⟩
    · intro x _ y _ h
      exact (undo e.symm x).symm.trans ((congrArg (reorder e.symm) h).trans (undo e.symm y))

private theorem symmetrize {q m b : ℕ} (g : Fin b → Word q → Word (q+m)) (a : ℕ)
    (K : Finset ℕ) (gain : ∀ k∈K, a*(family (q+m) {k}).card ≤
      ∑ x∈family (q+m) {k},wins (fun j => (⟨fun _ => Equiv.refl _,g j⟩ : Plan q m)) x) :
    ∀ x∈family (q+m) K, a*Fintype.card (Fin b × Equiv.Perm (Fin (q+m))) ≤
      b*wins (fun j : Fin b × Equiv.Perm (Fin (q+m)) => fixed (g j.1) j.2) x := by
  classical
  let E := Equiv.Perm (Fin (q+m))
  let P : Fin b × E → Plan q m := fun j => fixed (g j.1) j.2
  let I : Fin b → Plan q m := fun j => ⟨fun _ => Equiv.refl _,g j⟩
  have unif (e : E) (x : Word (q+m)) : wins P (reorder e x)=wins P x := by
    simp only [wins,Finset.card_filter,Fintype.sum_prod_type,P,fixedWin]
    apply Finset.sum_congr rfl
    intro j _
    exact Equiv.sum_comp (Equiv.mulLeft e) (fun s => if g j (reply (reorder s x))=reorder s x then (1:ℕ) else 0)
  intro x hx
  let k := weight x
  let C := family (q+m) {k}
  have eq (y : Word (q+m)) (hy : y∈C) : wins P y=wins P x := by
    obtain ⟨e,rfl⟩ := sameWeight x y (Finset.mem_singleton.mp ((memFamily {k} _).1 hy)).symm
    exact unif e x
  have tot : C.card*wins P x=Fintype.card E*(∑ y∈C,wins I y) := by
    calc
      _ = ∑ y∈C,wins P y := by
        simp only [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      _ = ∑ j : Fin b,∑ _ : E,hits (I j) C := by
        rw [doubleCount,Fintype.sum_prod_type]
        simp only [P,I,C,fixedHit]
      _ = _ := by
        rw [doubleCount,Finset.mul_sum]
        simp [Finset.sum_const,nsmul_eq_mul]
  have G := Nat.mul_le_mul_left (Fintype.card E) (gain k ((memFamily K _).1 hx))
  change Fintype.card E*(a*C.card) ≤ Fintype.card E*(∑ y∈C,wins I y) at G
  rw [← tot] at G
  rw [Fintype.card_prod,Fintype.card_fin]
  have pos : 0<C.card := Finset.card_pos.mpr ⟨x,(memFamily {k} _).2 (Finset.mem_singleton_self _)⟩
  have u : a*Fintype.card E ≤ wins P x := Nat.le_of_mul_le_mul_left
    (by simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using G) pos
  simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_le_mul_left b u

end HardBudget

theorem solution {q m : ℕ} (K : Finset ℕ) (a b : ℕ) (hb : 0<b) :
    ((∀ U ⊆ K, a*(family (q+m) U).card ≤ b*(neighbors q m U).card) →
      0<Fintype.card (Fin b × Equiv.Perm (Fin (q+m))) ∧
      ∃ plans : Fin b × Equiv.Perm (Fin (q+m)) → Plan q m,
        (∀ j x y,(plans j).order x=(plans j).order y) ∧
        ∀ x∈family (q+m) K, a*Fintype.card (Fin b × Equiv.Perm (Fin (q+m))) ≤ b*wins plans x)
    ∧ (∀ (I : Type) [Fintype I], 0<Fintype.card I → ∀ plans : I → Plan q m,
      (∀ x∈family (q+m) K, a*Fintype.card I ≤ b*wins plans x) →
      ∀ U ⊆ K, a*(family (q+m) U).card ≤ b*(neighbors q m U).card) := by
  constructor
  · intro hc
    refine ⟨?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_pos hb Fintype.card_pos
    · obtain ⟨g,hg⟩ := transport K a b hc
      exact ⟨fun j => fixed (g j.1) j.2,fun _ _ _ => rfl,symmetrize g a K hg⟩
  · intro I inst hd plans H U hU
    exact upper hd K a b plans H U hU
