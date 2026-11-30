-- Prove2me | solution 1 for affine_cnf_clause_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:21:41.313344+00:00
-- url     : https://prove2.me/submissions/8ff77d76-4c93-4520-bb4f-d05a7a3871c2

import Definitions.hex_af.hex_a5.Def_B66P0608
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open AffineClauseCount
private theorem width {I : Type} [Fintype I] [DecidableEq I] {r : ℕ} (A : (I → K) →ₗ[K] V r) (b : V r) (c : Clause I)
    (disj : ∀ x, rejects c x → A x ≠ b) (d : ℕ) (dist : ∀ L : V r →ₗ[K] K, L ≠ 0 → d≤rowWeight A L) : d≤c.scope.card := by
  classical
  let free : Submodule K (I → K) :=
    { carrier := {x | ∀ i∈c.scope,x i=0}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
      smul_mem' := by intro t x hx i hi; simp [hx i hi] }
  have no : b-A c.falsifying ∉ free.map A := by
    rintro ⟨x,hx,eq⟩; apply disj (x+c.falsifying) (fun i hi => by simp [show x i=0 from hx i hi]); rw [map_add,eq]; simp
  obtain ⟨L,hne,zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
  have ne : L≠0 := fun e => hne (by simp [e])
  apply (dist L ne).trans; apply Finset.card_le_card
  intro i hi; by_contra off
  have hfree : unit i∈free := by
    intro j hj; have ij : j≠i := fun eq => off (eq ▸ hj); simp [unit,Pi.single_eq_of_ne ij]
  have kill : L (A (unit i))∈(⊥ : Submodule K K) := by rw [←zero]; exact ⟨_,⟨_,hfree,rfl⟩,rfl⟩
  exact (Finset.mem_filter.mp hi).2 ((Submodule.mem_bot K).mp kill)
private noncomputable def fibProd {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (A : X →ₗ[K] Y) (sur : Function.Surjective A) (b : Y) : X ≃ Y × {x : X // A x=b} := by
  classical
  let s := Function.surjInv sur
  have sec (z : Y) : A (s z)=z := Function.rightInverse_surjInv sur z
  exact { toFun := fun x => (A x,⟨x-s (A x)+s b,by simp [map_sub,sec]⟩), invFun := fun z => z.2.1-s b+s z.1,
          left_inv := by intro; simp, right_inv := by rintro ⟨z,⟨x,hx⟩⟩; ext <;> simp [map_sub,sec,hx] <;> abel }
private noncomputable def badCube {I : Type} [DecidableEq I] (c : Clause I) :
    {x : I → K // rejects c x} ≃ ({i : I // i∉c.scope} → K) where
  toFun x := fun i => x.1 i.1
  invFun f := ⟨fun i => if h : i∈c.scope then c.falsifying i else f ⟨i,h⟩, fun i hi => dif_pos hi⟩
  left_inv x := by ext i; by_cases hi : i∈c.scope <;> simp [hi,x.2 i]
  right_inv f := by ext i; simp [i.2]
private theorem countCNF {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {r : ℕ} (A : (I → K) →ₗ[K] V r)
    (sur : Function.Surjective A) (b : V r) (C : J → Clause I) (rep : exactCNF A b C)
    (d : ℕ) (dist : ∀ L : V r →ₗ[K] K, L ≠ 0 → d≤rowWeight A L) :
    (∀ j, d≤(C j).scope.card) ∧ 2^d*(2^r-1)≤Fintype.card J*2^r := by
  classical
  have wide (j : J) := width A b (C j) (fun x hx eq => (rep x).1 eq j hx) d dist
  refine ⟨wide,?_⟩
  let boxes := fun j => Finset.univ.filter (rejects (C j))
  let good := Finset.univ.filter (fun x => A x=b); let bad := Finset.univ.filter (fun x => A x≠b)
  let N := 2^Fintype.card I; let R := 2^r; let D := 2^d; let m := Fintype.card J
  have sizeX : Fintype.card (I → K)=N := by simp [N,K,Fintype.card_fun,ZMod.card]
  have sizeY : Fintype.card (V r)=R := by simp [V,R,K,Fintype.card_fun,ZMod.card]
  have gcard : good.card=Fintype.card {x // A x=b} := by simp [good,Fintype.card_subtype]
  have all : N=R*good.card := by rw [←sizeX,Fintype.card_congr (fibProd A sur b),Fintype.card_prod,sizeY,gcard]
  have part : good.card+bad.card=N := by simpa [good,bad,←sizeX] using Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun x => A x=b)
  have box (j : J) : (boxes j).card*D≤N := by
    have eq : (boxes j).card=2^(Fintype.card I-(C j).scope.card) := by
      rw [show (boxes j).card=Fintype.card {x // rejects (C j) x} by simp [boxes,Fintype.card_subtype],Fintype.card_congr (badCube (C j)),Fintype.card_fun,ZMod.card,Fintype.card_subtype_compl]; simp
    rw [eq,←Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); have h := wide j; have u := (C j).scope.card_le_univ; omega
  have incl : bad⊆Finset.univ.biUnion boxes := by
    intro x hx; have h := mt (rep x).2 (Finset.mem_filter.mp hx).2; push_neg at h; obtain ⟨j,hj⟩ := h; exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have covered : bad.card*D≤m*N := calc
    _ ≤ (∑ j,(boxes j).card)*D := Nat.mul_le_mul_right _ ((Finset.card_le_card incl).trans Finset.card_biUnion_le)
    _ = ∑ j,(boxes j).card*D := Finset.sum_mul ..
    _ ≤ ∑ _ : J,N := Finset.sum_le_sum (fun j _ => box j)
    _ = _ := by simp [m]
  have gpos : 0<good.card := Finset.card_pos.mpr (by obtain ⟨x,hx⟩ := sur b; exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)
  have Rpos : 0<R := Nat.two_pow_pos _
  have diff : bad.card=(R-1)*good.card := by have h := Nat.sub_add_cancel (show 1≤R from Rpos); nlinarith [congrArg (fun z : ℕ => z*good.card) h]
  change D*(R-1)≤m*R; refine Nat.le_of_mul_le_mul_right ?_ gpos
  rw [diff,all] at covered; simpa [mul_assoc,mul_left_comm,mul_comm] using covered
private theorem simplexData (r : ℕ) (hr : 0<r) :
    Fintype.card (NZ r)=2^r-1 ∧ Function.Surjective (simplex r) ∧ ∀ L : V r →ₗ[K] K, L≠0 → rowWeight (simplex r) L=2^(r-1) := by
  classical
  have sz : Fintype.card (V r)=2^r := by simp [V,K,Fintype.card_fun,ZMod.card]
  have col (v : NZ r) : simplex r (unit v)=v.1 := by simp [simplex,unit,Pi.single_apply,ite_smul]
  refine ⟨?_,?_,?_⟩
  · unfold NZ; rw [Fintype.card_subtype_compl,sz]; simp
  · intro y; by_cases hy : y=0
    · exact ⟨0,by simp [hy]⟩
    · exact ⟨unit (⟨y,hy⟩ : NZ r),col _⟩
  · intro L ne
    have bin : ∀ z : K, z=0 ∨ z=1 := by decide
    obtain ⟨z,hz⟩ : ∃ z,L z≠0 := by by_contra! h; exact ne (LinearMap.ext fun x => h x)
    have sur : Function.Surjective L := by
      intro k; rcases bin k with e|e
      · exact ⟨0,by simp [e]⟩
      · exact ⟨z,((bin (L z)).resolve_left hz).trans e.symm⟩
    let S := {v : NZ r // L v.1≠0}
    have eq : S ≃ {v : V r // L v=1} := {
      toFun := fun v => ⟨v.1.1,(bin _).resolve_left v.2⟩, invFun := fun v => ⟨⟨v.1,fun hz => by have h := v.2; simp [hz] at h⟩,by rw [v.2]; decide⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have c : rowWeight (simplex r) L=Fintype.card {v : V r // L v=1} := by rw [←Fintype.card_congr eq]; simp [S,rowWeight,col,Fintype.card_subtype]
    have p : 2^r=2*Fintype.card {v : V r // L v=1} := by rw [←sz,Fintype.card_congr (fibProd L sur 1),Fintype.card_prod,ZMod.card]
    have e : 2^r=2^(r-1)*2 := by conv_lhs => rw [show r=(r-1)+1 by omega,Nat.pow_succ]
    rw [c]; omega
theorem solution {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (r : ℕ) (hr : 0<r)
    (A : (I → AffineClauseCount.K) →ₗ[AffineClauseCount.K] AffineClauseCount.V r) (sur : Function.Surjective A)
    (b : AffineClauseCount.V r) (C : J → AffineClauseCount.Clause I) (rep : AffineClauseCount.exactCNF A b C)
    (d : ℕ) (dist : ∀ L : AffineClauseCount.V r →ₗ[AffineClauseCount.K] AffineClauseCount.K, L ≠ 0 → d≤AffineClauseCount.rowWeight A L) :
    ((∀ j, d≤(C j).scope.card) ∧ 2^d*(2^r-1)≤Fintype.card J*2^r) ∧
    (Fintype.card (AffineClauseCount.NZ r)=2^r-1 ∧ Function.Surjective (AffineClauseCount.simplex r) ∧
     (∀ L : AffineClauseCount.V r →ₗ[AffineClauseCount.K] AffineClauseCount.K, L≠0 → AffineClauseCount.rowWeight (AffineClauseCount.simplex r) L=2^(r-1)) ∧
     ∀ (C' : J → AffineClauseCount.Clause (AffineClauseCount.NZ r)), AffineClauseCount.exactCNF (AffineClauseCount.simplex r) b C' →
       2^(2^(r-1))*(2^r-1)≤Fintype.card J*2^r) := by
  obtain ⟨sz,s,row⟩ := simplexData r hr
  exact ⟨countCNF A sur b C rep d dist,sz,s,row,fun C' h => (countCNF _ s b C' h _ (fun L ne => (row L ne).ge)).2⟩
