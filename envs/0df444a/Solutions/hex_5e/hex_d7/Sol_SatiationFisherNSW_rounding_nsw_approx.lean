-- Prove2me | solution 1 for SatiationFisherNSW.rounding_nsw_approx
-- status  : ACCEPTED   (disprove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:25:38.347336+00:00
-- url     : https://prove2.me/submissions/70aec4c7-1acd-4177-9e2a-55214c661ae9

import Mathlib
import Definitions.hex_ad.hex_bd.Def_SatiationFisherNSW_NSWInstance
import Definitions.hex_96.hex_45.Def_SatiationFisherNSW_RoundingRun
open scoped Classical

open SatiationFisherNSW
noncomputable section
namespace TwoBuyers
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u v

abbrev B := ULift.{u} (Fin 2)
abbrev G := ULift.{v} (Fin 3)
def a : B := ⟨0⟩
def b : B := ⟨1⟩
def s : G := ⟨0⟩
def t : G := ⟨1⟩
def r : G := ⟨2⟩

lemma byB (P : B.{u} → Prop) : (∀ i, P i) ↔ P a ∧ P b := by
  constructor
  · exact fun h => ⟨h _,h _⟩
  · rintro ⟨ha,hb⟩ ⟨i⟩
    fin_cases i
    · exact ha
    · exact hb

lemma byG (P : G.{v} → Prop) : (∀ j, P j) ↔ P s ∧ P t ∧ P r := by
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  · rintro ⟨hs,ht,hr⟩ ⟨j⟩
    fin_cases j
    · exact hs
    · exact ht
    · exact hr

lemma allB : (Finset.univ : Finset B.{u}) = {a,b} := by
  ext ⟨i⟩; fin_cases i <;> decide
lemma allG : (Finset.univ : Finset G.{v}) = {s,t,r} := by
  ext ⟨j⟩; fin_cases j <;> decide

def I : NSWInstance B.{u} G.{v} where
  v i j := if j = s then 1 else if i = a then (if j = t then 9/10 else 0)
    else if j = r then 1/10 else 0
  c _ := 1
  v_nonneg := by intros; split_ifs <;> norm_num
  c_pos := by intros; norm_num

def x (i : B.{u}) (j : G.{v}) : ℝ :=
  if j = s then (if i = a then 1/10 else 9/10)
  else if i = a then (if j = t then 1 else 0)
  else if j = r then 1 else 0

def p (j : G.{v}) : ℝ := if j = s then 1 else if j = t then 9/10 else 1/10

def R : RoundingRun B.{u} G.{v} where
  parentAgent j := if j = r then some b else some a
  parentGood i := if i = a then none else some s
  largestChild j := if j = s then some b else none
  pick i := if i = a then some s else none

def alt (j : G.{v}) : Option B.{u} := if j = t then some a else some b

@[local simp] lemma f20 : (2 : Fin 3) ≠ 0 := by decide
@[local simp] lemma f02 : (0 : Fin 3) ≠ 2 := by decide
@[local simp] lemma f12 : (1 : Fin 3) ≠ 2 := by decide
@[local simp] lemma f21 : (2 : Fin 3) ≠ 1 := by decide
lemma sumG (f : G.{v} → ℝ) : ∑ j, f j = f s + (f t + f r) := by
  rw [allG,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
lemma sumB (f : B.{u} → ℝ) : ∑ i, f i = f a + f b := by
  rw [allB,Finset.sum_insert (by decide),Finset.sum_singleton]
lemma prodB (f : B.{u} → ℝ) : ∏ i, f i = f a * f b := by
  rw [allB,Finset.prod_insert (by decide),Finset.prod_singleton]

lemma equ : I.{u,v}.market.IsEquilibrium x p := by
  have max_util (i : B.{u}) (z : G.{v} → ℝ) :
      I.market.utility i z ≤ I.market.utility i (x i) := by
    apply (min_le_left _ _).trans
    change I.{u,v}.c i ≤ I.{u,v}.market.utility i (x i)
    obtain ⟨i⟩ := i
    fin_cases i <;> norm_num [Fin.forall_fin_succ,FisherMarket.utility, NSWInstance.market, I,x,sumG,s,t,r,a,b]
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [Fin.forall_fin_succ,byG,p,s,t,r]
  · norm_num [Fin.forall_fin_succ,byG,sumB,FisherMarket.modestSupply,NSWInstance.market,x,p,a,b,s,t,r]
  · intro i
    refine ⟨⟨?_,?_,fun z _ _ => max_util i z⟩,?_,?_⟩
    · obtain ⟨i⟩ := i
      fin_cases i <;> norm_num [Fin.forall_fin_succ,byG,x,a,b,s,t,r]
    · obtain ⟨i⟩ := i
      fin_cases i <;> norm_num [Fin.forall_fin_succ,sumG,x,p,NSWInstance.market,a,b,s,t,r]
    · obtain ⟨i⟩ := i
      fin_cases i <;> norm_num [Fin.forall_fin_succ,FisherMarket.IsThrifty,FisherMarket.IsMBB,byG,x,p,NSWInstance.market,I,a,b,s,t,r]
    · obtain ⟨i⟩ := i
      fin_cases i <;> norm_num [Fin.forall_fin_succ,FisherMarket.IsModest,sumG,x,NSWInstance.market,I,a,b,s,t,r]
  · norm_num [Fin.forall_fin_succ,byG,sumB,FisherMarket.modestSupply,NSWInstance.market,x,p,a,b,s,t,r]

lemma ks : R.{u,v}.keptChild I.market x p s = some b := by
  have hd : RoundingRun.KeepCond I.{u,v}.market x p b s := by
    rw [RoundingRun.KeepCond,show p s = 1 by simp [p],if_neg one_ne_zero]
    have h : I.{u,v}.market.activeBudget p b ≤ 1 := min_le_left _ _
    linarith
  rw [RoundingRun.keptChild,show R.{u,v}.largestChild s = some b by simp [R]]
  simp [hd]
lemma kt : R.{u,v}.keptChild I.market x p t = none := by
  rw [RoundingRun.keptChild,show R.{u,v}.largestChild t = none by simp [R,t,s]]
lemma kr : R.{u,v}.keptChild I.market x p r = none := by
  rw [RoundingRun.keptChild,show R.{u,v}.largestChild r = none by simp [R,r,s]]

def rank : B.{u} ⊕ G.{v} → ℕ
  | .inl i => if i = a then 0 else 2
  | .inr j => if j = r then 3 else 1

lemma valid : R.{u,v}.IsValid I.market x p := by
  refine ⟨?_,?_,?_,⟨rank,?_,?_⟩,?_,?_,?_,?_⟩
  · norm_num [Fin.forall_fin_succ,x,R,a,b,s,t,r]
  · norm_num [Fin.forall_fin_succ,R,a,b,s,t,r]; decide
  · intro j _
    simp [R]
    split <;> simp
  · norm_num [Fin.forall_fin_succ,R,rank,a,b,s,t,r]
  · norm_num [Fin.forall_fin_succ,R,rank,a,b,s,t,r]; decide
  · norm_num [Fin.forall_fin_succ,x,R,a,b,s,t,r]; decide
  · norm_num [Fin.forall_fin_succ,R,a,b,s,t,r]; decide
  · simp only [byB, byG, RoundingRun.IsRemainingChild, ks, kt, kr]
    norm_num [R,a,b,s,t,r]; decide
  · simp only [byB, byG, RoundingRun.IsRemainingChild, ks, kt, kr]
    norm_num [R,a,b,s,t,r]; decide

lemma out : R.{u,v}.output I.market x p = fun j => if j = r then some b else some a := by
  have ha : R.{u,v}.OnPath I.market x p a :=
    RoundingRun.OnPath.root _ (by intro j hj; simp [R] at hj)
  have hp : R.{u,v}.pick a = some s := by simp [R]
  funext j
  revert j
  rw [byG]
  simp only [RoundingRun.output,ks,kt,kr,
    show R.{u,v}.parentAgent s = some a by simp [R,s,r],
    show R.{u,v}.parentAgent t = some a by simp [R,t,r],
    show R.{u,v}.parentAgent r = some b by simp [R],ha,hp]
  simp [s,t,r]

lemma opt : (∏ i, I.{u,v}.val i alt) = 9/10 := by
  rw [prodB]
  unfold NSWInstance.val
  simp only [Finset.sum_filter,sumG]
  norm_num [I,alt,a,b,s,t,r]

lemma low : (∏ i, I.{u,v}.val i (R.output I.market x p)) = 1/10 := by
  rw [prodB,out]
  unfold NSWInstance.val
  simp only [Finset.sum_filter,sumG]
  norm_num [I,a,b,s,t,r]

end TwoBuyers
open TwoBuyers

universe u v
set_option linter.unusedVariables false in
theorem TwoBuyers.fails : ¬ (∀ {B : Type u} {G : Type v} [Fintype B] [Fintype G] (I : NSWInstance B G)
    (x : B → G → ℝ) (p : G → ℝ) (hEq : I.market.IsEquilibrium x p)
    (R : RoundingRun B G) (hR : R.IsValid I.market x p) (S : G → Option B),
    ∏ i, I.val i S ≤
        (2 * Real.exp (1 / (2 * Real.exp 1))) ^ Fintype.card B *
          ∏ i, I.val i (R.output I.market x p) ∧
      2 * Real.exp (1 / (2 * Real.exp 1)) < 2404 / 1000) := by
  intro h
  obtain ⟨hp,hc⟩ := h I.{u,v} x p equ R valid alt
  have hb : Fintype.card B.{u} = 2 := by simp [B]
  rw [hb,opt,low] at hp
  have he := Real.exp_pos (1 / (2 * Real.exp 1))
  nlinarith

/- Specialize the universe-polymorphic disproof to the small finite types used by the verification check. -/
set_option linter.unusedVariables false in
theorem solution : ¬ (∀ {B : Type} {G : Type} [Fintype B] [Fintype G] (I : NSWInstance B G)
    (x : B → G → ℝ) (p : G → ℝ) (hEq : I.market.IsEquilibrium x p)
    (R : RoundingRun B G) (hR : R.IsValid I.market x p) (S : G → Option B),
    ∏ i, I.val i S ≤
        (2 * Real.exp (1 / (2 * Real.exp 1))) ^ Fintype.card B *
          ∏ i, I.val i (R.output I.market x p) ∧
      2 * Real.exp (1 / (2 * Real.exp 1)) < 2404 / 1000) := TwoBuyers.fails.{0,0}
