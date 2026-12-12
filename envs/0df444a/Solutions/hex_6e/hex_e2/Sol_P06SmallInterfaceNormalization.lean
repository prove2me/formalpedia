-- Prove2me | solution 1 for P06SmallInterfaceNormalization
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:44:38.988775+00:00
-- url     : https://prove2.me/submissions/3fb804fd-5fe0-4143-92eb-4cba159d57f0

import Definitions.hex_c6.hex_82.Def_P06BooleanInterface
import Mathlib.Tactic.Ring

noncomputable section
namespace P06BooleanInterface
open MvPolynomial
variable {k : Nat}

theorem twice (p : Poly) : p+p = 0 := by
  have h := congrArg (C (σ := Nat)) (show (1 : ZMod 2) + 1 = 0 by decide)
  rw [map_add,map_one,map_zero,one_add_one_eq_two] at h
  rw [← two_mul,h,zero_mul]

theorem flip (i : Nat) (b : Bool) : lit i (!b) = 1 + lit i b := by
  cases b <;> simp [lit,← add_assoc,twice]

theorem complem (i : Nat) (b : Bool) : lit i b * lit i (!b) = X i ^ 2 + X i := by
  cases b <;> simp [lit] <;> ring

theorem partition (k : Nat) : (∑ α : Bits k, cube α) = 1 := by
  have h (i : Fin k) : ∑ b : Bool, lit i.val b = 1 := by
    rw [Fintype.sum_bool]; simp [lit,add_comm (X i.val : Poly) _,add_assoc,twice]
  unfold cube
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) => lit i.val b)]
  exact Finset.prod_eq_one fun i _ => h i

theorem interpolates (A : Table k) (u : Nat) (α : Bits k) :
    eval (point α) (interp A u) = if A α u then 1 else 0 := by
  classical
  have diag : eval (point α) (cube α) = 1 := by
    rw [cube,map_prod]
    apply Finset.prod_eq_one
    intro i _
    cases h : α i <;> simp [lit,point,i.isLt,h]
  rw [interp,map_sum,Finset.sum_eq_single_of_mem α (Finset.mem_univ _)]
  · rw [map_mul,diag,one_mul]; split <;> simp
  · intro β _ hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    rw [map_mul,cube,map_prod,Finset.prod_eq_zero (Finset.mem_univ i),zero_mul]
    cases hb : β i <;> cases ha : α i <;> simp [lit,point,i.isLt,ha] <;> simp [ha,hb] at hi
    decide

theorem multilinear (A : Table k) (u j : Nat) :
    degreeOf j (interp A u) ≤ if j < k then 1 else 0 := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro α _
  apply (degreeOf_mul_le _ _ _).trans
  have hz : degreeOf j (if A α u then (1 : Poly) else 0) = 0 := by split <;> simp
  rw [hz,add_zero]
  apply (degreeOf_prod_le _ _ _).trans
  calc
    _ ≤ ∑ i : Fin k, if j = i.val then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      unfold lit
      split
      · exact (degreeOf_X _ _).le
      · apply (degreeOf_add_le _ _ _).trans
        simp [degreeOf_X]
    _ ≤ _ := by
      by_cases hj : j < k
      · let t : Fin k := ⟨j,hj⟩
        rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
        · simp [hj,t]
        · intro b _ hb
          exact if_neg (fun he => hb (Fin.ext he.symm))
      · apply le_of_eq
        rw [if_neg hj]
        apply Finset.sum_eq_zero
        intro i _
        exact if_neg (by have := i.isLt; omega)

def target (A : Table k) (u : Nat) (α : Bits k) := cube α * lit u (!(A α u))

theorem collect (A : Table k) (u : Nat) :
    (∑ α, target A u α) = X u + interp A u := by
  have h (α : Bits k) : target A u α =
      cube α * X u + cube α * (if A α u then 1 else 0) := by
    unfold target
    cases A α u <;> simp [lit,mul_add,add_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,partition,one_mul,interp]

end P06BooleanInterface
end

noncomputable section
namespace P06BooleanInterface
open MvPolynomial
variable {k d D L c w u : Nat} {M N F : Store} {p : Poly} {A : Table k}

def Extends (M N : Store) := ∀ p D, M p D → N p D

theorem Build.extendsBase (h : Build F M c) : Extends F M := by
  induction h with
  | start => exact fun _ _ h => h
  | record _ _ ih => exact fun p D h => .inl (ih p D h)

theorem Step.weaken (s : Step M p D c) (h : Extends M N) : Step N p D c := by
  induction s with
  | zero => exact .zero
  | read hp => exact .read (h _ _ hp)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale i b _ ih => exact .scale i b ih
  | bound _ hd hc ih => exact ih.bound hd hc

theorem batch (b : Build F M c) (x : Bits k → Poly) (h : ∀ α, Step M (x α) D w)
    (T : Finset (Bits k)) : ∃ N, Build F N (c+T.card*w) ∧ Extends M N ∧ ∀ α ∈ T, N (x α) D := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨M,by simpa using b,fun _ _ hh => hh,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨N,hb,he,ht⟩ := ih
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,← Nat.add_assoc]
    refine ⟨_,hb.record ((h i).weaken he),fun p e hp => .inl (he p e hp),?_⟩
    intro α hα
    rcases Finset.mem_insert.mp hα with hα|hα
    · exact .inr ⟨congrArg x hα,rfl⟩
    · exact .inl (ht _ hα)

theorem sumCached (x : Bits k → Poly) (h : ∀ α, M (x α) D) (T : Finset (Bits k)) :
    Step M (∑ α ∈ T, x α) D T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.card_empty]; exact Step.zero.bound (by omega) le_rfl
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact ((Step.read (h i)).add ih).bound (by omega) (by omega)

theorem cubeScale (α : Bits k) (T : Finset (Fin k)) (hp : M p D) :
    Step M ((∏ i ∈ T, lit i.val (α i))*p) (D+T.card) (2*T.card) := by
  induction T using Finset.induction_on with
  | empty => simpa using Step.read hp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,mul_assoc]
    exact (Step.scale i.val (α i) ih).bound (by omega) (by omega)

theorem inputStep (d L : Nat) (h : Nat → Nat) (i : Fin k)
    (truth : ∀ α, A α i.val = α i) (avail : M (X i.val ^ 2 + X i.val) L) (α : Bits k) :
    Step M (target A i.val α) (cap k L d (h i.val)) (2*k+3*d+3) := by
  let T := (Finset.univ : Finset (Fin k)).erase i
  have ht : T.card ≤ k := by simpa using Finset.card_le_univ T
  have eq : target A i.val α = (∏ j ∈ T, lit j.val (α j)) * (X i.val ^ 2 + X i.val) := by
    rw [target,truth,cube,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_comm (lit i.val (α i)),
        mul_assoc,complem]
  rw [eq]
  exact (cubeScale α T avail).bound (by unfold cap; omega) (by omega)

theorem correctInputs (A : Table k) (α : Bits k) (vs : List Nat)
    (hw : ∀ v ∈ vs, Step M (target A v α) D 0) :
    Step M (cube α * (1+matchInputs vs (A α))) (D+vs.length) (3*vs.length) := by
  induction vs with
  | nil =>
    simp only [matchInputs,List.map_nil,List.prod_nil,twice,mul_zero,List.length_nil]
    exact Step.zero.bound (by omega) (by omega)
  | cons v vs ih =>
    have h1 := hw v (by simp)
    have h2 := ih (fun i hi => hw i (by simp [hi]))
    have he : cube α * (1+matchInputs (v::vs) (A α)) =
        target A v α + lit v (A α v) * (cube α * (1+matchInputs vs (A α))) := by
      rw [target,flip]
      change cube α * (1+lit v (A α v)*matchInputs vs (A α)) = _
      have hx (a b c : Poly) : a*(1+b*c) = a*(1+b)+b*(a*(1+c)) := by
        calc
          _ = a*(1+b)+b*(a*(1+c)) - (a*b+a*b) := by ring
          _ = _ := by rw [twice,sub_zero]
      exact hx _ _ _
    rw [he,List.length_cons]
    exact (h1.add (.scale v (A α v) h2)).bound (by omega) (by omega)

theorem gateStep (h : Nat → Nat) (vs : List Nat) (f : List Bool → Bool)
    (hs : vs.length ≤ d) (hu : 0 < h u) (hh : ∀ v ∈ vs, h v < h u)
    (truth : ∀ α, A α u = f (vs.map (A α)))
    (avail : ∀ s, M (lit u (!(f (vs.map s))) * matchInputs vs s) 1)
    (old : ∀ v ∈ vs, ∀ α, M (target A v α) (cap k L d (h v))) (α : Bits k) :
    Step M (target A u α) (cap k L d (h u)) (2*k+3*d+3) := by
  let B := cap k L d (h u - 1)
  have hd : cap k L d (h u) = B+(d+1) := by
    unfold B cap
    rw [Nat.add_assoc (L+k+1) _ (d+1),← Nat.mul_succ,show (h u-1).succ = h u by omega]
  have hw : ∀ v ∈ vs, Step M (target A v α) B 0 := by
    intro v hv
    apply (Step.read (old v hv α)).bound _ le_rfl
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (d+1) (by have := hh v hv; omega : h v ≤ h u-1)) _
  have h₁ := cubeScale α Finset.univ (avail (A α))
  rw [Finset.card_univ,Fintype.card_fin,← truth α] at h₁
  have h₂ := Step.scale u (!(A α u)) (correctInputs A α vs hw)
  have eq : target A u α = cube α * (lit u (!(A α u))*matchInputs vs (A α)) +
      lit u (!(A α u)) * (cube α * (1+matchInputs vs (A α))) := by
    have hx (a b c : Poly) : a*b = a*(b*c)+b*(a*(1+c)) := by
      calc
        _ = a*(b*c)+b*(a*(1+c)) - (a*b*c+a*b*c) := by ring
        _ = _ := by rw [twice,sub_zero]
    exact hx _ _ _
  rw [eq,hd]
  exact (h₁.add h₂).bound (by unfold B cap; omega) (by omega)
end P06BooleanInterface
end

noncomputable section
namespace P06BooleanInterface
open MvPolynomial
variable {k d L : Nat} {A : Table k} {h : Nat → Nat} {C : List (Row k)} {S : Store}

def Cached (A : Table k) (h : Nat → Nat) (d L : Nat) (C : List (Row k)) (M : Store) :=
  ∀ u ∈ C.map out, ∀ α, M (target A u α) (cap k L d (h u))

theorem extend {M : Store} (r : Row k)
    (b : Build S M (C.length * (2^k * (2*k+3*d+3)))) (hc : Cached A h d L C M)
    (hr : ∀ α, Step M (target A (out r) α) (cap k L d (h (out r))) (2*k+3*d+3)) :
    ∃ N, Build S N ((r::C).length * (2^k * (2*k+3*d+3))) ∧ Cached A h d L (r::C) N := by
  obtain ⟨N,bn,he,hn⟩ := batch b (target A (out r)) hr Finset.univ
  have hc2 : (Finset.univ : Finset (Bits k)).card = 2^k := by simp [Bits]
  rw [hc2] at bn
  rw [List.length_cons,Nat.succ_mul]
  refine ⟨N,bn,?_⟩
  intro u hu α
  rw [List.map_cons,List.mem_cons] at hu
  rcases hu with rfl|hu
  · exact hn _ (Finset.mem_univ _)
  · exact he _ _ (hc u hu α)

theorem compile (program : List (Row k)) (L : Nat) (hv : Valid A h d C)
    (sub : ∀ g ∈ C, g ∈ program) :
    ∃ M, Build (Sources program L) M (C.length * (2^k * (2*k+3*d+3))) ∧ Cached A h d L C M := by
  induction hv with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨_,.start,by simp [Cached]⟩
  | @input C i _ ht ih =>
    obtain ⟨M,hb,hc⟩ := ih (fun g hg => sub _ (List.mem_cons_of_mem _ hg))
    have hi := hb.extendsBase _ _ (Sources.bool i (sub _ List.mem_cons_self))
    exact extend (.input i) hb hc (inputStep d L h i ht hi)
  | @gate C u vs f _ hl hu hh ht ih =>
    obtain ⟨M,hb,hc⟩ := ih (fun g hg => sub _ (List.mem_cons_of_mem _ hg))
    apply extend (.gate u vs f) hb hc
    exact gateStep h vs f hl hu (fun v hv => (hh v hv).2) ht
      (fun s => hb.extendsBase _ _ (Sources.clause u vs f s (sub _ List.mem_cons_self)))
      (fun v hv => hc v (hh v hv).1)

theorem complete (hv : Valid A h d C) : Normalizes A h d L C := by
  obtain ⟨M,hb,hc⟩ := compile C L hv (fun _ hh => hh)
  refine ⟨M,hb,?_⟩
  intro u hu
  have hsum := sumCached (target A u) (hc u hu) Finset.univ
  rw [collect,show (Finset.univ : Finset (Bits k)).card = 2^k by simp [Bits]] at hsum
  exact ⟨hsum,multilinear A u,interpolates A u⟩
end P06BooleanInterface
end

theorem solution : ∀ (k d L : Nat) (A : P06BooleanInterface.Table k) (h : Nat → Nat)
    (C : List (P06BooleanInterface.Row k)), 1 ≤ L → P06BooleanInterface.Valid A h d C →
    P06BooleanInterface.Normalizes A h d L C := by
  intro k d L A h C _ hv
  exact P06BooleanInterface.complete hv
