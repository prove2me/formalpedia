-- Prove2me | solution 1 for FrictionAuction.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:46:19.189104+00:00
-- url     : https://prove2.me/submissions/421fc3dd-eb54-41db-befb-e93c4a8f9d85

import Theorems.hex_fa.hex_45.Thm_FrictionAuction_lemma_7_3
import Theorems.hex_b0.hex_6c.Thm_FrictionAuction_minimal_demand_base
import Theorems.hex_8f.hex_d7.Thm_DiscreteConvex_MConvexSets_mconvex_set_iff_base_polyhedron
import Theorems.hex_b7.hex_7b.Thm_SteinitzExchange_Duality_fenchel_min_max
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2
open FrictionAuction Finset
private def padded {V : Type} [Fintype V] (x : V → ℤ) : Option V → ℤ :=
  fun j => j.elim (-(∑ k, x k)) x
private def bare {V : Type} (x : Option V → ℤ) : V → ℤ := fun j => x (some j)
private lemma barePad {V : Type} [Fintype V] (x : V → ℤ) : bare (padded x) = x := rfl
private lemma padTotal {V : Type} [Fintype V] (x : V → ℤ) : ∑ j, padded x j = 0 := by
  rw [Fintype.sum_option]; simp [padded,Option.elim]
private def liftR {V : Type} [DecidableEq V] (R : Finset V → ℤ) (S : Finset (Option V)) : ℤ :=
  if none ∈ S then 0 else R S.eraseNone
private def goodR {V : Type} [DecidableEq V] (R : Finset V → ℤ) : Prop :=
  R ∅ = 0 ∧ Monotone R ∧ ∀ A B, R (A ∪ B) + R (A ∩ B) ≤ R A + R B

private lemma liftGood {V : Type} [DecidableEq V] (R : Finset V → ℤ) (h : goodR R) :
    (liftR R ∅ = 0) ∧ ∀ A B, liftR R (A ∪ B) + liftR R (A ∩ B) ≤ liftR R A + liftR R B := by
  classical
  refine ⟨by simp [liftR,h.1],?_⟩
  intro A B
  have hun : (A ∪ B).eraseNone = A.eraseNone ∪ B.eraseNone := by ext j; simp
  have hin : (A ∩ B).eraseNone = A.eraseNone ∩ B.eraseNone := by ext j; simp
  by_cases ha : none ∈ A <;> by_cases hb : none ∈ B <;> simp [liftR,ha,hb,hun,hin]
  · exact h.2.1 inter_subset_right
  · exact h.2.1 inter_subset_left
  · exact h.2.2 _ _

private lemma paddedPoly {V : Type} [Fintype V] [DecidableEq V] (R : Finset V → ℤ) (x : Option V → ℤ) :
    (bare x ∈ polymatroid R ∧ padded (bare x) = x) ↔
    (∀ A, setSum x A ≤ liftR R A) ∧ setSum x univ = 0 := by
  classical
  let emb : V ↪ Option V := Function.Embedding.some
  have sumE (S : Finset V) : setSum x (S.map emb) = setSum (bare x) S := by simp [setSum,bare,emb]
  have eN (S : Finset V) : none ∉ S.map emb := by simp [emb]
  have erase (S : Finset V) : (S.map emb).eraseNone = S := by ext; simp [emb]
  have mapErase (A : Finset (Option V)) (ha : none ∉ A) : A.eraseNone.map emb = A := by
    ext j; cases j <;> simp [emb,ha]
  constructor
  · rintro ⟨hx,H⟩
    have tot : setSum x univ = 0 := H ▸ padTotal (bare x)
    refine ⟨fun A => ?_,tot⟩
    by_cases ha : none ∈ A
    · rw [liftR,if_pos ha]
      have h := Finset.sum_sdiff (s₁ := A) (s₂ := univ) (f := x) (subset_univ _)
      have nn : 0 ≤ setSum x (univ \ A) := by
        apply sum_nonneg
        intro j hj
        cases j with
        | none => exact ((mem_sdiff.mp hj).2 ha).elim
        | some j => exact hx.1 j
      change ∑ j, x j = 0 at tot
      unfold setSum at nn ⊢
      omega
    · rw [liftR,if_neg ha]
      simpa only [← sumE,mapErase A ha] using hx.2 A.eraseNone
  · rintro ⟨H,ht⟩
    have ht' : x none + ∑ j, bare x j = 0 := by simpa [setSum,Fintype.sum_option,bare] using ht
    refine ⟨⟨fun j => ?_,fun S => ?_⟩,?_⟩
    · have h := H (univ.erase (some j))
      have hsum := Finset.sum_erase_add univ x (mem_univ (some j))
      simp only [liftR,mem_erase,ne_eq,reduceCtorEq,not_false_eq_true,mem_univ,and_self,if_true] at h
      change 0 ≤ x (some j)
      unfold setSum at h ht; omega
    · simpa only [liftR,if_neg (eN S),erase,sumE] using H (S.map emb)
    · ext j; cases j with
      | none => change -(∑ j, bare x j) = x none; omega
      | some j => rfl

private noncomputable def liftF {V : Type} [Fintype V] [DecidableEq V] (R : Finset V → ℤ) :=
  (polyFinset R).image padded

open FrictionAuction Finset
private lemma polyMem {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ) (x : M → ℤ) :
    x ∈ polyFinset R ↔ x ∈ polymatroid R := by
  classical
  simp only [polyFinset,mem_filter,and_iff_right_iff_imp]
  intro h
  simp only [Fintype.mem_piFinset,mem_Icc]
  exact fun j => ⟨h.1 j,by simpa [setSum] using h.2 {j}⟩
open DiscreteConvex.MConvexSets
private lemma liftMem {V : Type} [Fintype V] [DecidableEq V] (R : Finset V → ℤ) (x : Option V → ℤ) :
    x ∈ liftF R ↔ bare x ∈ polymatroid R ∧ padded (bare x) = x := by
  classical
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(polyMem _ _).1 ha,rfl⟩
  · rintro ⟨h,e⟩
    exact Finset.mem_image.mpr ⟨_,(polyMem _ _).2 h,e⟩

private lemma liftExchangeR {V : Type} [Fintype V] [DecidableEq V] (R : Finset V → ℤ) (hR : goodR R) :
    ExchangeAxiomB (liftF R : Set (Option V → ℤ)) := by
  classical
  have form x : x ∈ liftF R ↔ (∀ A, setSum x A ≤ liftR R A) ∧ setSum x univ = 0 :=
    (liftMem _ _).trans (paddedPoly _ _)
  have H := liftGood R hR
  have hn : padded (fun _ : V => (0:ℤ)) ∈ liftF R := (liftMem _ _).2
    ⟨⟨fun _ => le_rfl,fun S => by simpa [setSum, bare,padded,Option.elim,hR.1] using hR.2.1 (empty_subset S)⟩,rfl⟩
  apply (mconvex_set_iff_base_polyhedron _ ⟨_,hn⟩).2
  let ρ := fun S => ((liftR R S : ℝ) : WithTop ℝ)
  refine ⟨ρ,⟨by simp [ρ,H.1],WithTop.coe_ne_top,fun A B => ?_⟩,fun S => Or.inr ⟨_,rfl⟩,?_⟩
  · change (((liftR R A : ℝ) : WithTop ℝ) + _ ≥ _)
    dsimp only [ρ]
    exact_mod_cast H.2 A B
  · ext x
    change x ∈ liftF R ↔ _
    rw [form]
    have full : liftR R univ = 0 := by simp [liftR]
    constructor
    · rintro ⟨sub,total⟩
      refine ⟨fun A => ?_,?_⟩
      · change ((∑ j ∈ A, (x j : ℝ) : ℝ) : WithTop ℝ) ≤ ((liftR R A : ℝ) : WithTop ℝ)
        exact_mod_cast sub A
      · change ((∑ j, (x j : ℝ) : ℝ) : WithTop ℝ) = ((liftR R univ : ℝ) : WithTop ℝ)
        rw [full]; exact_mod_cast total
    · rintro ⟨sub,total⟩
      refine ⟨fun A => ?_,?_⟩
      · have hh := WithTop.coe_le_coe.mp (sub A)
        change (∑ j ∈ A, (x j : ℝ)) ≤ ((liftR R A : ℤ) : ℝ) at hh
        unfold setSum
        exact_mod_cast hh
      · change ((∑ j, (x j : ℝ) : ℝ) : WithTop ℝ) = ((liftR R univ : ℝ) : WithTop ℝ) at total
        rw [full] at total
        exact_mod_cast total

open SteinitzExchange.Duality
private lemma importExchange {V : Type} [Fintype V] [DecidableEq V] (R : Finset V → ℤ) (hR : goodR R)
    (x : Option V → ℤ) (hx : x ∈ liftF R) (y : Option V → ℤ) (hy : y ∈ liftF R)
    (j : Option V) (hj : 0 < (x-y) j) :
    ∃ k, (x-y) k < 0 ∧ x - chi j + chi k ∈ liftF R ∧ y + chi j - chi k ∈ liftF R := by
  have H := liftExchangeR R hR x hx y hy j (show y j < x j from sub_pos.mp hj)
  obtain ⟨k,hk,h₁,h₂⟩ := H
  have eq (j : Option V) : chi j = CharVec j := by
    ext w; by_cases h : w = j <;> simp [chi,Pi.single_apply,CharVec,h,eq_comm]
  exact ⟨k,sub_neg.mpr hk,by rwa [eq,eq],by rwa [eq,eq]⟩

private def dotZ {V : Type} [Fintype V] (w : V → ℝ) (x : V → ℤ) := ∑ j, w j * (x j : ℝ)
private lemma abstractPrices {V : Type} [Fintype V] [DecidableEq V] (A B : Finset V → ℤ)
    (hA : goodR A) (hB : goodR B) (w : V → ℝ) :
    ∃ x ∈ polymatroid A, x ∈ polymatroid B ∧ ∃ q : V → ℝ,
      (∀ y ∈ polymatroid A, dotZ w y - dotZ q y ≤ dotZ w x - dotZ q x) ∧
      (∀ y ∈ polymatroid B, dotZ q y ≤ dotZ q x) := by
  classical
  have zero (R : Finset V → ℤ) (hR : goodR R) : padded (fun _ => (0:ℤ)) ∈ liftF R := (liftMem _ _).2
    ⟨⟨fun _ => le_rfl,fun S => by simpa [setSum,bare,padded,Option.elim,hR.1] using hR.2.1 (empty_subset S)⟩,rfl⟩
  have base (R : Finset V → ℤ) (hR : goodR R) : IsIntegralBaseSet (liftF R) := by
    refine ⟨⟨_,zero R hR⟩,fun x hx y hy j hj => ?_⟩
    obtain ⟨k,hk,hx',_⟩ := importExchange R hR x hx y hy j hj
    exact ⟨k,hk,hx'⟩
  let W := fun a : Option V → ℤ => dotZ w (bare a)
  have eA : SatisfiesEXC (liftF A) W := by
    intro x hx y hy j hj
    obtain ⟨k,hk,H,K⟩ := importExchange A hA x hx y hy j hj
    refine ⟨k,hk,H,K,?_⟩
    apply le_of_eq
    unfold W dotZ bare
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
    ring
  have eB : SatisfiesEXC (liftF B) (fun _ => -(0:ℝ)) := by
    intro x hx y hy j hj
    obtain ⟨k,hk,H,K⟩ := importExchange B hB x hx y hy j hj
    exact ⟨k,hk,H,K,le_rfl⟩
  obtain ⟨v,hv,_,_,q,_,_,_,_,eq⟩ := (fenchel_min_max (liftF A) (liftF B) (base A hA) (base B hB) W
    (fun _ => 0) eA eB).2.2.1 ⟨_,mem_inter.mpr ⟨zero _ hA,zero _ hB⟩⟩
  have h₁ := (liftMem _ _).1 (mem_inter.mp hv).1
  have h₂ := (liftMem _ _).1 (mem_inter.mp hv).2
  let q' := fun j => q (some j) - q none
  have pair (b : V → ℤ) : pairing q (toReal (padded b)) = dotZ q' b := by
    simp [pairing,toReal,padded,Option.elim,Fintype.sum_option,dotZ,q',sub_mul,sum_sub_distrib,mul_sum]
    ring
  have l (y) (hy : y ∈ liftF A) : concaveConj (liftF A) W q ≤ pairing q (toReal y) - W y :=
    ciInf_le (Set.finite_range _).bddBelow (⟨y,hy⟩ : (liftF A : Set _))
  have r (y) (hy : y ∈ liftF B) : pairing q (toReal y) - 0 ≤ convexConj (liftF B) (fun _ => 0) q :=
    by
      let f := fun a : (liftF B : Set _) => pairing q (toReal a.1) - 0
      exact le_ciSup (Set.finite_range f).bddAbove (⟨y,hy⟩ : (liftF B : Set _))
  refine ⟨bare v,h₁.1,h₂.1,q',?_,?_⟩
  · intro y hy
    have H := l (padded y) ((liftMem _ _).2 ⟨hy,rfl⟩)
    have K := r v (mem_inter.mp hv).2
    rw [pair] at H
    change _ ≤ _ - dotZ w y at H
    rw [← h₁.2,pair] at K
    change dotZ w (bare v) - 0 = _ at eq
    linarith
  · intro y hy
    have H := r (padded y) ((liftMem _ _).2 ⟨hy,rfl⟩)
    have K := l v (mem_inter.mp hv).1
    rw [pair] at H
    change _ ≤ pairing q (toReal v) - dotZ w (bare v) at K
    rw [← h₁.2,pair,barePad] at K
    change dotZ w (bare v) - 0 = _ at eq
    linarith
private def row {N M : Type} [Fintype M] [DecidableEq (N × M)] (i : N) (S : Finset (N × M)) : Finset M :=
  univ.filter fun j => (i,j) ∈ S
private def col {N M : Type} [Fintype N] [DecidableEq (N × M)] (j : M) (S : Finset (N × M)) : Finset N :=
  univ.filter fun i => (i,j) ∈ S
private lemma sumRow {N M : Type} [Fintype N] [Fintype M] [DecidableEq (N × M)] (S : Finset (N × M))
    (x : N × M → ℤ) : setSum x S = ∑ i, setSum (fun j => x (i,j)) (row i S) := by
  classical
  change ∑ k ∈ S, x k = _
  calc
    _ = ∑ k : N × M, if k ∈ S then x k else 0 := by simp
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [row,setSum,sum_filter]
private lemma sumCol {N M : Type} [Fintype N] [Fintype M] [DecidableEq (N × M)] (S : Finset (N × M))
    (x : N × M → ℤ) : setSum x S = ∑ j, setSum (fun i => x (i,j)) (col j S) := by
  rw [sumRow]
  simp only [row,col,setSum,sum_filter]
  rw [sum_comm]

private lemma rowRank {N M : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    (R : N → Finset M → ℤ) (hR : ∀ i, goodR (R i)) :
    let A := fun S => ∑ i, R i (row i S)
    goodR A ∧ ∀ x, x ∈ polymatroid A ↔ ∀ i, (fun j => x (i,j)) ∈ polymatroid (R i) := by
  classical
  let A := fun S => ∑ i, R i (row i S)
  have mr i (S : Finset (N × M)) j : j ∈ row i S ↔ (i,j) ∈ S := by simp [row]
  have h0 i : row i (∅ : Finset (N × M)) = ∅ := by ext j; simp [row]
  constructor
  · refine ⟨by simp [h0,fun i => (hR i).1],fun S T h => ?_,fun S T => ?_⟩
    · apply sum_le_sum; intro i _
      exact (hR i).2.1 (fun j hj => (mr ..).2 (h ((mr ..).1 hj)))
    · rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have h1 : row i (S ∪ T) = row i S ∪ row i T := by ext; simp [row]
      have h2 : row i (S ∩ T) = row i S ∩ row i T := by ext; simp [row]
      rw [h1,h2]; exact (hR i).2.2 _ _
  · intro x; constructor
    · intro hx i
      refine ⟨fun j => hx.1 (i,j),fun S => ?_⟩
      let emb : M ↪ N × M := ⟨fun j => (i,j),fun _ _ h => (Prod.mk.inj h).2⟩
      have embj (j) : emb j = (i,j) := rfl
      have h := hx.2 (S.map emb)
      have ri k : row k (S.map emb) = if k = i then S else ∅ := by
        ext j; by_cases he : k = i <;> simp [row,Finset.mem_map,embj,he,Ne.symm,eq_comm]
      change _ ≤ ∑ k, R k (row k (S.map emb)) at h
      simpa [setSum,embj,ri,apply_ite,fun k => (hR k).1] using h
    · intro h
      exact ⟨fun k => (h k.1).1 k.2,fun S => (sumRow S x).le.trans
        (sum_le_sum fun i _ => (h i).2 (row i S))⟩

private lemma colRank {N M : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    (s : M → ℤ) (hs : 0 ≤ s) :
    let B := fun (S : Finset (N × M)) => ∑ j, if (col j S).Nonempty then s j else 0
    goodR B ∧ ∀ x, x ∈ polymatroid B ↔ (0 ≤ x ∧ ∀ j, ∑ i, x (i,j) ≤ s j) := by
  classical
  let f := fun j (S : Finset (N × M)) => if (col j S).Nonempty then s j else 0
  have hit j (S : Finset (N × M)) : (col j S).Nonempty ↔ ∃ i, (i,j) ∈ S := by simp [col,Finset.Nonempty]
  have mono (j : M) : Monotone (f j) := by
    intro S T h
    by_cases hS : (col j S).Nonempty
    · have hT : (col j T).Nonempty := (hit ..).2 ((hit ..).1 hS |>.imp (fun i hi => h hi))
      simp [f,hS,hT]
    · simp only [f,if_neg hS]; split <;> first | exact hs j | exact le_rfl
  have sub j S T : f j (S ∪ T) + f j (S ∩ T) ≤ f j S + f j T := by
    by_cases hS : (col j S).Nonempty <;> by_cases hT : (col j T).Nonempty
    · exact add_le_add (by simp [f,hS]; split <;> first | exact hs j | exact le_rfl) (mono j inter_subset_right)
    all_goals
      have hun : (col j (S ∪ T)).Nonempty ↔ (col j S).Nonempty ∨ (col j T).Nonempty := by simp [hit,exists_or]
      have hin : ¬ (col j (S ∩ T)).Nonempty := by
        intro h; obtain ⟨i,hi⟩ := (hit ..).1 h
        first | exact hT ((hit ..).2 ⟨i,(mem_inter.mp hi).2⟩) | exact hS ((hit ..).2 ⟨i,(mem_inter.mp hi).1⟩)
      simp [f,hun,hin,hS,hT]
  constructor
  · refine ⟨by simp [col],fun S T h => sum_le_sum (fun j _ => mono j h),fun S T => ?_⟩
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun j _ => sub j S T
  · intro x; constructor
    · rintro ⟨hn,H⟩
      refine ⟨hn,fun j => ?_⟩
      let emb : N ↪ N × M := ⟨fun i => (i,j),fun _ _ h => (Prod.mk.inj h).1⟩
      have embj (i) : emb i = (i,j) := rfl
      have h := H (univ.map emb)
      change _ ≤ ∑ k, if (col k (univ.map emb)).Nonempty then s k else 0 at h
      by_cases hN : Nonempty N
      · have eq k : (col k (univ.map emb)).Nonempty ↔ k = j := by simp [hit,Finset.mem_map,embj,eq_comm]
        simpa [setSum,embj,eq] using h
      · letI : IsEmpty N := not_nonempty_iff.mp hN
        simpa using hs j
    · rintro ⟨hn,H⟩
      refine ⟨hn,fun S => ?_⟩
      rw [sumCol]
      apply sum_le_sum
      intro j _
      by_cases h : (col j S).Nonempty
      · rw [if_pos h]
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn (i,j))).trans (H j)
      · simp [Finset.not_nonempty_iff_eq_empty.mp h,setSum]
private def score {V G : Type} [Fintype V] [AddCommGroup G] (v : V → G) (x : V → ℤ) : G :=
  ∑ j, x j • v j
private lemma realScore {V : Type} [Fintype V] (v : V → ℝ) (x : V → ℤ) :
    score v x = dotZ v x := by simp [score,dotZ,mul_comm]
private def loads {N M : Type} [Fintype N] (x : N × M → ℤ) (j : M) := ∑ i, x (i,j)
private lemma realUniform {N M : Type} [Fintype N] [Fintype M] (z : M → ℝ) (y : N × M → ℤ) :
    dotZ (fun k => z k.2) y = dotZ z (loads y) := by
  simp only [dotZ,Fintype.sum_prod_type,loads,Int.cast_sum,mul_sum]
  rw [sum_comm]
private lemma realCertificate {N M : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M] [Nonempty N]
    (A : Finset (N × M) → ℤ) (hA : goodR A) (s : M → ℤ) (hs : 0 ≤ s) (w : N × M → ℝ) :
    ∃ x ∈ polymatroid A, loads x ≤ s ∧ ∃ z : M → ℝ, 0 ≤ z ∧
      ∀ y ∈ polymatroid A, score w y + score z (fun j => s j - loads y j) ≤ score w x := by
  classical
  let B := fun (S : Finset (N × M)) => ∑ j, if (col j S).Nonempty then s j else 0
  obtain ⟨hB,memB⟩ := colRank (N := N) s hs
  obtain ⟨x,hx,hxB,q,hbuyer,hseller⟩ := abstractPrices A B hA hB w
  have hx' := (memB _).1 hxB
  choose k hku hk using fun (j : M) => univ.exists_max_image (fun i : N => q (i,j)) univ_nonempty
  let z := fun j => max 0 (q (k j,j))
  have hn (j) : 0 ≤ z j := le_max_left .. 
  have hq (i : N) (j : M) : q (i,j) ≤ z j := (hk j i (mem_univ _)).trans (le_max_right ..)
  let t := fun (u : N × M) => if u.1 = k u.2 ∧ 0 ≤ q (k u.2,u.2) then s u.2 else 0
  have ht j : loads t j = if 0 ≤ q (k j,j) then s j else 0 := by
    by_cases h : 0 ≤ q (k j,j) <;> simp [loads,t,h]
  have htB : t ∈ polymatroid B := (memB t).2 ⟨fun u => by dsimp [t]; split <;> first | exact hs _ | exact le_rfl,
    fun j => by change loads t j ≤ _; rw [ht]; split <;> first | exact hs _ | exact le_rfl⟩
  have eq : dotZ q t = dotZ z s := by
    unfold dotZ
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases h : 0 ≤ q (k j,j)
    · simp [t,z,h,mul_ite]
    · simp [t,z,h,mul_ite,max_eq_left (le_of_not_ge h)]
  refine ⟨x,hx,hx'.2,z,hn,fun y hy => ?_⟩
  have H := hbuyer y hy
  have K := hseller t htB
  rw [eq] at K
  have L : dotZ q y ≤ dotZ (fun k => z k.2) y := sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (hq k.1 k.2) (by exact_mod_cast hy.1 k)
  rw [realUniform] at L
  have de : score z (fun j => s j - loads y j) = dotZ z s - dotZ z (loads y) := by
    rw [realScore]; simp [dotZ,mul_sub,sum_sub_distrib]
  rw [realScore,de,realScore]
  linarith

private def extend0 {V G : Type} [Zero G] (w : V → G) (u : Option V) : G := u.elim 0 w
private lemma scorePadded {V G : Type} [Fintype V] [AddCommGroup G] (w : V → G) (x : V → ℤ) :
    score (extend0 w) (padded x) = score w x := by
  simp [score,Fintype.sum_option,padded,extend0,Option.elim]
private lemma scorePlus {V G : Type} [Fintype V] [AddCommGroup G] (w : V → G) (x y : V → ℤ) :
    score w (x+y) = score w x + score w y := by simp [score,add_zsmul,sum_add_distrib]
private lemma scoreMinus {V G : Type} [Fintype V] [AddCommGroup G] (w : V → G) (x y : V → ℤ) :
    score w (x-y) = score w x - score w y := by simp [score,sub_zsmul,sub_eq_add_neg,add_zsmul,sum_add_distrib]
private lemma scoreChi {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] (w : V → G) (u : V) :
    score w (chi u) = w u := by simp [score,chi,Pi.single_apply,ite_smul]
private lemma localDemand {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (R : Finset V → ℤ) (hR : goodR R) (x : V → ℤ) (hx : x ∈ polymatroid R)
    (w : V → G) :
    (∀ y ∈ polymatroid R, score w y ≤ score w x) ↔
      ∀ a b : Option V, padded x - chi a + chi b ∈ liftF R → extend0 w b ≤ extend0 w a := by
  classical
  let B := liftF R
  let u := padded x
  let v := extend0 w
  have hu : u ∈ B := (liftMem _ _).2 ⟨hx,rfl⟩
  have ev y (hy : y ∈ B) : score v y = score w (bare y) := by
    have HE := (liftMem _ _).1 hy
    calc
      _ = score v (padded (bare y)) := by rw [HE.2]
      _ = _ := scorePadded .. 
  constructor
  · intro h a b hm
    have H := h _ ((liftMem _ _).1 hm).1
    rw [← ev _ hm,← scorePadded w x,scorePlus,scoreMinus,scoreChi,scoreChi] at H
    change score v u - v a + v b ≤ score v u at H
    change v b ≤ v a
    grind
  · intro h
    obtain ⟨m,hm,Hm⟩ := B.exists_max_image (score v) ⟨u,hu⟩
    let F := B.filter (fun y => score v y = score v m)
    let dist := fun y : Option V → ℤ => ∑ j, max (u j - y j) 0
    obtain ⟨y,hy,HD⟩ := F.exists_min_image dist ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
    obtain ⟨hyB,HY⟩ := mem_filter.mp hy
    have hxy : u = y := by
      by_contra hne
      have tot := padTotal (bare y)
      rw [(liftMem _ _).1 hyB |>.2] at tot
      obtain ⟨j,hj⟩ : ∃ j, y j < u j := by
        by_contra! H
        have ex : ∃ j, u j < y j := by by_contra! h'; exact hne (le_antisymm H h')
        have hh := sum_lt_sum (fun j (_ : j ∈ univ) => H j) (by obtain ⟨j,hj⟩ := ex; exact ⟨j,mem_univ _,hj⟩)
        exact hh.ne ((padTotal x).trans tot.symm)
      obtain ⟨k,hk,H,K⟩ := importExchange R hR u hu y hyB j (sub_pos.mpr hj)
      have hv : v k ≤ v j := h j k H
      let y' := y + chi j - chi k
      have hsc : score v y ≤ score v y' := by
        change _ ≤ score v (y + chi j - chi k)
        rw [scoreMinus,scorePlus,scoreChi,scoreChi,le_sub_iff_add_le]
        exact add_le_add (le_refl _) hv
      have hyF : y' ∈ F := mem_filter.mpr ⟨K,le_antisymm (Hm _ K) (HY ▸ hsc)⟩
      have diff t : max (u t - y' t) 0 = max (u t - y t) 0 - chi j t := by
        have hk' : u k < y k := sub_neg.mp hk
        have hjk : j ≠ k := fun eq => (eq ▸ hj).not_gt hk'
        by_cases ht : t = j
        · subst t; simp [y',chi,Pi.single_apply,hjk,Ne.symm hjk]; omega
        · by_cases ht' : t = k
          · subst t; simp [y',chi,Pi.single_apply,ht,Ne.symm ht]; omega
          · simp [y',chi,Pi.single_apply,ht,ht',Ne.symm ht,Ne.symm ht']
      have H := HD y' hyF
      have hj1 : ∑ t, chi j t = 1 := by simp [chi,Pi.single_apply]
      simp only [dist,diff,sum_sub_distrib,hj1] at H
      omega
    intro b hb
    change score w b ≤ score w x
    rw [← scorePadded w b,← scorePadded w x]
    change _ ≤ score v u
    rw [hxy,HY]
    exact Hm _ ((liftMem _ _).2 ⟨hb,rfl⟩)

private def net {N M G : Type} [AddCommGroup G] (w : N × M → G) (z : M → G) (k : N × M) := w k - z k.2
private def vertex {N M : Type} (a : Option (N × M)) : Option M := a.map Prod.snd
private lemma netExt {N M G : Type} [AddCommGroup G] (w : N × M → G) (z : M → G) (a : Option (N × M)) :
    extend0 (net w z) a = extend0 w a - extend0 z (vertex a) := by
  cases a <;> simp [net,vertex,extend0,Option.elim]
private lemma scoreNet {N M G : Type} [Fintype N] [Fintype M] [AddCommGroup G] (w : N × M → G)
    (z : M → G) (x : N × M → ℤ) : score (net w z) x = score w x - score z (loads x) := by
  simp only [score,net,zsmul_sub,sum_sub_distrib,loads,Finset.sum_smul]
  congr 1
  rw [Fintype.sum_prod_type,sum_comm]

private def cert {N M G : Type} [Fintype N] [Fintype M] [AddCommGroup G] [LinearOrder G]
    (A : Finset (N × M) → ℤ) (s : M → ℤ) (w : N × M → G) (x : N × M → ℤ) (z : M → G) : Prop :=
  0 ≤ z ∧ ∀ y ∈ polymatroid A, score w y + score z (s - loads y) ≤ score w x
private lemma certLocal {N M G : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (A : Finset (N × M) → ℤ) (hA : goodR A) (s : M → ℤ) (w : N × M → G) (x : N × M → ℤ)
    (hx : x ∈ polymatroid A) (hc : loads x ≤ s) (z : M → G) : cert A s w x z ↔
    0 ≤ z ∧ (∀ j, loads x j < s j → z j = 0) ∧
    ∀ a b, padded x - chi a + chi b ∈ liftF A →
      extend0 z (vertex a) + (extend0 w b - extend0 w a) ≤ extend0 z (vertex b) := by
  have bal : (score z (s-loads x) = 0 ∧ 0 ≤ z) ↔ (∀ j, loads x j < s j → z j = 0) ∧ 0 ≤ z := by
    constructor
    · rintro ⟨H,hn⟩
      have nonneg j : 0 ≤ (s j - loads x j) • z j := zsmul_nonneg (hn j) (sub_nonneg.mpr (hc j))
      have allz := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ) => nonneg j)).1 H
      refine ⟨fun j hj => ?_,hn⟩
      by_contra hh
      exact (allz j (mem_univ _)).not_gt (zsmul_pos (lt_of_le_of_ne (hn j) (Ne.symm hh)) (sub_pos.mpr hj))
    · rintro ⟨H,hn⟩
      refine ⟨Finset.sum_eq_zero fun j _ => ?_,hn⟩
      change (s j-loads x j) • z j = 0
      rcases (hc j).lt_or_eq with h|h <;> simp [h,H]
  have cv y : score w y + score z (s - loads y) = score (net w z) y + score z s := by
    rw [scoreMinus,scoreNet]; abel
  constructor
  · rintro ⟨hn,H⟩
    have nonneg : 0 ≤ score z (s-loads x) := sum_nonneg fun j _ => zsmul_nonneg (hn j) (sub_nonneg.mpr (hc j))
    have zero := le_antisymm (nonpos_of_add_le_right (H x hx)) nonneg
    have tight : score (net w z) x + score z s = score w x := by rw [← cv,zero,add_zero]
    have demand y (hy : y ∈ polymatroid A) : score (net w z) y ≤ score (net w z) x :=
      le_of_add_le_add_right (by rw [tight,← cv]; exact H y hy)
    refine ⟨hn,(bal.1 ⟨zero,hn⟩).1,fun a b h => ?_⟩
    have h := (localDemand _ hA _ hx _).1 demand a b h
    rw [netExt,netExt] at h
    grind
  · rintro ⟨hn,H,K⟩
    have demand := (localDemand A hA x hx (net w z)).2 (fun a b h => by
      rw [netExt,netExt]; have := K a b h; grind)
    have eq := (bal.2 ⟨H,hn⟩).1
    refine ⟨hn,fun y hy => ?_⟩
    calc
      _ = _ := cv y
      _ ≤ score (net w z) x + score z s := add_le_add (demand y hy) le_rfl
      _ = _ := by rw [← cv,eq,add_zero]
open Finset
open scoped Pointwise
private def expandW {V G : Type} [DecidableEq G] [Add G] (W : V → V → Finset G) (k : V) :
    V → V → Finset G := fun a b => W a b ∪ (W a k + W k b)
private def walkW {V G : Type} [DecidableEq G] [Add G] (E : V → V → Finset G) :
    List V → V → V → Finset G
  | [] => E
  | k :: l => expandW (walkW E l) k
private lemma pathBound {V G H : Type} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] (f : G →+ H) (E : V → V → Finset G) (p : V → H)
    (h : ∀ a b w, w ∈ E a b → p a + f w ≤ p b) (l : List V) :
    ∀ a b w, w ∈ walkW E l a b → p a + f w ≤ p b := by
  induction l with
  | nil => exact h
  | cons k l ih =>
    intro a b w hw
    rcases mem_union.mp hw with hw|hw
    · exact ih _ _ _ hw
    · obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hw
      rw [map_add,← add_assoc]
      exact (add_le_add (ih a k u hu) (le_refl _)).trans (ih k b v hv)

private lemma pathKeep {V G : Type} [DecidableEq G] [Add G] (E : V → V → Finset G) (l : List V)
    (a b : V) : E a b ⊆ walkW E l a b := by
  induction l with
  | nil => exact Subset.rfl
  | cons k l ih => exact ih.trans subset_union_left

private def closedAt {V G : Type} [Preorder G] [Add G] (W : V → V → Finset G) (k : V) : Prop :=
  ∀ a b u, u ∈ W a k → ∀ v, v ∈ W k b → ∃ w ∈ W a b, u + v ≤ w

private lemma closeHub {V G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (W : V → V → Finset G) (k : V) (diag : ∀ x ∈ W k k, x ≤ 0) :
    closedAt (expandW W k) k := by
  have ending a u (hu : u ∈ expandW W k a k) : ∃ u' ∈ W a k, u ≤ u' := by
    rcases mem_union.mp hu with h|h
    · exact ⟨u,h,le_rfl⟩
    · obtain ⟨u',hu',s,hs,rfl⟩ := mem_add.mp h
      exact ⟨u',hu',add_le_of_nonpos_right (diag _ hs)⟩
  have starting b v (hv : v ∈ expandW W k k b) : ∃ v' ∈ W k b, v ≤ v' := by
    rcases mem_union.mp hv with h|h
    · exact ⟨v,h,le_rfl⟩
    · obtain ⟨s,hs,v',hv',rfl⟩ := mem_add.mp h
      exact ⟨v',hv',add_le_of_nonpos_left (diag _ hs)⟩
  intro a b u hu v hv
  obtain ⟨u',hu',H⟩ := ending _ _ hu
  obtain ⟨v',hv',K⟩ := starting _ _ hv
  exact ⟨_,mem_union_right _ (mem_add.mpr ⟨_,hu',_,hv',rfl⟩),add_le_add H K⟩

private lemma keepHub {V G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (W : V → V → Finset G) (k t : V) (ht : closedAt W t) (diag : ∀ x ∈ W k k, x ≤ 0) :
    closedAt (expandW W k) t := by
  intro a b u hu v hv
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · obtain ⟨w,hw,H⟩ := ht _ _ _ hu _ hv
    exact ⟨w,mem_union_left _ hw,H⟩
  · obtain ⟨e,he,f,hf,rfl⟩ := mem_add.mp hv
    obtain ⟨g,hg,H⟩ := ht _ _ _ hu _ he
    exact ⟨_,mem_union_right _ (mem_add.mpr ⟨_,hg,_,hf,rfl⟩),by grw [← add_assoc,H]⟩
  · obtain ⟨e,he,f,hf,rfl⟩ := mem_add.mp hu
    obtain ⟨g,hg,H⟩ := ht _ _ _ hf _ hv
    exact ⟨_,mem_union_right _ (mem_add.mpr ⟨_,he,_,hg,rfl⟩),by grw [add_assoc,H]⟩
  · obtain ⟨e,he,f,hf,rfl⟩ := mem_add.mp hu
    obtain ⟨g,hg,h,hh,rfl⟩ := mem_add.mp hv
    obtain ⟨i,hi,H⟩ := ht _ _ _ hf _ hg
    refine ⟨_,mem_union_right _ (mem_add.mpr ⟨_,he,_,hh,rfl⟩),?_⟩
    have K := H.trans (diag _ hi)
    calc
      _ = (e + (f + g)) + h := by abel
      _ ≤ e + h := add_le_add (add_le_of_nonpos_right K) (le_refl _)

private lemma closedWalk {V G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (E : V → V → Finset G) (diag : ∀ (l : List V) k x, x ∈ walkW E l k k → x ≤ 0)
    (l : List V) : ∀ k ∈ l, closedAt (walkW E l) k := by
  induction l with
  | nil => simp
  | cons t l ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact closeHub _ _ (diag l k)
    · exact keepHub _ _ _ (ih k hk) (diag l t)
private noncomputable def edges {N M G : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [AddCommGroup G] [DecidableEq G] (A : Finset (N × M) → ℤ) (s : M → ℤ)
    (w : N × M → G) (x : N × M → ℤ) (u v : Option M) : Finset G := by
  classical
  exact (if u = none ∨ (v = none ∧ ∃ j, u = some j ∧ loads x j < s j) then {0} else ∅) ∪
    ((univ : Finset (Option (N × M) × Option (N × M))).filter (fun k =>
      vertex k.1 = u ∧ vertex k.2 = v ∧ padded x - chi k.1 + chi k.2 ∈ liftF A)).image
          (fun k => extend0 w k.2 - extend0 w k.1)
private lemma memEdge {N M G : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [AddCommGroup G] [DecidableEq G] (A : Finset (N × M) → ℤ) (s : M → ℤ) (w : N × M → G)
    (x : N × M → ℤ) (u v : Option M) (e : G) :
    e ∈ edges A s w x u v ↔
      ((u = none ∨ (v = none ∧ ∃ j, u = some j ∧ loads x j < s j)) ∧ e = 0) ∨
      ∃ a b, vertex a = u ∧ vertex b = v ∧ padded x - chi a + chi b ∈ liftF A ∧ extend0 w b - extend0 w a = e := by
  classical
  rw [edges,mem_union]
  apply or_congr
  · split <;> rename_i h <;> simp [h]
  · simp only [mem_image,mem_filter,mem_univ,true_and,Prod.exists,and_assoc]
private lemma certEdge {N M G : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (A : Finset (N × M) → ℤ) (hA : goodR A)
    (s : M → ℤ) (w : N × M → G) (x : N × M → ℤ) (hx : x ∈ polymatroid A) (hc : loads x ≤ s) (z : M → G) :
    cert A s w x z ↔ ∀ a b e, e ∈ edges A s w x a b → extend0 z a + e ≤ extend0 z b := by
  rw [certLocal _ hA _ _ _ hx hc]
  constructor
  · rintro ⟨hn,H,K⟩ a b e h
    rcases (memEdge ..).1 h with ⟨cond,he⟩|⟨a,b,rfl,rfl,hm,rfl⟩
    · subst e
      rcases cond with rfl|⟨rfl,j,rfl,hj⟩
      · cases b <;> simp [extend0,Option.elim] <;> exact hn _
      · simp [extend0,Option.elim,H _ hj]
    · exact K _ _ hm
  · intro H
    have hn j : 0 ≤ z j := by simpa [extend0,Option.elim] using H none (some j) 0 ((memEdge ..).2 (Or.inl ⟨Or.inl rfl,rfl⟩))
    refine ⟨hn,fun j hj => le_antisymm ?_ (hn j),fun a b h => ?_⟩
    · simpa [extend0,Option.elim] using H (some j) none 0 ((memEdge ..).2 (Or.inl ⟨Or.inr ⟨rfl,j,rfl,hj⟩,rfl⟩))
    · exact H _ _ _ ((memEdge ..).2 (Or.inr ⟨a,b,rfl,rfl,h,rfl⟩))

private lemma mapEdge {N M G H : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H] (f : G →+ H)
    (A : Finset (N × M) → ℤ) (s : M → ℤ) (w : N × M → G) (x : N × M → ℤ) (a b e)
    (he : e ∈ edges A s w x a b) : f e ∈ edges A s (fun j => f (w j)) x a b := by
  apply (memEdge ..).2
  rcases (memEdge ..).1 he with ⟨h,rfl⟩|⟨u,v,rfl,rfl,h,rfl⟩
  · exact Or.inl ⟨h,map_zero _⟩
  · refine Or.inr ⟨u,v,rfl,rfl,h,?_⟩
    cases u <;> cases v <;> simp [extend0,Option.elim]
private def scalar (t : ℝ) : (ℝ ×ₗ ℝ) →+ ℝ where
  toFun z := (ofLex z).1 + t * (ofLex z).2
  map_zero' := by simp
  map_add' a b := by change (ofLex a).1 + (ofLex b).1 + t * ((ofLex a).2 + (ofLex b).2) = _; ring
private def primary : (ℝ ×ₗ ℝ) →+ ℝ where
  toFun z := (ofLex z).1
  map_zero' := rfl
  map_add' _ _ := rfl
open Filter Topology
private lemma scalarPos {v : ℝ ×ₗ ℝ} (h : 0 < v) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < scalar t v := by
  rcases Prod.Lex.lt_iff.mp h with H|⟨H,K⟩
  · change (0:ℝ) < (ofLex v).1 at H
    have hc : Continuous (fun t : ℝ => (ofLex v).1 + t * (ofLex v).2) := by fun_prop
    exact (continuousAt_const.eventually_lt hc.continuousAt (by simpa using H)).filter_mono nhdsWithin_le_nhds
  · change (0:ℝ) = (ofLex v).1 at H
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    change 0 < (ofLex v).1 + t * (ofLex v).2
    rw [← H,zero_add]; exact mul_pos ht K
private lemma scalarCmp {a b : ℝ ×ₗ ℝ} (h : a ≤ b) : ∀ᶠ t : ℝ in 𝓝[>] 0, scalar t a ≤ scalar t b := by
  rcases h.lt_or_eq with h|rfl
  · filter_upwards [scalarPos (sub_pos.mpr h)] with t H
    exact (sub_pos.mp (by simpa using H : 0 < scalar t b - scalar t a)).le
  · exact Eventually.of_forall fun _ => le_rfl
private lemma mapScore {V G H : Type} [Fintype V] [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (w : V → G) (x : V → ℤ) : f (score w x) = score (fun j => f (w j)) x := by
  simp only [score,map_sum,map_zsmul]
private lemma lexCertificate {N M : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M] [Nonempty N]
    (A : Finset (N × M) → ℤ) (hA : goodR A) (s : M → ℤ) (hs : 0 ≤ s) (w : N × M → ℝ ×ₗ ℝ) :
    ∃ x ∈ polymatroid A, loads x ≤ s ∧ ∃ z : M → ℝ ×ₗ ℝ,
      cert A s w x z ∧ (∀ q, cert A s w x q → z ≤ q) ∧
      (cert A s (fun j => primary (w j)) x (fun j => primary (z j))) ∧
      (∀ q : M → ℝ, cert A s (fun j => primary (w j)) x q → ∀ j, primary (z j) ≤ q j) ∧
      ∀ q r, cert A s w x q → cert A s w x r →
        cert A s w x (q ⊔ r) ∧ cert A s w x (q ⊓ r) := by
  classical
  let F := (polyFinset A).filter (fun x => loads x ≤ s)
  have memF y : y ∈ F ↔ y ∈ polymatroid A ∧ loads y ≤ s := by simp [F,polyMem]
  have h0 : (0 : N × M → ℤ) ∈ F := (memF _).2 ⟨⟨fun j => le_rfl,fun S => by simpa [setSum,hA.1] using (hA.2.1 (empty_subset S) : A ∅ ≤ A S)⟩,fun j => by simpa [loads] using hs j⟩
  obtain ⟨x,hxF,hmax⟩ := F.exists_max_image (score w) ⟨0,h0⟩
  obtain ⟨hx,hc⟩ := (memF x).1 hxF
  have eventuallyMax : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ F,
      score (fun k => scalar t (w k)) y ≤ score (fun k => scalar t (w k)) x := by
    have E := eventually_all.mpr (fun (y : ↥F) => scalarCmp (hmax y.1 y.2))
    filter_upwards [E] with t H y hy
    simpa only [mapScore] using H ⟨y,hy⟩
  have realCert : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ q, cert A s (fun j => scalar t (w j)) x q := by
    filter_upwards [eventuallyMax] with t H
    let wt := fun k => scalar t (w k)
    obtain ⟨y,hy,hyc,q,hq,K⟩ := realCertificate A hA s hs wt
    exact ⟨q,hq,fun v hv => (K v hv).trans (H y ((memF _).2 ⟨hy,hyc⟩))⟩
  let E := edges A s w x
  have diag (l : List (Option M)) k d (hd : d ∈ walkW E l k k) : d ≤ 0 := by
    by_contra! h
    have H := (scalarPos h).and realCert
    obtain ⟨t,hpos,q,hq⟩ := H.exists
    have B := (certEdge A hA _ _ x hx hc q).1 hq
    have hb := pathBound (scalar t) E (extend0 q) (fun a b e he => B _ _ _ (mapEdge (scalar t) _ _ _ _ _ _ _ he)) l k k d hd
    exact hpos.not_ge (nonpos_of_add_le_right hb)
  let all := (univ : Finset (Option M)).toList
  let P := walkW E all
  have hall (k : Option M) : k ∈ all := by simp [all]
  have initial (b : Option M) : (0 : ℝ ×ₗ ℝ) ∈ P none b :=
    pathKeep E all none b ((memEdge ..).2 (Or.inl ⟨Or.inl rfl,rfl⟩))
  let Z := fun b => (P none b).max' ⟨0,initial b⟩
  have hn : Z none = 0 := le_antisymm (diag all none _ ((P none none).max'_mem _)) ((P none none).le_max' _ (initial _))
  let z := fun j => Z (some j)
  have extZ (k) : extend0 z k = Z k := by cases k <;> simp [extend0,Option.elim,hn,z]
  have HZ (a b e) (he : e ∈ E a b) : extend0 z a + e ≤ extend0 z b := by
    obtain ⟨u,hu,hle⟩ := closedWalk E diag all a (hall a) none b (Z a) ((P none a).max'_mem _) e (pathKeep E all a b he)
    rw [extZ,extZ]
    exact hle.trans ((P none b).le_max' _ hu)
  have hcz := (certEdge A hA _ _ x hx hc z).2 HZ
  have primaryMono : Monotone primary := by
    intro a b h
    rcases Prod.Lex.le_iff.mp h with h|⟨h,_⟩
    · exact h.le
    · exact h.le
  have ez (j : Option M) : extend0 (fun k => primary (z k)) j = primary (extend0 z j) := by
    cases j <;> simp [extend0,Option.elim]
  have cprimary : cert A s (fun j => primary (w j)) x (fun j => primary (z j)) := by
    refine ⟨fun j => ?_,fun y hy => ?_⟩
    · exact primaryMono (hcz.1 j)
    · simpa only [map_add,mapScore] using primaryMono (hcz.2 y hy)
  refine ⟨x,hx,hc,z,hcz,fun q hq j => ?_,cprimary,fun q hq j => ?_,fun q r hq hr => ?_⟩
  · have B := (certEdge A hA s w x hx hc q).1 hq
    have bound := pathBound (AddMonoidHom.id _) E (extend0 q) B all none (some j) (z j) ((P none (some j)).max'_mem _)
    simpa [extend0,Option.elim] using bound
  · have B := (certEdge A hA s _ x hx hc q).1 hq
    have bound := pathBound primary E (extend0 q) (fun a b e he => B a b _ (mapEdge primary _ _ _ _ _ _ _ he))
      all none (some j) (z j) ((P none (some j)).max'_mem _)
    simpa [extend0,Option.elim] using bound
  · have Q := (certEdge A hA _ _ x hx hc q).1 hq
    have R := (certEdge A hA _ _ x hx hc r).1 hr
    have su k : extend0 (q ⊔ r) k = max (extend0 q k) (extend0 r k) := by cases k <;> simp [extend0,Option.elim]
    have infi k : extend0 (q ⊓ r) k = min (extend0 q k) (extend0 r k) := by cases k <;> simp [extend0,Option.elim]
    constructor
    · apply (certEdge A hA _ _ x hx hc _).2
      intro a b e he
      rw [su,su,← max_add_add_right]
      exact max_le_max (Q _ _ _ he) (R _ _ _ he)
    · apply (certEdge A hA _ _ x hx hc _).2
      intro a b e he
      rw [infi,infi,← min_add_add_right]
      exact min_le_min (Q _ _ _ he) (R _ _ _ he)
private noncomputable def objective {N M G : Type} [Fintype N] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [LinearOrder G] (R : N → Finset M → ℤ) (s : M → ℤ) (w : N × M → G) (z : M → G) : G :=
  ∑ i, finMax (polyFinset (R i)) (score (fun j => w (i,j) - z j)) + score z s

private lemma fullObjective {N M G : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (R : N → Finset M → ℤ) (hR : ∀ i, goodR (R i))
    (s : M → ℤ) (w : N × M → G) (z : M → G) (b : G) :
    objective R s w z ≤ b ↔ ∀ y ∈ polymatroid (fun S => ∑ i, R i (row i S)),
      score w y + score z (s - loads y) ≤ b := by
  classical
  let v := fun i j => w (i,j) - z j
  have hv (y : N × M → ℤ) : score w y + score z (s-loads y) = (∑ i, score (v i) (fun j => y (i,j))) + score z s := by
    have h : score (net w z) y = ∑ i, score (v i) (fun j => y (i,j)) := by rw [score,Fintype.sum_prod_type]; rfl
    rw [← h,scoreNet,scoreMinus]; abel
  let F := fun i => polyFinset (R i)
  have hn i : (F i).Nonempty := ⟨0,(polyMem _ _).2 ⟨fun _ => le_rfl,
    fun S => by simpa [setSum,(hR i).1] using (hR i).2.1 (empty_subset S)⟩⟩
  have eq i : finMax (F i) (score (v i)) = (F i).sup' (hn i) (score (v i)) := dif_pos _
  constructor
  · intro H y hy
    have h := (rowRank _ hR).2 y |>.1 hy
    rw [hv]
    apply le_trans _ H
    apply add_le_add _ le_rfl
    exact sum_le_sum fun i _ => eq i ▸ (F i).le_sup' _ ((polyMem _ _).2 (h i))
  · intro H
    choose x hx hm using fun i => (F i).exists_mem_eq_sup' (hn i) (score (v i))
    let y := fun k : N × M => x k.1 k.2
    have hy := H y (((rowRank _ hR).2 y).2 fun i => (polyMem _ _).1 (hx i))
    rw [hv] at hy
    change (∑ i, finMax (F i) (score (v i))) + score z s ≤ _
    simpa only [eq,hm] using hy

private lemma objLower {N M G : Type} [Fintype N] [Fintype M] [DecidableEq M] [DecidableEq N]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (R : N → Finset M → ℤ) (hR : ∀ i, goodR (R i))
    (s : M → ℤ) (w : N × M → G) (x : N × M → ℤ) (hx : x ∈ polymatroid (fun S => ∑ i, R i (row i S)))
    (hc : loads x ≤ s) (z : M → G) (hn : 0 ≤ z) : score w x ≤ objective R s w z := by
  have he := (fullObjective R hR s w z _).1 le_rfl x hx
  have hp : 0 ≤ score z (s - loads x) := sum_nonneg fun j _ => zsmul_nonneg (hn j) (sub_nonneg.mpr (hc j))
  exact (le_add_of_nonneg_right hp).trans he

private lemma optCharacter {N M G : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (R : N → Finset M → ℤ) (hR : ∀ i, goodR (R i))
    (s : M → ℤ) (w : N × M → G) (x : N × M → ℤ) (hx : x ∈ polymatroid (fun S => ∑ i, R i (row i S)))
    (hc : loads x ≤ s) (q : M → G) (hq : cert (fun S => ∑ i, R i (row i S)) s w x q) :
    objective R s w q = score w x ∧ ∀ z,
      cert (fun S => ∑ i, R i (row i S)) s w x z ↔
        0 ≤ z ∧ ∀ z', 0 ≤ z' → objective R s w z ≤ objective R s w z' := by
  have eq := le_antisymm ((fullObjective R hR s w q _).2 hq.2) (objLower R hR s w x hx hc q hq.1)
  refine ⟨eq,fun z => ⟨fun H => ⟨H.1,fun z' hz' => ?_⟩,fun ⟨hn,H⟩ => ⟨hn,?_⟩⟩⟩
  · exact ((fullObjective R hR s w z _).2 H.2).trans (objLower R hR s w x hx hc z' hz')
  · exact (fullObjective R hR s w z _).1 ((H q hq.1).trans_eq eq)
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩
private lemma minBelow {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (x) (hx : x ∈ demand mk i p) : ∃ y ∈ minDemand mk i p, y ≤ x := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hm z : z ∈ F ↔ z ∈ demand mk i p := by
    simp only [F,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1
  obtain ⟨y,hyx,hy⟩ := F.finite_toSet.isPWO.exists_le_minimal ((hm _).2 hx)
  exact ⟨y,⟨(hm _).1 hy.1,fun z hz h => le_antisymm h (hy.2 ((hm _).2 hz) h)⟩,hyx⟩

private lemma minSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ minDemand mk i p, rankMin mk i S p = setSum x S) ∧
      ∀ x ∈ minDemand mk i p, setSum x S ≤ rankMin mk i S p := by
  classical
  let G := (boxFin mk.s).filter (fun x => x ∈ minDemand mk i p)
  have hm z : z ∈ G ↔ z ∈ minDemand mk i p := by
    simp only [G,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := minBelow mk p i x hx
  have hn : G.Nonempty := ⟨y,(hm _).2 hy⟩
  have he : rankMin mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  exact ⟨⟨z,(hm _).1 hz,hit⟩,fun v hv => G.le_sup' _ ((hm _).2 hv)⟩

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (∀ z z' : M → ℝ ×ₗ ℝ, IsD2Minimizer mk p z → IsD2Minimizer mk p z' →
        IsD2Minimizer mk p (z ⊔ z') ∧ IsD2Minimizer mk p (z ⊓ z')) ∧
      ∃ zs : M → ℝ ×ₗ ℝ, IsD2MinimalSol mk p zs ∧
        (∃ x : N → M → ℤ, IsP2Feasible mk p x ∧
          (∀ x' : N → M → ℤ, IsP2Feasible mk p x' → p2Obj mk p x' ≤ p2Obj mk p x) ∧
          p2Obj mk p x = d2Obj mk p zs) ∧
        ∀ Xs : Finset M, IsMinMaxOverDemanded mk p Xs →
          ∃ t : M → ℝ, ∀ j, zs j = toLex ((if j ∈ Xs then (1 : ℝ) else 0), t j) := by
  classical
  letI : Nonempty N := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) mk.two_le_card)
  let R := fun i S => rankMin mk i S p
  have hR i : goodR (R i) := by
    obtain ⟨a,_,eq⟩ := (minSpec mk p i ∅).1
    refine ⟨by simp [R,eq,setSum],?_,(minimal_demand_base mk p hp i).2⟩
    intro S T h
    obtain ⟨a,ha,eq⟩ := (minSpec mk p i S).1
    change rankMin mk i S p ≤ _
    rw [eq]
    exact (sum_le_sum_of_subset_of_nonneg h (fun j _ _ => (ha.1.1 j).1)).trans ((minSpec mk p i T).2 a ha)
  let A := fun S => ∑ i, R i (row i S)
  let w := fun k : N × M => lexW mk p k.1 k.2
  obtain ⟨x,hx,hc,z,hz,least,hp0,least0,lattice⟩ := lexCertificate A (rowRank R hR).1 mk.s mk.s_nonneg w
  obtain ⟨eq,H⟩ := optCharacter R hR mk.s w x hx hc z hz
  have opt q : cert A mk.s w x q ↔ IsD2Minimizer mk p q := H q
  let x' := fun i j => x (i,j)
  have fX : IsP2Feasible mk p x' := ⟨((rowRank R hR).2 x).1 hx,hc⟩
  have scoreEq (y : N → M → ℤ) : score w (Function.uncurry y) = p2Obj mk p y := by rw [score,Fintype.sum_prod_type]; rfl
  have ex : score w x = p2Obj mk p x' := scoreEq x'
  refine ⟨fun q r hq hr => ⟨(opt _).1 (lattice _ _ ((opt _).2 hq) ((opt _).2 hr)).1,
    (opt _).1 (lattice _ _ ((opt _).2 hq) ((opt _).2 hr)).2⟩,z,⟨(opt _).1 hz,fun q hq => least q ((opt _).2 hq)⟩,
    ⟨x',fX,fun y hy => ?_,ex.symm.trans eq.symm⟩,fun X hX => ?_⟩
  · rw [← scoreEq,← ex,← eq]
    exact objLower R hR mk.s w (Function.uncurry y) (((rowRank R hR).2 _).2 hy.1) hy.2 z hz.1
  · let z₀ := fun j => primary (z j)
    let w₀ := fun j => primary (w j)
    have e0 (q : M → ℝ) : objective R mk.s w₀ q = l0Obj mk p q := by
      unfold objective l0Obj
      congr 1
      · apply sum_congr rfl
        intro i _
        congr 1
        funext y
        change (∑ j, y j • ((1:ℝ)-q j)) = _
        simp [zsmul_eq_mul,mul_comm]
      · simp [score,zsmul_eq_mul]
    have H0 := (optCharacter R hR mk.s w₀ x hx hc z₀ hp0).2
    have M0 := (H0 z₀).1 hp0
    obtain ⟨optX,minX⟩ := lemma_7_3 mk p hp X hX
    have le1 : chiR X ≤ z₀ := minX z₀ M0.1 (fun q hq => by rw [← e0,← e0]; exact M0.2 q hq)
    have le2 : z₀ ≤ chiR X := least0 _ ((H0 _).2 ⟨fun j => by by_cases h : j ∈ X <;> simp [chiR,h],
      fun q hq => by rw [e0,e0]; exact optX q hq⟩)
    refine ⟨fun j => (ofLex (z j)).2,fun j => ?_⟩
    have h := congrFun (le_antisymm le2 le1) j
    change (ofLex (z j)).1 = (if j ∈ X then (1:ℝ) else 0) at h
    exact congrArg toLex (Prod.ext h rfl)
