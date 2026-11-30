-- Prove2me | solution 1 for RSGPaper.ColorRemovalWordPlan.numeric_color_removal
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:15:20.887713+00:00
-- url     : https://prove2.me/submissions/d3d0752a-8ce5-488d-9b8e-de4d87e55d1e

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_38.hex_06.Thm_RSGPaper_ColorRemovalExistence_from_labels
import Mathlib
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime
open EIGBinaryAddress
open EIGSiteChecks

theorem bitsOf_testBit (n x : ℕ) (i : Fin n) : EIGBinaryAddress.bitsOf n x i = x.testBit i.val := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [EIGBinaryAddress.bitsOf]
    · rw [show (j.succ : Fin (n + 1)).val = j.val + 1 from rfl, Nat.testBit_succ]
      exact ih (x / 2) j

theorem number_testBit (n : ℕ) (xs : Fin n → Bool) (i : Fin n) : (number n xs).testBit i.val = xs i := by
  have inv := congrFun ((equiv n).symm_apply_apply xs) i
  change EIGBinaryAddress.bitsOf n (number n xs) i = _ at inv
  rwa [bitsOf_testBit] at inv

theorem number_xor (n : ℕ) (a b : Fin n → Bool) : number n (fun i => a i ^^ b i) = (number n a ^^^ number n b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases below : i < n
  · let j : Fin n := ⟨i, below⟩
    change (number n _).testBit j.val = ((number n a).testBit j.val ^^ (number n b).testBit j.val)
    rw [number_testBit, number_testBit, number_testBit]
  · have small (bits : Fin n → Bool) : number n bits < 2 ^ i :=
      (number_lt n bits).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt below))
    rw [Nat.testBit_lt_two_pow (small _), Nat.testBit_lt_two_pow (small a), Nat.testBit_lt_two_pow (small b)]
    rfl

end RSGPaper.EIGNumericBits

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

theorem vectorCode_add {s : ℕ} (u v : Fin s → ZMod 2) :
    vectorCode (u + v) = (vectorCode u ^^^ vectorCode v) := by
  rw [vectorCode, vectorCode, vectorCode, ← EIGNumericBits.number_xor]
  apply congrArg (EIGBinaryAddress.number s)
  funext j
  have xor : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by decide
  exact xor _ _

theorem vectorCode_exists {s v : ℕ} (small : v < 2 ^ s) : ∃ x : Fin s → ZMod 2, vectorCode x = v := by
  let x (j : Fin s) : ZMod 2 := if EIGBinaryAddress.bitsOf s v j then 1 else 0
  refine ⟨x, ?_⟩
  have bits : (fun j => decide (x j = 1)) = EIGBinaryAddress.bitsOf s v := by
    funext j
    cases h : EIGBinaryAddress.bitsOf s v j <;> simp [x, h]
  rw [vectorCode, bits, EIGBinaryAddress.number_bitsOf _ _ small]

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalRigidity

open RSGRecognition

variable {t : ℕ}

theorem cancel_twice (u v : Pos t) : u + (u + v) = v := by rw [← add_assoc, add_self, zero_add]

end RSGPaper.ColorRemovalRigidity

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalPlants

open ColorRemovalRigidity

variable {t : ℕ}

def anchorForbidden (offsets placed excluded : Finset (Pos t)) : Finset (Pos t) :=
  ((offsets.product placed).product excluded).image fun q => q.1.1 + q.1.2 + q.2

theorem anchorForbidden_card (offsets placed excluded : Finset (Pos t)) :
    (anchorForbidden offsets placed excluded).card ≤ offsets.card * placed.card * excluded.card := by
  unfold anchorForbidden
  refine (Finset.card_image_le).trans ?_
  simp

theorem fresh_anchor (offsets placed excluded : Finset (Pos t))
    (room : offsets.card * placed.card * excluded.card < Fintype.card (Pos t)) :
    ∃ a : Pos t, ∀ o ∈ offsets, ∀ p ∈ placed, a + o + p ∉ excluded := by
  have small := (anchorForbidden_card offsets placed excluded).trans_lt room
  have exists_fresh : ∃ a, a ∉ anchorForbidden offsets placed excluded := by
    by_contra! every
    rw [Finset.eq_univ_of_forall every, Finset.card_univ] at small
    exact (Nat.lt_irrefl _) small
  obtain ⟨a, fresh⟩ := exists_fresh
  refine ⟨a, fun o ho p hp h => fresh ?_⟩
  unfold anchorForbidden
  apply Finset.mem_image.mpr
  refine ⟨((o,p), a + o + p), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ho,hp⟩, h⟩, ?_⟩
  have eq : o + p + (a + o + p) = a + (o + o) + (p + p) := by abel
  rw [eq, add_self, add_self, add_zero, add_zero]

def place (a : Pos t) (offsets : Finset (Pos t)) : Finset (Pos t) :=
  offsets.map ⟨(a + ·), fun _ _ h => add_left_cancel h⟩

theorem mem_place (a : Pos t) (offsets : Finset (Pos t)) (p : Pos t) :
    p ∈ place a offsets ↔ ∃ o ∈ offsets, a + o = p := by
  rw [place, Finset.mem_map]
  rfl

theorem placed_disjoint (a : Pos t) (offsets placed : Finset (Pos t))
    (cross : ∀ o ∈ offsets, ∀ p ∈ placed, a + o + p ≠ 0) :
    Disjoint placed (place a offsets) := by
  rw [Finset.disjoint_left]
  intro p hp himage
  obtain ⟨o, ho, eq⟩ := (mem_place a offsets p).mp himage
  exact cross o ho p hp ((congrArg (· + p) eq).trans (add_self p))

theorem same_side (A B : Finset (Pos t)) (d : Pos t)
    (cross : ∀ x ∈ A, ∀ y ∈ B, x + y ≠ d) (distinct : Disjoint A B) :
    overlap (A ∪ B) d = overlap A d + overlap B d := by
  have parts : ((A ∪ B).filter fun x => x + d ∈ A ∪ B) =
      (A.filter fun x => x + d ∈ A) ∪ (B.filter fun x => x + d ∈ B) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨xA | xB, yA | yB⟩
      · exact Or.inl ⟨xA, yA⟩
      · have clash := cross x xA (x + d) yB
        rw [cancel_twice] at clash
        exact (clash rfl).elim
      · have clash := cross (x + d) yA x xB
        rw [add_comm (x + d) x, cancel_twice] at clash
        exact (clash rfl).elim
      · exact Or.inr ⟨xB, yB⟩
    · rintro (⟨ax, ay⟩ | ⟨bx, by'⟩)
      · exact ⟨Or.inl ax, Or.inl ay⟩
      · exact ⟨Or.inr bx, Or.inr by'⟩
  unfold overlap
  rw [parts]
  apply Finset.card_union_of_disjoint
  exact distinct.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem same_anchor_overlap (a d : Pos t) (offsets : Finset (Pos t)) :
    overlap (place a offsets) d = overlap offsets d := by
  unfold overlap
  have eq : (place a offsets).filter (fun x => x + d ∈ place a offsets) =
      place a (offsets.filter fun x => x + d ∈ offsets) := by
    ext x
    simp only [Finset.mem_filter, mem_place]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, eq⟩⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      have e : q = p + d := by
        apply add_left_cancel (a := a)
        simpa only [add_assoc] using eq
      rwa [← e]
    · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
      exact ⟨⟨p,hp,rfl⟩, ⟨p + d, hq, (add_assoc _ _ _).symm⟩⟩
  rw [eq, place, Finset.card_map]

end RSGPaper.ColorRemovalPlants

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.ColorRemovalCounts

open RSGRecognition
open ColorRemovalRigidity
open ColorRemovalPlants

variable {t : ℕ}

def across (A B : Finset (Pos t)) (d : Pos t) : Finset (Pos t) :=
  A.filter fun x => x+d ∈ B

theorem across_card (A B : Finset (Pos t)) (d : Pos t) :
    (across A B d).card = (across B A d).card := by
  apply Finset.card_bij (fun x _ => x+d)
  · intro x inside
    obtain ⟨first,second⟩ := Finset.mem_filter.mp inside
    exact Finset.mem_filter.mpr ⟨second,by simpa only [cancel_twice,add_assoc,add_self,add_zero] using first⟩
  · intro x _ y _ equal
    exact add_right_cancel equal
  · intro y inside
    obtain ⟨first,second⟩ := Finset.mem_filter.mp inside
    have reverts : y+d+d = y := by rw [add_assoc,add_self,add_zero]
    exact ⟨y+d,Finset.mem_filter.mpr ⟨second,reverts.symm ▸ first⟩,reverts⟩

theorem across_bound (A B : Finset (Pos t)) (d : Pos t) : (across A B d).card ≤ B.card := by
  rw [across_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem split_overlap (A B : Finset (Pos t)) (disj : Disjoint A B) (d : Pos t) :
    overlap (A ∪ B) d = overlap A d + overlap B d + 2 * (across A B d).card := by
  classical
  have fmt :
      across (A ∪ B) (A ∪ B) d = (across A A d ∪ across A B d) ∪ (across B A d ∪ across B B d) := by
    ext x
    simp only [across,Finset.mem_filter,Finset.mem_union]
    tauto
  have disjTargets (X : Finset (Pos t)) : Disjoint (across X A d) (across X B d) :=
    Finset.disjoint_left.mpr fun x u v => (Finset.disjoint_left.mp disj)
      (Finset.mem_filter.mp u).2 (Finset.mem_filter.mp v).2
  have disjSources :
      Disjoint (across A A d ∪ across A B d) (across B A d ∪ across B B d) := by
    apply Finset.disjoint_left.mpr
    intro x fromA fromB
    have ha : x ∈ A := (Finset.mem_union.mp fromA).elim
      (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
    have hb : x ∈ B := (Finset.mem_union.mp fromB).elim
      (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
    exact (Finset.disjoint_left.mp disj) ha hb
  change (across (A ∪ B) (A ∪ B) d).card = (across A A d).card + (across B B d).card +
    2*(across A B d).card
  rw [fmt,Finset.card_union_of_disjoint disjSources,
    Finset.card_union_of_disjoint (disjTargets A),Finset.card_union_of_disjoint (disjTargets B),
    ← across_card A B d]
  omega

def differences (A : Finset (Pos t)) : Finset (Pos t) :=
  (A.product A).image fun p => p.1 + p.2

theorem differences_card (A : Finset (Pos t)) : (differences A).card ≤ A.card ^ 2 := by
  unfold differences
  have size : (A.product A).card = A.card * A.card := Finset.card_product A A
  exact Finset.card_image_le.trans (size.le.trans_eq (pow_two _).symm)

theorem diff_mem (A : Finset (Pos t)) (d : Pos t) :
    d ∈ differences A ↔ 0 < overlap A d := by
  rw [differences,Finset.mem_image,overlap,Finset.card_pos]
  constructor
  · rintro ⟨⟨x,y⟩,inside,eq⟩
    obtain ⟨hX,hY⟩ := Finset.mem_product.mp inside
    refine ⟨x,Finset.mem_filter.mpr ⟨hX,?_⟩⟩
    rwa [← eq,cancel_twice]
  · rintro ⟨x,inside⟩
    obtain ⟨first,second⟩ := Finset.mem_filter.mp inside
    exact ⟨(x,x+d),Finset.mem_product.mpr ⟨first,second⟩,cancel_twice x d⟩

theorem place_count (a : Pos t) (A : Finset (Pos t)) : (place a A).card = A.card := by
  rw [place,Finset.card_map]

def basisNumbers (t : ℕ) : Finset (Pos t) := Finset.univ.image basisDir

theorem basisNumbers_card (t : ℕ) : (basisNumbers t).card ≤ t :=
  Finset.card_image_le.trans_eq (by simp)

def forbidden (A : Finset (Pos t)) : Finset (Pos t) := insert 0 (differences A ∪ basisNumbers t)

theorem forbidden_card (A : Finset (Pos t)) : (forbidden A).card ≤ 1 + A.card ^ 2 + t := by
  have a := Finset.card_insert_le 0 (differences A ∪ basisNumbers t)
  have b := Finset.card_union_le (differences A) (basisNumbers t)
  have c := differences_card A
  have d := basisNumbers_card t
  unfold forbidden
  omega

theorem extend_of_fresh (A offsets : Finset (Pos t)) (a : Pos t) (newSmall : offsets.card ≤ 2)
    (fresh : ∀ o ∈ offsets, ∀ p ∈ A, a+o+p ∉ forbidden A) :
    let B := place a offsets
    Disjoint A B ∧ (A ∪ B).card = A.card + offsets.card ∧
      (∀ j : Fin t, overlap (A ∪ B) (basisDir j) = overlap A (basisDir j) + overlap offsets (basisDir j)) ∧
      (∀ d ≠ 0, d ∉ basisNumbers t → overlap offsets d = 0 → overlap A d ≤ 4 → overlap (A ∪ B) d ≤ 4) := by
  let B := place a offsets
  have clear (d : Pos t) (prohibited : d ∈ forbidden A) : ∀ x ∈ A, ∀ y ∈ B, x+y ≠ d := by
    intro x inA y inB eq
    obtain ⟨o,inO,rfl⟩ := (mem_place a offsets y).mp inB
    have key : a+o+x = d := (add_comm _ _).trans eq
    exact fresh o inO x inA (key.symm ▸ prohibited)
  have distinct : Disjoint A B := by
    apply placed_disjoint a offsets A
    intro o inO p inP eq
    exact fresh o inO p inP (eq.symm ▸ Finset.mem_insert_self _ _)
  refine ⟨distinct,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint distinct,place_count]
  · intro j
    have prohibited : basisDir j ∈ forbidden A :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rw [same_side A B _ (clear _ prohibited) distinct,same_anchor_overlap]
  · intro d nonzero notBasis oldOffset oldBound
    by_cases overlapOld : overlap A d = 0
    · have cardSmall : B.card ≤ 2 := (place_count a offsets).trans_le newSmall
      have acrossSize := (across_bound A B d).trans cardSmall
      rw [split_overlap A B distinct,overlapOld,same_anchor_overlap,oldOffset]
      omega
    · have positive : d ∈ differences A := (diff_mem A d).mpr (by omega)
      rw [same_side A B d (clear d (Finset.mem_insert_of_mem (Finset.mem_union_left _ positive))) distinct,
        same_anchor_overlap,oldOffset,add_zero]
      exact oldBound

theorem room_for_step (M : ℕ) (A offsets : Finset (Pos t)) (small : A.card ≤ M)
    (newSmall : offsets.card ≤ 2)
    (room : 2*M*(1+M^2+t) < Fintype.card (Pos t)) :
    offsets.card * A.card * (forbidden A).card < Fintype.card (Pos t) := by
  apply lt_of_le_of_lt _ room
  apply Nat.mul_le_mul (Nat.mul_le_mul newSmall small)
  have lower := Nat.pow_le_pow_left small 2
  have upper := forbidden_card A
  omega

end RSGPaper.ColorRemovalCounts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.ColorRemovalNumeric

open ColorRemovalPlants
open RSGRecognition
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericBits
open VIGSATParser (list_all_poly)

theorem admissible_correct (data : Data) (a : ℕ) :
    admissible data a = true ↔
      ∀ o ∈ data.1, ∀ p ∈ data.2.1, (a ^^^ o ^^^ p) ∉ data.2.2 := by
  simp [admissible,avoids,absent,List.all_eq_true]
  constructor
  · intro all o ho p hp found
    exact all o ho p hp _ found rfl
  · intro all o ho p hp z hz eq
    exact all o ho p hp (eq.symm ▸ hz)

theorem first_valid (x : Input) (existsGood : ∃ n < x.1.length, admissible x.2 n = true) :
    anchor x < x.1.length ∧ admissible x.2 (anchor x) = true := by
  obtain ⟨n,below,valid⟩ := existsGood
  have some : ∃ k ∈ List.range x.1.length, admissible x.2 k = true := ⟨n,List.mem_range.mpr below,valid⟩
  have bound : anchor x < (List.range x.1.length).length := List.findIdx_lt_length_of_exists some
  have good := ((List.findIdx_eq bound).mp (rfl : (List.range x.1.length).findIdx (admissible x.2) = anchor x)).1
  exact ⟨by simpa using bound,by simpa only [List.getElem_range] using good⟩

variable {t : ℕ}

def Codes (l : List ℕ) (S : Finset (Pos t)) : Prop :=
  ∀ z : ℕ, z ∈ l ↔ ∃ p ∈ S, z = vectorCode p

theorem anchor_correct (fuel : Word) (data : Data) (width : fuel.length = 2^t)
    (A O D : Finset (Pos t)) (placed : Codes data.2.1 A) (offsets : Codes data.1 O) (excluded : Codes data.2.2 D)
    (room : O.card*A.card*D.card < Fintype.card (Pos t)) :
    ∃ p : Pos t, anchor (fuel,data) = vectorCode p ∧ ∀ o ∈ O, ∀ a ∈ A, p+o+a ∉ D := by
  obtain ⟨p,available⟩ := fresh_anchor O A D room
  have good : admissible data (vectorCode p) = true := by
    apply (admissible_correct data _).mpr
    intro a hA b hB hD
    obtain ⟨o,inO,rfl⟩ := (offsets a).mp hA
    obtain ⟨x,inA,rfl⟩ := (placed b).mp hB
    obtain ⟨f,inD,eq⟩ := (excluded _).mp hD
    rw [← vectorCode_add, ← vectorCode_add] at eq
    exact available o inO x inA ((vectorCode_injective t eq).symm ▸ inD)
  have accept := first_valid (fuel,data) ⟨vectorCode p,(vectorCode_lt p).trans_eq width.symm,good⟩
  have fits : anchor (fuel,data) < 2^t := accept.1.trans_eq width
  obtain ⟨z,encoded⟩ := vectorCode_exists fits
  refine ⟨z,encoded.symm,?_⟩
  intro o inO a inA contrad
  have no := (admissible_correct data _).mp accept.2 _
    ((offsets _).mpr ⟨o,inO,rfl⟩) _ ((placed _).mpr ⟨a,inA,rfl⟩)
  rw [← encoded, ← vectorCode_add, ← vectorCode_add] at no
  exact no ((excluded _).mpr ⟨z+o+a,contrad,rfl⟩)

end RSGPaper.ColorRemovalNumeric

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.ColorRemovalNumericStep

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open ColorRemovalPlants
open ColorRemovalCounts
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericBits

variable {t : ℕ}

theorem sums_correct (list : List ℕ) (A : Finset (Pos t)) (codes : Codes list A) :
    Codes (sums list) (differences A) := by
  intro z
  constructor
  · intro member
    obtain ⟨⟨a,b⟩,inside,rfl⟩ := List.mem_map.mp member
    obtain ⟨aMem,bMem⟩ := List.mem_product.mp inside
    obtain ⟨x,xMem,rfl⟩ := (codes a).mp aMem
    obtain ⟨y,yMem,rfl⟩ := (codes b).mp bMem
    have sumMem : x+y ∈ differences A := Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨xMem,yMem⟩,rfl⟩
    exact ⟨x+y,sumMem,(vectorCode_add x y).symm⟩
  · rintro ⟨p,pMem,rfl⟩
    obtain ⟨⟨x,y⟩,inside,eq⟩ := Finset.mem_image.mp pMem
    obtain ⟨xMem,yMem⟩ := Finset.mem_product.mp inside
    have present : (vectorCode x,vectorCode y) ∈ list.product list :=
      List.mem_product.mpr ⟨(codes _).mpr ⟨x,xMem,rfl⟩,(codes _).mpr ⟨y,yMem,rfl⟩⟩
    refine List.mem_map.mpr ⟨(vectorCode x,vectorCode y),present,?_⟩
    change vectorCode x ^^^ vectorCode y = vectorCode p
    rw [← vectorCode_add,eq]

theorem excluded_correct (basis list : List ℕ) (A : Finset (Pos t))
    (bCode : Codes basis (basisNumbers t)) (aCode : Codes list A) :
    Codes (excluded basis list) (forbidden A) := by
  intro z
  simp only [excluded,List.mem_cons,List.mem_append,sums_correct list A aCode z,bCode z]
  constructor
  · rintro (rfl | ⟨p,mem,rfl⟩ | ⟨p,mem,rfl⟩)
    · exact ⟨0,Finset.mem_insert_self _ _,(vectorCode_zero t).symm⟩
    · exact ⟨p,Finset.mem_insert_of_mem (Finset.mem_union_left _ mem),rfl⟩
    · exact ⟨p,Finset.mem_insert_of_mem (Finset.mem_union_right _ mem),rfl⟩
  · rintro ⟨p,mem,rfl⟩
    rcases Finset.mem_insert.mp mem with rfl | remaining
    · exact Or.inl (vectorCode_zero t)
    · rcases Finset.mem_union.mp remaining with left | right
      · exact Or.inr (Or.inl ⟨p,left,rfl⟩)
      · exact Or.inr (Or.inr ⟨p,right,rfl⟩)

theorem placed_correct (a : Pos t) (list : List ℕ) (O : Finset (Pos t)) (oCode : Codes list O) :
    Codes (added (vectorCode a) list) (place a O) := by
  intro z
  constructor
  · intro member
    obtain ⟨b,bMem,eq⟩ := List.mem_map.mp member
    obtain ⟨o,oMem,rfl⟩ := (oCode _).mp bMem
    exact ⟨a+o,(mem_place a O _).mpr ⟨o,oMem,rfl⟩,
      eq.symm.trans (vectorCode_add a o).symm⟩
  · rintro ⟨p,pMem,rfl⟩
    obtain ⟨o,oMem,rfl⟩ := (mem_place a O _).mp pMem
    exact List.mem_map.mpr ⟨vectorCode o,(oCode _).mpr ⟨o,oMem,rfl⟩,(vectorCode_add a o).symm⟩

theorem plant_correct (fuel : Word) (basis values offsets : List ℕ) (width : fuel.length = 2^t)
    (A O : Finset (Pos t)) (bCode : Codes basis (basisNumbers t)) (aCode : Codes values A)
    (oCode : Codes offsets O) (room : O.card*A.card*(forbidden A).card < Fintype.card (Pos t)) :
    ∃ a : Pos t, Codes (plant (fuel,basis,values,offsets)) (A ∪ place a O) ∧
      ∀ o ∈ O, ∀ p ∈ A, a+o+p ∉ forbidden A := by
  obtain ⟨a,encoded,fresh⟩ := anchor_correct fuel (offsets,values,excluded basis values) width A O
    (forbidden A) aCode oCode (excluded_correct basis values A bCode aCode) room
  refine ⟨a,?_ ,fresh⟩
  intro z
  change z ∈ values ++ added (anchor (fuel,offsets,values,excluded basis values)) offsets ↔ _
  rw [encoded,List.mem_append,aCode z,placed_correct a offsets O oCode z]
  simp only [Finset.mem_union]
  aesop

end RSGPaper.ColorRemovalNumericStep

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.ColorRemovalSchedule

open RSGRecognition
open ColorRemovalRigidity
open ColorRemovalPlants
open ColorRemovalCounts

variable {t : ℕ}

theorem basis_nonzero (i : Fin t) : basisDir i ≠ 0 := by
  intro h
  have eq := congrFun h i
  have impossible : (1 : ZMod 2) = 0 := by simpa [basisDir] using eq
  exact one_ne_zero impossible

theorem basis_injective : Function.Injective (@basisDir t) := by
  intro i j same
  by_contra ne
  have eq := congrFun same i
  have impossible : (1 : ZMod 2) = 0 := by simpa [basisDir,ne] using eq
  exact one_ne_zero impossible

def pattern (step : Option (Fin t)) : Finset (Pos t) :=
  match step with
  | none => {0}
  | some j => {0,basisDir j}

theorem pattern_card (step : Option (Fin t)) :
    (pattern step).card = if step.isSome then 2 else 1 := by
  cases step with
  | none => simp [pattern]
  | some i => simp [pattern,Ne.symm (basis_nonzero i)]

theorem pattern_overlap (step : Option (Fin t)) (d : Pos t) (nonzero : d ≠ 0) :
    overlap (pattern step) d = if step.map basisDir = some d then 2 else 0 := by
  classical
  cases step with
  | none =>
    have empty : across ({0} : Finset (Pos t)) {0} d = ∅ := by
      ext x
      simp only [across,Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨rfl,h⟩
      exact nonzero (by simpa using h)
    change (across ({0} : Finset (Pos t)) {0} d).card = _
    simp [empty]
  | some i =>
    by_cases eq : basisDir i = d
    · subst d
      have complete : across (pattern (some i)) (pattern (some i)) (basisDir i) = pattern (some i) := by
        ext y
        simp only [across,Finset.mem_filter,and_iff_left_iff_imp]
        intro inside
        rcases Finset.mem_insert.mp inside with rfl | single
        · simp [pattern]
        · have same : y = basisDir i := Finset.mem_singleton.mp single
          simp [same,pattern,add_self]
      change (across (pattern (some i)) (pattern (some i)) (basisDir i)).card = _
      rw [complete,pattern_card]
      simp
    · have no : across (pattern (some i)) (pattern (some i)) d = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨first,second⟩ := Finset.mem_filter.mp hx
        simp only [pattern, Finset.mem_insert, Finset.mem_singleton] at first second
        rcases first with rfl | rfl
        · rcases second with z | z
          · exact nonzero (by simpa using z)
          · exact eq (by simpa using z.symm)
        · rcases second with z | z
          · have clash := congrArg (basisDir i + ·) z
            rw [cancel_twice,add_zero] at clash
            exact eq clash.symm
          · have clash := congrArg (basisDir i + ·) z
            rw [cancel_twice,add_self] at clash
            exact nonzero clash
      change (across (pattern (some i)) (pattern (some i)) d).card = _
      simp [no,eq]

theorem nonbasis_zero (step : Option (Fin t)) (d : Pos t) (hd : d ≠ 0) (other : d ∉ basisNumbers t) :
    overlap (pattern step) d = 0 := by
  rw [pattern_overlap step d hd]
  apply if_neg
  cases step with
  | none => simp
  | some i =>
    intro eq
    have value : basisDir i = d := Option.some.inj eq
    exact other (value ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))

def added (schedule : List (Option (Fin t))) : ℕ :=
  (schedule.map fun step => (pattern step).card).sum

def basisAdded (schedule : List (Option (Fin t))) (i : Fin t) : ℕ :=
  (schedule.map fun step => overlap (pattern step) (basisDir i)).sum

end RSGPaper.ColorRemovalSchedule

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.ColorRemovalNumericFold

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open ColorRemovalNumericStep
open ColorRemovalRigidity
open ColorRemovalPlants
open ColorRemovalCounts
open ColorRemovalSchedule
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

variable {t : ℕ}

theorem offsets_correct (step : Option (Fin t)) : Codes (offsets (encodeStep step)) (pattern step) := by
  intro z
  cases step with
  | none =>
    simp only [offsets,encodeStep,Bool.false_eq_true,if_false,pattern,List.mem_singleton,Finset.mem_singleton]
    rw [← vectorCode_zero t]
    simp
  | some i =>
    simp only [offsets,encodeStep,if_true,pattern,List.mem_cons,List.not_mem_nil,or_false,
      Finset.mem_insert,Finset.mem_singleton]
    rw [← vectorCode_zero t]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0,Or.inl rfl,rfl⟩
      · exact ⟨basisDir i,Or.inr rfl,rfl⟩
    · rintro ⟨p,(rfl | rfl),rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The deterministic scan implements the planting induction with its exact overlap counts. -/
theorem run_correct (fuel : Word) (width : fuel.length = 2^t) (basis : List ℕ)
    (basis_codes : Codes basis (basisNumbers t)) (M : ℕ)
    (room : 2*M*(1+M^2+t) < Fintype.card (Pos t))
    (A : Finset (Pos t)) (start : List ℕ) (start_codes : Codes start A)
    (schedule : List (Option (Fin t))) (fits : A.card + ColorRemovalSchedule.added schedule ≤ M)
    (limited : ∀ d ≠ 0, d ∉ basisNumbers t → overlap A d ≤ 4) :
    ∃ B : Finset (Pos t), Codes (run fuel basis start (schedule.map encodeStep)) B ∧ A ⊆ B ∧
      B.card = A.card + ColorRemovalSchedule.added schedule ∧
      (∀ i, overlap B (basisDir i) = overlap A (basisDir i) + basisAdded schedule i) ∧
      (∀ d ≠ 0, d ∉ basisNumbers t → overlap B d ≤ 4) := by
  induction schedule generalizing A start with
  | nil => exact ⟨A,start_codes,fun _ h => h,by simp [ColorRemovalSchedule.added],by simp [basisAdded],limited⟩
  | cons step rest ih =>
    have small : A.card ≤ M := (Nat.le_add_right _ _).trans fits
    have shape : (pattern step).card ≤ 2 := by rw [pattern_card]; split <;> decide
    have enough := room_for_step M A (pattern step) small shape room
    obtain ⟨a,next_codes,fresh⟩ := plant_correct fuel basis start (offsets (encodeStep step)) width
      A (pattern step) basis_codes start_codes (offsets_correct step) enough
    let next := A ∪ place a (pattern step)
    let values := ColorRemovalNumericStep.plant (fuel,basis,start,offsets (encodeStep step))
    obtain ⟨_,size,dirs,bound⟩ := extend_of_fresh A (pattern step) a shape fresh
    have next_fit : next.card + ColorRemovalSchedule.added rest ≤ M := by
      change next.card = A.card + (pattern step).card at size
      rw [size,add_assoc]
      exact fits
    have next_bound (d : Pos t) (nonzero : d ≠ 0) (other : d ∉ basisNumbers t) : overlap next d ≤ 4 :=
      bound d nonzero other (nonbasis_zero step d nonzero other) (limited d nonzero other)
    obtain ⟨B,output,subset,count,bases,valid⟩ := ih next values next_codes next_fit next_bound
    refine ⟨B,output,(Finset.subset_union_left (s₁ := A)).trans subset,?_,?_,valid⟩
    · rw [count,show next.card = A.card+(pattern step).card from size,add_assoc]
      rfl
    · intro i
      rw [bases i,show overlap next (basisDir i) = _ from dirs i,add_assoc]
      rfl

end RSGPaper.ColorRemovalNumericFold

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.ColorRemovalOverlapCriterion

open RSGRecognition
open ColorRemovalRigidity
open ColorRemovalCounts

variable {t : ℕ}

theorem zero_overlap (S : Finset (Pos t)) : overlap S 0 = S.card := by
  simp [overlap]

theorem overlap_criterion (S : Finset (Pos t)) (large : 2*(t+2) < S.card) (dim : 1 ≤ t)
    (named : ∀ i : Fin t, overlap S (basisDir i) = 2*(i.val+3))
    (others : ∀ d ≠ 0, d ∉ basisNumbers t → overlap S d ≤ 4) :
    IsolatedDirections S ∧ (∀ a, (∀ x, x+a ∈ S ↔ x ∈ S) → a = 0) := by
  have cap (i : Fin t) : 2*(i.val+3) ≤ 2*(t+2) := by have h := i.isLt; omega
  constructor
  · intro i a equal
    have ne : a ≠ 0 := by
      intro h
      rw [h,zero_overlap,named] at equal
      have upper := cap i
      omega
    by_cases basis : a ∈ basisNumbers t
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp basis
      rw [named,named] at equal
      have same : j = i := Fin.ext (by omega)
      rw [same]
    · have bound := others a ne basis
      rw [equal,named] at bound
      omega
  · intro a keeps
    have full : overlap S a = S.card := by
      unfold overlap
      have eq : (S.filter fun x => x+a ∈ S) = S := by
        ext x
        simp only [Finset.mem_filter,keeps,and_self]
      rw [eq]
    by_contra ne
    by_cases basis : a ∈ basisNumbers t
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp basis
      rw [named] at full
      have upper := cap i
      omega
    · have bound := others a ne basis
      rw [full] at bound
      omega

end RSGPaper.ColorRemovalOverlapCriterion

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.ColorRemovalPalette

open RSGRecognition
open ColorRemovalRigidity
open ColorRemovalCounts
open ColorRemovalSchedule
open ColorRemovalOverlapCriterion

variable {t : ℕ}

private theorem added_append (xs ys : List (Option (Fin t))) :
    added (xs++ys) = added xs + added ys := by
  simp [added,List.sum_append]

private theorem basisAdded_append (xs ys : List (Option (Fin t))) (i : Fin t) :
    basisAdded (xs++ys) i = basisAdded xs i + basisAdded ys i := by
  simp [basisAdded,List.sum_append]

private theorem added_repeat (j : Option (Fin t)) (n : ℕ) :
    added (List.replicate n j) = n * (pattern j).card := by
  induction n with
  | zero => simp [added,basisAdded]
  | succ n ih =>
    rw [List.replicate_succ]
    change (pattern j).card + added (List.replicate n j) = _
    rw [ih,Nat.succ_mul,add_comm]

private theorem basisAdded_repeat (j : Option (Fin t)) (i : Fin t) (n : ℕ) :
    basisAdded (List.replicate n j) i = n * overlap (pattern j) (basisDir i) := by
  induction n with
  | zero => simp [added,basisAdded]
  | succ n ih =>
    rw [List.replicate_succ]
    change overlap (pattern j) (basisDir i) + basisAdded (List.replicate n j) i = _
    rw [ih,Nat.succ_mul,add_comm]

theorem pairs_card_bound (indices : List (Fin t)) :
    added (pairs indices) ≤ (2*(t+2))*indices.length := by
  induction indices with
  | nil => simp [pairs,added]
  | cons i rest ih =>
    rw [pairs,List.flatMap_cons,added_append,added_repeat,pattern_card]
    change (i.val+3)*2 + added (pairs rest) ≤ 2*(t+2)*(rest.length+1)
    have above : (i.val+3)*2 ≤ 2*(t+2) := by have j := i.isLt; omega
    calc
      _ ≤ 2*(t+2) + (2*(t+2))*rest.length := Nat.add_le_add above ih
      _ = _ := by rw [Nat.mul_add (2*(t+2)) rest.length 1,Nat.mul_one,add_comm]

theorem basisAdded_pairs (indices : List (Fin t)) (i : Fin t) :
    basisAdded (pairs indices) i = (indices.map fun j => if j = i then 2*(i.val+3) else 0).sum := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    rw [pairs,List.flatMap_cons,basisAdded_append,basisAdded_repeat,
      pattern_overlap (some j) (basisDir i) (basis_nonzero i)]
    change (j.val+3) * (if some (basisDir j) = some (basisDir i) then 2 else 0) +
      basisAdded (pairs rest) i = _
    rw [ih,List.map_cons,List.sum_cons]
    by_cases equal : j = i
    · subst j
      simp [mul_comm]
    · have different : some (basisDir j) ≠ some (basisDir i) :=
        fun eq => equal (basis_injective (Option.some.inj eq))
      simp [different,equal]

private theorem list_sum_finRange (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,Fin.sum_univ_succ,ih]
    rfl

theorem basisAdded_all (i : Fin t) :
    basisAdded (pairs (List.finRange t)) i = 2*(i.val+3) := by
  rw [basisAdded_pairs,list_sum_finRange]
  simp

theorem basisAdded_le (schedule : List (Option (Fin t))) (i : Fin t) :
    basisAdded schedule i ≤ added schedule := by
  induction schedule with
  | nil => rfl
  | cons j rest ih =>
    change overlap (pattern j) (basisDir i) + basisAdded rest i ≤ (pattern j).card + added rest
    exact Nat.add_le_add (Finset.card_filter_le _ _) ih

end RSGPaper.ColorRemovalPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.ColorRemovalNumericPalette

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open ColorRemovalNumericFold
open ColorRemovalSchedule
open ColorRemovalPalette
open ColorRemovalRigidity
open ColorRemovalCounts
open ColorRemovalOverlapCriterion

variable {t : ℕ}

theorem decoded_of_codes (numbers : List ℕ) (S : Finset (Pos t)) (correct : Codes numbers S) :
    decoded t numbers = S := by
  ext p
  simp only [decoded,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [correct (vectorCode p)]
  constructor
  · rintro ⟨q,inS,eq⟩
    rwa [vectorCode_injective t eq]
  · intro inS
    exact ⟨p,inS,rfl⟩

private theorem singles {t : ℕ} (n : ℕ) (j : Fin t) :
    added (List.replicate n (none : Option (Fin t))) = n ∧
    basisAdded (List.replicate n none) j = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have distinct := basis_nonzero j
    have no : overlap (pattern (none : Option (Fin t))) (basisDir j) = 0 := by
      simpa using pattern_overlap (none : Option (Fin t)) (basisDir j) distinct
    rw [List.replicate_succ]
    change (pattern (none : Option (Fin t))).card + added (List.replicate n none) = n+1 ∧
      overlap (pattern (none : Option (Fin t))) (basisDir j) + basisAdded (List.replicate n none) j = 0
    rw [pattern_card,ih.1,ih.2,no]
    simp [add_comm]

theorem bins_correct {c M : ℕ} (fuel : Word) (basis : List ℕ) (wide : fuel.length = 2^t)
    (basis_codes : Codes basis (basisNumbers t)) (dimension : 1 ≤ t)
    (fits : 1+(2*(t+2))*t+c ≤ M) (room : 2*M*(1+M^2+t) < Fintype.card (Pos t)) :
    let S (i : Fin c) := decoded t (binLabels fuel basis (baseLabels fuel basis t) i.val)
    (∀ i, 0 ∈ S i) ∧ (∀ i, (S i).card ≤ M) ∧ Function.Injective (fun i => (S i).card) ∧
      (∀ i, IsolatedDirections (S i)) ∧
      ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0 := by
  let seed : Finset (Pos t) := {0}
  let schedule := pairs (List.finRange t)
  let base := baseLabels fuel basis t
  let last : Fin t := ⟨t-1,by omega⟩
  have seedCode : Codes [0] seed := by
    intro z
    simp [seed,vectorCode_zero]
  have small := pairs_card_bound (List.finRange t : List (Fin t))
  rw [List.length_finRange] at small
  have cap : 1+added schedule+c ≤ M := by
    change added schedule ≤ _ at small
    omega
  have seedZero (a : Pos t) (nonzero : a ≠ 0) : overlap seed a = 0 := by
    change overlap (pattern (none : Option (Fin t))) a = 0
    simpa using pattern_overlap (none : Option (Fin t)) a nonzero
  obtain ⟨baseSet,baseCode,holds,card0,basis0,other⟩ :=
    run_correct fuel wide basis basis_codes M room seed [0] seedCode schedule
      (by change 1+added schedule ≤ M; omega) (fun a nz _ => by rw [seedZero a nz]; decide)
  have lower : 2*(t+2) < baseSet.card := by
    have count := basisAdded_le schedule last
    have e : basisAdded schedule last = 2*(last.val+3) := basisAdded_all last
    rw [e] at count
    change 2*(t-1+3) ≤ added schedule at count
    change baseSet.card = 1+added schedule at card0
    omega
  let S (i : Fin c) := decoded t (binLabels fuel basis base i.val)
  have good (i : Fin c) : 0 ∈ S i ∧ (S i).card = baseSet.card+i.val+1 ∧ (S i).card ≤ M ∧
      IsolatedDirections (S i) ∧ ∀ a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a=0 := by
    let extra := List.replicate (i.val+1) (none : Option (Fin t))
    have exactSize : added extra = i.val+1 := (singles _ last).1
    have follow : baseSet.card+added extra ≤ M := by
      rw [exactSize,card0]
      change 1+added schedule+(i.val+1) ≤ M
      have h := i.isLt
      omega
    obtain ⟨out,codes,contains,card,counts,bounded⟩ :=
      run_correct fuel wide basis basis_codes M room baseSet base baseCode extra follow other
    have output : S i = out := by
      apply decoded_of_codes
      have description : extra.map encodeStep = List.replicate (i.val+1) (false,0) := by
        simp [extra,encodeStep]
      rwa [description] at codes
    have basisOut (j : Fin t) : overlap out (basisDir j) = 2*(j.val+3) := by
      rw [counts j,(singles (i.val+1) j).2,add_zero,basis0 j,seedZero _ (basis_nonzero j),zero_add]
      exact basisAdded_all j
    have above := lower.trans_le (Finset.card_le_card contains)
    obtain ⟨isolated,period⟩ := overlap_criterion out above dimension basisOut bounded
    rw [output]
    exact ⟨contains (holds (Finset.mem_singleton_self 0)),by rw [card,exactSize,add_assoc],
      card ▸ follow,isolated,period⟩
  refine ⟨fun i => (good i).1,fun i => (good i).2.2.1,?_,fun i => (good i).2.2.2.1,
    fun i => (good i).2.2.2.2⟩
  intro i j same
  change (S i).card = (S j).card at same
  rw [(good i).2.1,(good j).2.1] at same
  exact Fin.ext (by omega)

end RSGPaper.ColorRemovalNumericPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.ColorRemovalScale

open RSGRecognition
open ColorRemovalCounts
open ColorRemovalPalette

private theorem pow_mono {a b : ℕ} (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem pow_product {a b x y : ℕ} (ha : a ≤ 2^x) (hb : b ≤ 2^y) :
    a*b ≤ 2^(x+y) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private theorem pow_sum {a b x : ℕ} (ha : a ≤ 2^x) (hb : b ≤ 2^x) :
    a+b ≤ 2^(x+1) := by
  rw [pow_succ]
  have h := Nat.add_le_add ha hb
  omega

theorem quantitative (n b c : ℕ) (wide : 5 ≤ n) (bSmall : b ≤ 2^n) (cSmall : c ≤ 2^n) :
    let t := 16*n
    let M := 1+(2*(t+2))*t+c
    4*b*M < Fintype.card (Pos t) ∧ 2*M*(1+M^2+t) < Fintype.card (Pos t) := by
  let t := 16*n
  let M := 1+(2*(t+2))*t+c
  change 4*b*M < Fintype.card (Pos t) ∧ 2*M*(1+M^2+t) < Fintype.card (Pos t)
  have count : Fintype.card (Pos t) = 2^t := by simp [Pos,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have tBound : t ≤ 2^(n+4) := by
    have nBound : n ≤ 2^n := Nat.lt_two_pow_self.le
    change 16*n ≤ _
    rw [add_comm n 4]
    exact pow_product (by decide : (16 : ℕ) ≤ 2^4) nBound
  have tPlus : t+2 ≤ 2^(n+5) := by
    have two : (2 : ℕ) ≤ 2^(n+4) := by
      rw [← pow_one 2] at *
      exact pow_mono (by omega)
    exact pow_sum tBound two
  have markers := pow_product (pow_product (by decide : (2 : ℕ) ≤ 2^1) tPlus) tBound
  rw [show 1+(n+5)+(n+4) = 2*n+10 by omega] at markers
  have mBound : M ≤ 2^(2*n+12) := by
    have first : 1+(2*(t+2))*t ≤ 2^(2*n+11) :=
      pow_sum (Nat.one_le_pow _ _ (by decide)) markers
    have second := pow_sum first (cSmall.trans (pow_mono (by omega : n ≤ 2*n+11)))
    exact second
  have square : M^2 ≤ 2^(4*n+24) := by
    rw [pow_two,show 4*n+24 = (2*n+12)+(2*n+12) by omega]
    exact pow_product mBound mBound
  have expression : 1+M^2+t ≤ 2^(4*n+26) := by
    have half : 1+M^2 ≤ 2^(4*n+25) :=
      pow_sum (Nat.one_le_pow _ _ (by decide)) square
    exact pow_sum half (tBound.trans (pow_mono (by omega : n+4 ≤ 4*n+25)))
  have fibers := pow_product (pow_product (by decide : (4 : ℕ) ≤ 2^2) bSmall) mBound
  have forbidden := pow_product (pow_product (by decide : (2 : ℕ) ≤ 2^1) mBound) expression
  rw [count]
  constructor
  · apply fibers.trans_lt
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    change 2+n+(2*n+12) < 16*n
    omega
  · apply forbidden.trans_lt
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    change 1+(2*n+12)+(4*n+26) < 16*n
    omega

end RSGPaper.ColorRemovalScale

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalWordPlan

open RSGRecognition
open ChartNumericInput
open ColorRemovalCounts
open ColorRemovalNumeric
open ColorRemovalNumericPalette
open ColorRemovalGraph
open ColorRemovalScale
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

theorem basisCodes_correct (t : ℕ) : Codes (basisCodes t) (basisNumbers t) := by
  intro code
  constructor
  · intro mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨basisDir i,Finset.mem_image_of_mem _ (Finset.mem_univ _),rfl⟩
  · rintro ⟨p,inside,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    exact List.mem_map_of_mem (List.mem_finRange i)

theorem plants_correct (fuel : Word) (n b c : ℕ) (width : fuel.length = 2^(16*n))
    (wide : 5 ≤ n) (smallBase : b ≤ 2^n) (smallColors : c ≤ 2^n) :
    let t := 16*n
    let M := 1+(2*(t+2))*t+c
    let S := plants fuel t c
    2*b*M < Fintype.card (Pos t) ∧ (∀ i, 0 ∈ S i) ∧ (∀ i, (S i).card ≤ M) ∧
      Function.Injective (fun i => (S i).card) ∧ (∀ i, ColorRemovalRigidity.IsolatedDirections (S i)) ∧
      ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0 := by
  have ⟨fiber,room⟩ := quantitative n b c wide smallBase smallColors
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b (by decide : 2 ≤ 4))) fiber,?_⟩
  exact bins_correct fuel (basisCodes (16*n)) width (basisCodes_correct (16*n)) (by omega) le_rfl room

variable {U : Type} {c t : ℕ}

theorem numeric_color_removal_proved [Fintype U] (B : Palette U c) (fuel : Word) (n : ℕ)
    (wide : 5 ≤ n) (baseSize : Fintype.card U ≤ 2^n) (colors : c ≤ 2^n)
    (fuelSize : fuel.length = 2^(16*n)) (connectedBase : (baseGraph B).Connected)
    (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v) :
    let S := plants fuel (16*n) c
    (graph B S).Connected ∧
      ((baseGraph B).IsBipartite → (graph B S).IsBipartite ∧ NoNontrivialModule (graph B S)) ∧
      (∃ e : colored B × ColorRemovalGroup.SideAction (16*n) ≃* GraphAut (graph B S),
        ∀ p, (e p).val = p.2.on p.1.val) ∧
      ((∀ u v, ∃ π : colored B, π.val u = v) → IsVertexTransitive (graph B S)) ∧
      ∀ k : IndexKind, HasSystem (graph B S) k ↔
        ∃ σ : IdxType (baseGraph B) k → GraphAut (baseGraph B),
          IsSystem (baseGraph B) k σ ∧ ∀ a, (σ a).val ∈ colored B := by
  obtain ⟨gap,zero,sizes,distinct,isolated,period⟩ :=
    plants_correct fuel n (Fintype.card U) c fuelSize wide baseSize colors
  exact ColorRemovalExistence.from_labels B (plants fuel (16*n) c) _ (by omega)
    gap zero sizes distinct isolated period connectedBase neighbors

end RSGPaper.ColorRemovalWordPlan

end

theorem solution :
∀ {U : Type} {c : ℕ} [inst : Fintype U] (B : RSGPaper.ColorRemovalGraph.Palette U c) (fuel : RSGRecognition.Word)
  (n : ℕ),
  5 ≤ n →
    Fintype.card U ≤ 2 ^ n →
      c ≤ 2 ^ n →
        List.length fuel = 2 ^ (16 * n) →
          (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Connected →
            (∀ (u : U), ∃ (v : U), (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Adj u v) →
              have S := RSGPaper.ColorRemovalWordPlan.plants fuel (16 * n) c;
              (RSGPaper.ColorRemovalGraph.graph B S).Connected ∧
                ((RSGPaper.ColorRemovalAutomorphisms.baseGraph B).IsBipartite →
                    (RSGPaper.ColorRemovalGraph.graph B S).IsBipartite ∧
                      RSGPaper.NoNontrivialModule (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                  (∃ (e :
                      ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction (16 * n) ≃*
                        ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalGraph.graph B S))),
                      ∀ (p : ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction (16 * n)),
                        (e p).val = p.2.on p.1.val) ∧
                    ((∀ (u v : U), ∃ (π : ↥(RSGPaper.ColorRemovalAction.colored B)), π.val u = v) →
                        RSGPaper.IsVertexTransitive (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                      ∀ (k : RSGPaper.IndexKind),
                        RSGPaper.HasSystem (RSGPaper.ColorRemovalGraph.graph B S) k ↔
                          ∃ (σ :
                            RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k →
                              ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalAutomorphisms.baseGraph B))),
                            RSGPaper.IsSystem (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k σ ∧
                              ∀ (a : RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k),
                                ↑(σ a) ∈ RSGPaper.ColorRemovalAction.colored B := by
  exact RSGPaper.ColorRemovalWordPlan.numeric_color_removal_proved
#print axioms solution
