-- Prove2me | solution 1 for P06_ExactAndSplitEndpointBoundResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T13:31:44.758588+00:00
-- url     : https://prove2.me/submissions/35e836be-1078-4198-9c38-f8e98351455a

import Definitions.hex_f2.hex_56.Def_P06_ExactAndSplitEndpointBoundStatement

set_option autoImplicit false

open TreewidthEncoding

theorem solution
    {V E L R S CL CR CS : Type*} {k s : Nat}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (source target : E → V) (witness : Fin k → E)
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (hExact : TreewidthEncoding.PairWidth.ExactAndProjection source target encoded)
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (leftInputPort leftOutputPort : Fin k → L) (rightEndpointPort : Fin k → R)
    (inputFor : (Fin k → Bool) → V → Bool)
    (hLeft : ∀ x i, inputFor x (source (witness i)) = true)
    (hRight : ∀ x i, inputFor x (target (witness i)) = x i)
    (readInput : (L → Bool) → (R → Bool) → V → Bool)
    (readOutput : (L → Bool) → (R → Bool) → E → Bool)
    (hSound : ∀ l r, splitCNFSat leftClauses rightClauses separatorClauses l r →
      encoded (readInput l r) (readOutput l r))
    (hComplete : ∀ inp out, encoded inp out → ∃ l r,
      splitCNFSat leftClauses rightClauses separatorClauses l r ∧ readInput l r = inp)
    (hLeftPort : ∀ l r i,
      readInput l r (source (witness i)) = l (leftInputPort i))
    (hRightPort : ∀ l r i,
      readInput l r (target (witness i)) = r (rightEndpointPort i))
    (hOutputPort : ∀ l r i,
      readOutput l r (witness i) = l (leftOutputPort i))
    (hBag : Fintype.card S + Fintype.card CS ≤ s) :
    P06_ExactAndSplitEndpointBoundStatement source target witness encoded hExact
      leftClauses rightClauses separatorClauses leftInputPort leftOutputPort
      rightEndpointPort inputFor hLeft hRight readInput readOutput hSound hComplete
      hLeftPort hRightPort hOutputPort hBag := by
  change k ≤ s
  apply and_projected_endpoint_count_le_separator_bits
    leftClauses rightClauses separatorClauses
    (fun l i => l (leftInputPort i))
    (fun l i => l (leftOutputPort i))
    (fun r i => r (rightEndpointPort i))
  · intro l r hsat
    funext i
    have hand := (hExact (readInput l r) (readOutput l r)).mp (hSound l r hsat) (witness i)
    simpa only [hLeftPort, hRightPort, hOutputPort] using hand
  · intro x
    let inp := inputFor x
    let out : E → Bool := fun e => inp (source e) && inp (target e)
    have hencoded : encoded inp out := (hExact inp out).mpr (fun _ => rfl)
    obtain ⟨l, r, hsat, hin⟩ := hComplete inp out hencoded
    refine ⟨l, r, hsat, ?_, ?_⟩
    · funext i
      have h := congrFun hin (source (witness i))
      rw [hLeftPort] at h
      simpa [inp, hLeft] using h
    · funext i
      have h := congrFun hin (target (witness i))
      rw [hRightPort] at h
      simpa [inp, hRight] using h
  · exact hBag

theorem contract
    {V E L R S CL CR CS : Type*} {k s : Nat}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (source target : E → V) (witness : Fin k → E)
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (hExact : TreewidthEncoding.PairWidth.ExactAndProjection source target encoded)
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (leftInputPort leftOutputPort : Fin k → L) (rightEndpointPort : Fin k → R)
    (inputFor : (Fin k → Bool) → V → Bool)
    (hLeft : ∀ x i, inputFor x (source (witness i)) = true)
    (hRight : ∀ x i, inputFor x (target (witness i)) = x i)
    (readInput : (L → Bool) → (R → Bool) → V → Bool)
    (readOutput : (L → Bool) → (R → Bool) → E → Bool)
    (hSound : ∀ l r, splitCNFSat leftClauses rightClauses separatorClauses l r →
      encoded (readInput l r) (readOutput l r))
    (hComplete : ∀ inp out, encoded inp out → ∃ l r,
      splitCNFSat leftClauses rightClauses separatorClauses l r ∧ readInput l r = inp)
    (hLeftPort : ∀ l r i,
      readInput l r (source (witness i)) = l (leftInputPort i))
    (hRightPort : ∀ l r i,
      readInput l r (target (witness i)) = r (rightEndpointPort i))
    (hOutputPort : ∀ l r i,
      readOutput l r (witness i) = l (leftOutputPort i))
    (hBag : Fintype.card S + Fintype.card CS ≤ s) :
    P06_ExactAndSplitEndpointBoundStatement source target witness encoded hExact
      leftClauses rightClauses separatorClauses leftInputPort leftOutputPort
      rightEndpointPort inputFor hLeft hRight readInput readOutput hSound hComplete
      hLeftPort hRightPort hOutputPort hBag :=
  _root_.solution source target witness encoded hExact leftClauses rightClauses
    separatorClauses leftInputPort leftOutputPort rightEndpointPort inputFor
    hLeft hRight readInput readOutput hSound hComplete hLeftPort hRightPort
    hOutputPort hBag

#check _root_.solution
#print axioms _root_.solution
#print axioms contract
