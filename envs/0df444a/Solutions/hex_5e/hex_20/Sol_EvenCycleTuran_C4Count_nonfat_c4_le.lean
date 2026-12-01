-- Prove2me | solution 1 for EvenCycleTuran.C4Count.nonfat_c4_le
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:09:35.715364+00:00
-- url     : https://prove2.me/submissions/ad5894a8-f60e-407e-8971-8c109cf9d4ba

import Definitions.hex_8e.hex_74.Def_EvenCycleTuran_C4Count_Setting
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

set_option maxHeartbeats 450000
open Finset SimpleGraph Filter Topology
namespace EvenCycleTuran.C4Count

/-- §4.1, p. 12: the number of non-fat C₄'s of a C₂ₖ-free graph on `n` vertices is at most
C(k−1,2)·C(n,2). -/
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) (hG : (cycleGraph (2 * k)).Free G) :
    nonFatC4Count G k ≤ (k - 1).choose 2 * (Fintype.card V).choose 2 := by
  classical
  let U : Finset G.Subgraph := Finset.univ.filter (fun K => IsC4 K ∧ ¬ IsFatC4 G k K)
  let S : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2
  let B (A : Finset V) := if (commonNbrs G A).card < k then (commonNbrs G A).powersetCard 2 else ∅
  let R : Finset (Σ _ : Finset V, Finset V) := S.sigma B
  have quad : ∀ i j : Fin 4, i ≠ j → ¬ (cycleGraph 4).Adj i j →
      ((Finset.univ : Finset (Fin 4)).filter (fun x => x ≠ i ∧ x ≠ j)).card = 2 ∧
      ∀ p q : Fin 4, (cycleGraph 4).Adj p q ↔
        ((p = i ∨ p = j) ∧ q ≠ i ∧ q ≠ j) ∨ ((q = i ∨ q = j) ∧ p ≠ i ∧ p ≠ j) := by decide
  have enc (K : U) : ∃ t : R,
      (∀ x : V, x ∈ K.1.verts ↔ x ∈ t.1.1 ∨ x ∈ t.1.2) ∧
      (∀ x y : V, K.1.Adj x y ↔ (x ∈ t.1.1 ∧ y ∈ t.1.2) ∨ (y ∈ t.1.1 ∧ x ∈ t.1.2)) := by
    obtain ⟨hC,hN⟩ := (Finset.mem_filter.mp K.2).2
    obtain ⟨e⟩ := hC
    have hh : ¬ ∀ u ∈ K.1.verts, ∀ v ∈ K.1.verts, u ≠ v → ¬ K.1.Adj u v → IsFatPair G k u v :=
      fun h => hN ⟨⟨e⟩,h⟩
    push Not at hh
    obtain ⟨u,hu,v,hv,huv,hn,hnf⟩ := hh
    let i := e.symm ⟨u,hu⟩
    let j := e.symm ⟨v,hv⟩
    let f (z : Fin 4) : V := (e z).1
    have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
    have hi : f i = u := congrArg Subtype.val (e.apply_symm_apply ⟨u,hu⟩)
    have hj : f j = v := congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
    have hij : i ≠ j := fun h => huv (hi.symm.trans ((congrArg f h).trans hj))
    have ha (p q : Fin 4) : K.1.Adj (f p) (f q) ↔ (cycleGraph 4).Adj p q := e.map_rel_iff
    have hij' : ¬ (cycleGraph 4).Adj i j := fun h => hn (by simpa only [hi,hj] using (ha i j).2 h)
    obtain ⟨hc,hs⟩ := quad i j hij hij'
    let A : Finset V := {u,v}
    let C : Finset (Fin 4) := Finset.univ.filter (fun z => z ≠ i ∧ z ≠ j)
    let D : Finset V := C.image f
    have hcardA : A.card = 2 := Finset.card_pair_eq_two_iff.mpr huv
    have hcardD : D.card = 2 := by rw [show D = C.image f from rfl,Finset.card_image_of_injective _ hf]; exact hc
    have hA (z : Fin 4) : f z ∈ A ↔ z = i ∨ z = j := by
      simp only [A,Finset.mem_insert,Finset.mem_singleton,← hi,← hj,hf.eq_iff]
    have hD (z : Fin 4) : f z ∈ D ↔ z ≠ i ∧ z ≠ j := by
      simp [D,C,hf.eq_iff]
    have hDK : D ⊆ commonNbrs G A := by
      intro q hq
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
      have hz := (hD z).mp (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
      simp only [commonNbrs,Finset.mem_filter,Finset.mem_univ,true_and]
      intro r hr
      have h := (show r = u ∨ r = v by simpa [A] using hr)
      rcases h with rfl | rfl
      · rw [← hi]
        exact K.1.adj_sub ((ha i z).2 ((hs i z).2 (Or.inl ⟨Or.inl rfl,hz⟩)))
      · rw [← hj]
        exact K.1.adj_sub ((ha j z).2 ((hs j z).2 (Or.inl ⟨Or.inr rfl,hz⟩)))
    have hN : (commonNbrs G A).card < k := by
      have hcd : commonNbrs G A = G.neighborFinset u ∩ G.neighborFinset v := by
        ext w
        simp [commonNbrs,A,SimpleGraph.mem_neighborFinset]
      rw [hcd]
      exact Nat.lt_of_not_ge (fun h => hnf ⟨huv,h⟩)
    have hR : (⟨A,D⟩ : Σ _ : Finset V, Finset V) ∈ R := by
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcardA⟩,
        by simp only [B,if_pos hN]; exact Finset.mem_powersetCard.mpr ⟨hDK,hcardD⟩⟩
    refine ⟨⟨⟨A,D⟩,hR⟩,?_,?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨z,hz⟩ := e.surjective ⟨x,hx⟩
        have hx' : f z = x := congrArg Subtype.val hz
        rw [← hx',hA,hD]
        tauto
      · rintro (hx | hx)
        · rcases (show x=u ∨ x=v by simpa [A] using hx) with rfl | rfl
          · exact hu
          · exact hv
        · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
          exact (e z).2
    · have quad' (p q : Fin 4) : K.1.Adj (f p) (f q) ↔
          (f p ∈ A ∧ f q ∈ D) ∨ (f q ∈ A ∧ f p ∈ D) := by
        rw [ha,hA,hD,hA,hD]
        exact hs p q
      have hLift (x : V) (hx : x ∈ A ∨ x ∈ D) : ∃ z, f z = x := by
        rcases hx with hx | hx
        · rcases (show x=u ∨ x=v by simpa [A] using hx) with rfl | rfl
          · exact ⟨i,hi⟩
          · exact ⟨j,hj⟩
        · obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hx
          exact ⟨z,hz⟩
      intro x y
      constructor
      · intro h
        obtain ⟨p,hp⟩ := e.surjective ⟨x,K.1.edge_vert h⟩
        obtain ⟨q,hq⟩ := e.surjective ⟨y,K.1.edge_vert h.symm⟩
        have hp' : f p = x := congrArg Subtype.val hp
        have hq' : f q = y := congrArg Subtype.val hq
        exact hp' ▸ hq' ▸ (quad' p q).1 (by rwa [hp',hq'])
      · intro h
        have hx : x ∈ A ∨ x ∈ D := by tauto
        have hy : y ∈ A ∨ y ∈ D := by tauto
        obtain ⟨p,rfl⟩ := hLift x hx
        obtain ⟨q,rfl⟩ := hLift y hy
        exact (quad' p q).2 h
  let f (K : U) : R := (enc K).choose
  have hf : Function.Injective f := by
    intro K L he
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · ext x
      rw [(enc K).choose_spec.1 x,(enc L).choose_spec.1 x]
      change _ ∨ _ ↔ _ ∨ _
      simp only [show (enc K).choose = (enc L).choose from he]
    · ext x y
      rw [(enc K).choose_spec.2 x y,(enc L).choose_spec.2 x y]
      simp only [show (enc K).choose = (enc L).choose from he]
  have hcard : U.card ≤ R.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  change U.card ≤ _
  refine hcard.trans ?_
  calc
    R.card = ∑ A ∈ S, (B A).card := Finset.card_sigma _ _
    _ ≤ ∑ _ ∈ S, (k-1).choose 2 := by
      apply Finset.sum_le_sum
      intro A hA
      by_cases h : (commonNbrs G A).card < k
      · simpa only [B,if_pos h,Finset.card_powersetCard] using
          Nat.choose_le_choose 2 (show (commonNbrs G A).card ≤ k-1 by omega)
      · simp [B,h]
    _ = _ := by simp [S,Finset.card_powersetCard,Nat.mul_comm]


end EvenCycleTuran.C4Count
