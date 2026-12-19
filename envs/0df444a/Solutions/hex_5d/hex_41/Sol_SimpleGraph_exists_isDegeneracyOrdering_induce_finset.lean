-- Prove2me | solution 1 for SimpleGraph.exists_isDegeneracyOrdering_induce_finset
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:29.170828+00:00
-- url     : https://prove2.me/submissions/0bea07a2-10ef-4618-b143-cad80f0bebc3

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}
theorem solution {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ ord : Fin n ≃ (S : Set V), (G.induce (S : Set V)).IsDegeneracyOrdering d ord := by
  intro n
  induction n with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    have : IsEmpty ((∅ : Finset V) : Set V) := by rw [Finset.coe_empty]; infer_instance
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) _, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro S hS
    classical
    obtain ⟨v, hvS, hdeg⟩ := h (S : Set V) S.finite_toSet (Finset.card_pos.mp (by omega))
    have hvFin : v ∈ S := hvS
    let S' : Finset V := S.erase v
    obtain ⟨ord', hord'⟩ := ih S' (by rw [Finset.card_erase_of_mem hvFin, hS]; omega)
    let f : Fin (m + 1) → (S : Set V) :=
      Fin.lastCases ⟨v, hvFin⟩ fun k ↦ ⟨(ord' k).1, Finset.mem_of_mem_erase (ord' k).2⟩
    have hf_last : f (Fin.last m) = ⟨v, hvFin⟩ := Fin.lastCases_last
    have hf_cast : ∀ k : Fin m, (f k.castSucc).1 = (ord' k).1 := fun k ↦ by simp [f]
    have hf_inj : Function.Injective f := by
      refine Fin.lastCases ?_ (fun k₁ ↦ ?_)
      · refine Fin.lastCases (fun _ ↦ rfl) fun k₂ heq ↦ ?_
        exact ((Finset.mem_erase.mp (ord' k₂).2).1
          (by simpa [hf_last, hf_cast] using congrArg Subtype.val heq.symm)).elim
      · refine Fin.lastCases (fun heq ↦ ?_) fun k₂ heq ↦ ?_
        · exact ((Finset.mem_erase.mp (ord' k₁).2).1
            (by simpa [hf_last, hf_cast] using congrArg Subtype.val heq)).elim
        · exact congrArg Fin.castSucc <| ord'.injective <|
            Subtype.ext (by simpa [hf_cast] using congrArg Subtype.val heq)
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hwS⟩
      by_cases hwv : w = v
      · exact ⟨Fin.last m, by rw [hf_last]; exact Subtype.ext hwv.symm⟩
      · have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwv, hwS⟩
        refine ⟨Fin.castSucc (ord'.symm ⟨w, hwS'⟩), Subtype.ext ?_⟩
        rw [hf_cast]
        exact congrArg Subtype.val (ord'.apply_symm_apply ⟨w, hwS'⟩)
    let ord : Fin (m + 1) ≃ (S : Set V) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord_last : (ord (Fin.last m)).1 = v := by change (f (Fin.last m)).1 = v; rw [hf_last]
    have hord_cast : ∀ k : Fin m, (ord k.castSucc).1 = (ord' k).1 := hf_cast
    refine ⟨ord, Fin.lastCases ?_ (fun k ↦ ?_)⟩
    · have hsub :
          (fun j : Fin (m + 1) ↦ (ord j).1) ''
            ({j : Fin (m + 1) | j < Fin.last m ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1))) ⊆
          {w ∈ (S : Set V) | G.Adj v w} := by
        rintro _ ⟨j, ⟨_, hadj⟩, rfl⟩
        exact ⟨(ord j).2, (hord_last ▸ hadj : G.Adj (ord j).1 v).symm⟩
      calc ({j : Fin (m + 1) | j < Fin.last m ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1))).ncard
          = ((fun j : Fin (m + 1) ↦ (ord j).1) ''
              ({j : Fin (m + 1) | j < Fin.last m ∧
                (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1)))).ncard
            := (Set.ncard_image_of_injective _ (Subtype.val_injective.comp ord.injective)).symm
        _ ≤ {w ∈ (S : Set V) | G.Adj v w}.ncard :=
            Set.ncard_le_ncard hsub (S.finite_toSet.subset fun _ hw ↦ hw.1)
        _ ≤ d := hdeg
    · have heq :
          ({j : Fin (m + 1) | j < Fin.castSucc k ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.castSucc k))} : Set (Fin (m + 1))) =
            Fin.castSucc ''
              ({j : Fin m | j < k ∧
                (G.induce (S' : Set V)).Adj (ord' j) (ord' k)} : Set (Fin m)) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Set.mem_ofPred_eq, Set.mem_image, Fin.castSucc_ne_last, and_false,
            exists_false, iff_false, not_and]
          exact fun hlt _ ↦ (not_lt_of_ge (Fin.le_last k.castSucc)) hlt
        · refine ⟨fun ⟨hjlt, hadj⟩ ↦ ⟨j', ⟨Fin.castSucc_lt_castSucc_iff.mp hjlt, ?_⟩, rfl⟩, ?_⟩
          · change G.Adj (ord' j').1 (ord' k).1
            rw [← hord_cast j', ← hord_cast k]; exact hadj
          · rintro ⟨j'', ⟨hjlt, hadj⟩, heq'⟩
            obtain rfl : j'' = j' := Fin.castSucc_injective m heq'
            refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, ?_⟩
            change G.Adj (ord j''.castSucc).1 (ord k.castSucc).1
            rw [hord_cast j'', hord_cast k]; exact hadj
      rw [heq, Set.ncard_image_of_injective _ (Fin.castSucc_injective m)]
      exact hord' k
