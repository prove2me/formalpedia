-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_exists_rep_priv
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:17.554685+00:00
-- url     : https://prove2.me/submissions/21e52b66-1507-4793-91cf-11786b8e593a

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    ∃ R_rep : Finset (Finset V),
      R_rep ⊆ Q_L_priv lt ∧
      R_rep.card = (H_L lt).card ∧
      ∀ q₁ ∈ R_rep, ∀ q₂ ∈ R_rep, hingeEdgeSet lt q₁ = hingeEdgeSet lt q₂ → q₁ = q₂ := by
  classical
  have hex : ∀ e ∈ H_L lt, ∃ q ∈ Q_L_priv lt, e ∈ hingeEdgeSet lt q := fun e he =>
    Finset.mem_biUnion.mp he
  let pick : Sym2 V → Finset V := fun e =>
    if h : e ∈ H_L lt then Classical.choose (hex e h) else ∅
  have hpick_spec : ∀ e (he : e ∈ H_L lt),
      pick e ∈ Q_L_priv lt ∧ hingeEdgeSet lt (pick e) = {e} := by
    intro e he
    have hsp := Classical.choose_spec (hex e he)
    have hp : pick e = Classical.choose (hex e he) := by simp [pick, he]
    rw [hp]
    refine ⟨hsp.1, ?_⟩
    have hcard1 : (hingeEdgeSet lt (Classical.choose (hex e he))).card = 1 :=
      card_hingeEdgeSet (Q_L_subset_singleSources lt (Q_L_priv_subset lt hsp.1))
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard1
    have hmem : e ∈ ({e0} : Finset (Sym2 V)) := he0 ▸ hsp.2
    have he_eq : e = e0 := Finset.mem_singleton.mp hmem
    rw [he0, he_eq]
  let R_rep : Finset (Finset V) := (H_L lt).image pick
  have hpick_inj : Set.InjOn pick (H_L lt : Set (Sym2 V)) := by
    intro e₁ h1 e₂ h2 hEq
    have h1' : e₁ ∈ H_L lt := Finset.mem_coe.mp h1
    have h2' : e₂ ∈ H_L lt := Finset.mem_coe.mp h2
    have hs1 := (hpick_spec e₁ h1').2
    have hs2 := (hpick_spec e₂ h2').2
    rw [hEq] at hs1
    exact Finset.singleton_injective (hs1.symm.trans hs2)
  refine ⟨R_rep, ?_, Finset.card_image_of_injOn hpick_inj, ?_⟩
  · intro q hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    exact (hpick_spec e he).1
  · intro q₁ h1 q₂ h2 hEq
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h2
    have hs1 := (hpick_spec e₁ he₁).2
    have hs2 := (hpick_spec e₂ he₂).2
    have he12 : e₁ = e₂ := Finset.singleton_injective (hs1.symm.trans (hEq.trans hs2))
    rw [he12]
