-- Prove2me | solution 1 for ErdosRubinTaylor.core_dc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:50:47.834505+00:00
-- url     : https://prove2.me/submissions/e242d72b-2b4a-44d7-8cbb-3b4b44f130fd

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Theorems.hex_ed.hex_f5.Thm_ErdosRubinTaylor_sconn_of_two_conn
public import Theorems.hex_bf.hex_f6.Thm_BrooksTheorem_Aux_Proper_mono
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
public import Theorems.hex_98.hex_d2.Thm_BrooksTheorem_brooks
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_99.hex_8b.Thm_ErdosRubinTaylor_connected_iff_sconn
public import Theorems.hex_1a.hex_ce.Thm_ErdosRubinTaylor_dIn_diff_single
public import Theorems.hex_18.hex_4b.Thm_ErdosRubinTaylor_degree_induce
public import Theorems.hex_e5.hex_f0.Thm_ErdosRubinTaylor_slack_colour
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution {C : Type*} [Nonempty C] (G : SimpleGraph V) (S : Set V)
    (h3 : 3 ≤ S.ncard) (h2 : ∀ x ∈ S, (G.induce (S \ {x})).Connected)
    (hK : ¬ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hC : ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n)) : DCIn C G S := by
  classical
  have h2' : ∀ x ∈ S, SConn G (S \ {x}) := fun x hx => connected_iff_sconn.1 (h2 x hx)
  have hS := sconn_of_two_conn h3 h2'
  intro L hL
  by_cases hw : ∃ w ∈ S, dIn G S w < (L w).card
  · obtain ⟨w, hwS, hw⟩ := hw
    exact slack_colour G S hS hwS L hL hw
  push Not at hw
  have heq : ∀ v ∈ S, (L v).card = dIn G S v := fun v hv => le_antisymm (hw v hv) (hL v hv)
  by_cases h2a : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ ¬ L u ⊆ L v
  · obtain ⟨u, huS, v, hvS, huv, hsub⟩ := h2a
    obtain ⟨c, hcu, hcv⟩ := Finset.not_subset.1 hsub
    set L' : V → Finset C := fun x => if G.Adj u x then (L x).erase c else L x with hL'
    have hvS' : v ∈ S \ {u} := ⟨hvS, fun h => G.ne_of_adj huv (Set.mem_singleton_iff.1 h).symm⟩
    obtain ⟨f, hf1, hf2⟩ := slack_colour G (S \ {u}) (h2' u huS) hvS' L' (by
      intro x hx
      have hd := dIn_diff_single G huS x
      have hx' := heq x hx.1
      by_cases hux : G.Adj u x
      · have := pred_card_le_card_erase (s := L x) (a := c)
        simp only [hL', hux, ite_true]
        simp only [hux.symm, ite_true] at hd
        omega
      · have hxu : ¬ G.Adj x u := fun h => hux h.symm
        simp only [hL', hux, ite_false]
        simp only [hxu, ite_false] at hd
        omega) (by
      have hd := dIn_diff_single G huS v
      simp only [huv.symm, ite_true] at hd
      simp only [hL', huv, ite_true, Finset.erase_eq_of_notMem hcv]
      have := heq v hvS
      omega)
    refine ⟨Function.update f u c, ?_, ?_⟩
    · intro x hx
      by_cases hxu : x = u
      · subst hxu; simpa using hcu
      · rw [Function.update_of_ne hxu]
        have := hf1 x ⟨hx, hxu⟩
        simp only [hL'] at this
        split_ifs at this
        · exact Finset.mem_of_mem_erase this
        · exact this
    · have hgood : ∀ x ∈ S, x ≠ u → G.Adj u x → c ≠ f x := by
        intro x hx hxu hux h
        have := hf1 x ⟨hx, hxu⟩
        simp only [hL', hux, ite_true] at this
        exact (Finset.notMem_erase c (L x)) (h ▸ this)
      intro x hx y hy hxy
      by_cases hxu : x = u
      · subst hxu
        have hyx : y ≠ x := fun h => G.loopless.irrefl _ (h ▸ hxy)
        rw [Function.update_self, Function.update_of_ne hyx]
        exact hgood y hy hyx hxy
      · by_cases hyu : y = u
        · subst hyu
          rw [Function.update_self, Function.update_of_ne hxu]
          exact (hgood x hx hxu hxy.symm).symm
        · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
          exact hf2 x ⟨hx, hxu⟩ y ⟨hy, hyu⟩ hxy
  · push Not at h2a
    obtain ⟨s0, hs0⟩ := hS.1
    have hall : ∀ v ∈ S, L v = L s0 := by
      intro v hv
      have key : ∀ w, Relation.ReflTransGen (adjIn G S) s0 w → L w = L s0 := by
        intro w hw
        induction hw with
        | refl => rfl
        | tail _ hbc ih =>
          rw [← ih]
          exact (Finset.Subset.antisymm (h2a _ hbc.1 _ hbc.2.1 hbc.2.2)
            (h2a _ hbc.2.1 _ hbc.1 hbc.2.2.symm)).symm
      exact key v (hS.rtg hs0 hv)
    set k := (L s0).card
    have hdeg : ∀ v : S, (G.induce S).degree v = k := by
      intro v
      rw [degree_induce, ← heq v v.2, hall v v.2]
    have hconnS : (G.induce S).Connected := connected_iff_sconn.2 hS
    have hne : G.induce S ≠ ⊤ := by
      intro htop
      apply hK
      intro x hx y hy hxy
      have : (⊤ : SimpleGraph S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        simp only [top_adj, ne_eq, Subtype.mk.injEq]; exact hxy
      rw [← htop] at this
      exact this
    have hcol := BrooksTheorem.brooks (G.induce S) hconnS hne hC
    have hmax : (G.induce S).maxDegree ≤ k :=
      maxDegree_le_of_forall_degree_le _ _ (fun v => (hdeg v).le)
    obtain ⟨col⟩ := hcol.mono hmax
    let e : Fin k ≃ L s0 := (L s0).equivFin.symm
    refine ⟨fun v => if h : v ∈ S then (e (col ⟨v, h⟩)).1 else Classical.arbitrary C, ?_, ?_⟩
    · intro v hv
      simp only [hv, ↓reduceDIte]
      rw [hall v hv]; exact (e _).2
    · intro x hx y hy hxy
      simp only [hx, hy, ↓reduceDIte]
      intro h
      have := col.valid (show (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      exact this (e.injective (Subtype.ext h))
end ErdosRubinTaylor
