-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.modConductance_values_near_half_infinite
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:21:14.641727+00:00
-- url     : https://prove2.me/submissions/7ac981d3-ee49-4cda-96a7-196d75c9e34d

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem eb_eq_sum (S T : Finset V) :
    edgesBetween G S T = ∑ u ∈ S, (T.filter (fun v => G.Adj u v)).card := by
  unfold edgesBetween
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.card_filter]

theorem eb_symm (S T : Finset V) : edgesBetween G S T = edgesBetween G T S := by
  unfold edgesBetween
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp; simp at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _ q _ h; simp [Prod.ext_iff] at h ⊢; exact ⟨h.2, h.1⟩
  · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩; simp at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩

theorem degree_split (S : Finset V) (u : V) :
    G.degree u = (S.filter (fun v => G.Adj u v)).card + (Sᶜ.filter (fun v => G.Adj u v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact (Finset.sum_add_sum_compl S _).symm

theorem vol_split (S : Finset V) : vol G S = edgesBetween G S S + edgesBetween G S Sᶜ := by
  rw [eb_eq_sum, eb_eq_sum, ← Finset.sum_add_distrib]
  unfold vol
  exact Finset.sum_congr rfl (fun u _ => degree_split G S u)

theorem vol_compl_split (S : Finset V) :
    vol G Sᶜ = edgesBetween G Sᶜ Sᶜ + edgesBetween G S Sᶜ := by
  have h := vol_split G Sᶜ
  rw [compl_compl, eb_symm G Sᶜ S] at h
  exact h

theorem vol_add_compl (S : Finset V) : vol G S + vol G Sᶜ = 2 * numEdges G := by
  unfold vol numEdges
  rw [Finset.sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges]

theorem mem_properSets (S : Finset V) : S ∈ properSets V ↔ S.Nonempty ∧ S ≠ univ := by
  simp [properSets]

theorem cond_le (S : Finset V) (hS : S ∈ properSets V) : conductance G ≤ condSet G S := by
  unfold conductance
  rw [dif_pos ⟨S, hS⟩]
  exact Finset.inf'_le _ hS

theorem cond_exists (h : (properSets V).Nonempty) :
    ∃ S ∈ properSets V, conductance G = condSet G S := by
  unfold conductance
  rw [dif_pos h]
  obtain ⟨S, hS, e⟩ := Finset.exists_mem_eq_inf' h (condSet G)
  exact ⟨S, hS, e⟩

theorem le_cond (h : (properSets V).Nonempty) (c : ℚ)
    (hc : ∀ S ∈ properSets V, c ≤ condSet G S) : c ≤ conductance G := by
  unfold conductance
  rw [dif_pos h]
  exact (Finset.le_inf'_iff h _).mpr hc

theorem cond_of_empty (h : ¬ (properSets V).Nonempty) : conductance G = 0 := by
  unfold conductance
  rw [dif_neg h]

end BL
end BassanSimonSkermanSpiro2026

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

section Iso

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]

theorem vol_iso (φ : G ≃g H) (S : Finset V) :
    vol H (S.map φ.toEquiv.toEmbedding) = vol G S := by
  unfold vol
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro v _
  exact φ.degree_eq v

theorem eb_iso (φ : G ≃g H) (S T : Finset V) :
    edgesBetween H (S.map φ.toEquiv.toEmbedding) (T.map φ.toEquiv.toEmbedding)
      = edgesBetween G S T := by
  rw [eb_eq_sum, eb_eq_sum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro v _
  have h : H.Adj (φ u) (φ v) ↔ G.Adj u v := φ.map_rel_iff
  simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, h]

theorem compl_map_equiv (e : V ≃ W) (S : Finset V) :
    (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem proper_iso (e : V ≃ W) (S : Finset V) (hS : S ∈ properSets V) :
    S.map e.toEmbedding ∈ properSets W := by
  rw [mem_properSets] at hS ⊢
  refine ⟨Finset.map_nonempty.mpr hS.1, ?_⟩
  intro h
  apply hS.2
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hx : e x ∈ S.map e.toEmbedding := by rw [h]; exact Finset.mem_univ _
  simpa using hx

theorem condSet_iso (φ : G ≃g H) (S : Finset V) :
    condSet H (S.map φ.toEquiv.toEmbedding) = condSet G S := by
  unfold condSet
  rw [compl_map_equiv, eb_iso G H φ, vol_iso G H φ, vol_iso G H φ]

theorem cond_iso_le (φ : G ≃g H) : conductance H ≤ conductance G := by
  by_cases h : (properSets V).Nonempty
  · obtain ⟨S, hS, e⟩ := cond_exists G h
    rw [e, ← condSet_iso G H φ S]
    exact cond_le H _ (proper_iso φ.toEquiv S hS)
  · have h' : ¬ (properSets W).Nonempty := by
      rintro ⟨T, hT⟩
      exact h ⟨_, proper_iso φ.symm.toEquiv T hT⟩
    rw [cond_of_empty G h, cond_of_empty H h']

theorem conductance_iso (φ : G ≃g H) : conductance G = conductance H :=
  le_antisymm (cond_iso_le H G φ.symm) (cond_iso_le G H φ)

end Iso

section Value

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem isCondValue_of (hcard : 2 ≤ Fintype.card V) (hG : NoIsolated G) :
    IsConductanceValue (conductance G) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm.toEmbedding
  let φ : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  refine ⟨Fintype.card V, G', inferInstance, hcard, ?_, ?_⟩
  · intro i
    have h2 := hG (e.symm i)
    rw [SimpleGraph.degree_pos_iff_exists_adj] at h2 ⊢
    obtain ⟨w, hw⟩ := h2
    refine ⟨e w, ?_⟩
    show G.Adj (e.symm i) (e.symm (e w))
    simpa using hw
  · exact conductance_iso G' G φ

end Value

end BL
end BassanSimonSkermanSpiro2026

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

section Gen

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem eb_eq_zero (S T : Finset V) (h : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    edgesBetween G S T = 0 := by
  unfold edgesBetween
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, v⟩ hp
  rw [Finset.mem_product] at hp
  exact h u hp.1 v hp.2

theorem vol_pos (hG : NoIsolated G) (S : Finset V) (hS : S.Nonempty) : 0 < vol G S := by
  obtain ⟨v, hv⟩ := hS
  unfold vol
  exact lt_of_lt_of_le (hG v)
    (Finset.single_le_sum (f := fun v => G.degree v) (fun _ _ => Nat.zero_le _) hv)

theorem compl_nonempty_of (S : Finset V) (hS : S ≠ univ) : Sᶜ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hS
  ext x
  have : x ∉ Sᶜ := by rw [h]; exact Finset.notMem_empty x
  simpa using this

theorem min_vol_pos (hG : NoIsolated G) (S : Finset V) (hS : S ∈ properSets V) :
    0 < min (vol G S) (vol G Sᶜ) := by
  rw [mem_properSets] at hS
  have h1 := vol_pos G hG S hS.1
  have h2 := vol_pos G hG Sᶜ (compl_nonempty_of S hS.2)
  omega

theorem min_vol_le (S : Finset V) : min (vol G S) (vol G Sᶜ) ≤ numEdges G := by
  have := vol_add_compl G S
  omega

theorem le_condSet (hG : NoIsolated G) (S : Finset V) (hS : S ∈ properSets V) (c : ℚ)
    (h : c * ((min (vol G S) (vol G Sᶜ) : ℕ) : ℚ) ≤ edgesBetween G S Sᶜ) : c ≤ condSet G S := by
  unfold condSet
  rw [← Nat.cast_min, le_div_iff₀ (by exact_mod_cast min_vol_pos G hG S hS)]
  exact h

theorem one_le_condSet_of_indep (hG : NoIsolated G) (S : Finset V) (hS : S ∈ properSets V)
    (h : edgesBetween G S S = 0) : 1 ≤ condSet G S := by
  apply le_condSet G hG S hS
  have hv := vol_split G S
  rw [h, zero_add] at hv
  rw [one_mul]
  exact_mod_cast (by omega : min (vol G S) (vol G Sᶜ) ≤ edgesBetween G S Sᶜ)

theorem one_le_condSet_of_indep_compl (hG : NoIsolated G) (S : Finset V) (hS : S ∈ properSets V)
    (h : edgesBetween G Sᶜ Sᶜ = 0) : 1 ≤ condSet G S := by
  apply le_condSet G hG S hS
  have hv := vol_compl_split G S
  rw [h, zero_add] at hv
  rw [one_mul]
  exact_mod_cast (by omega : min (vol G S) (vol G Sᶜ) ≤ edgesBetween G S Sᶜ)

end Gen

/-! ### The double-hub graph -/

/-- Vertices: a side (`Bool`) and a role: hub, one of `p` middle vertices, one of `a` leaves. -/
abbrev DV (p a : ℕ) := Bool × (Unit ⊕ Fin p ⊕ Fin a)

/-- A hub is joined to every middle vertex and to the leaves on its own side. -/
def dsRel (p a : ℕ) (x y : DV p a) : Prop :=
  match x.2, y.2 with
  | .inl _, .inr (.inl _) => True
  | .inl _, .inr (.inr _) => x.1 = y.1
  | _, _ => False

instance dsRelDec (p a : ℕ) : DecidableRel (dsRel p a) := by
  intro x y
  unfold dsRel
  split <;> infer_instance

def DS (p a : ℕ) : SimpleGraph (DV p a) := SimpleGraph.fromRel (dsRel p a)

instance dsDec (p a : ℕ) : DecidableRel (DS p a).Adj := fromRelDecidable (dsRel p a)

variable {p a : ℕ}

theorem ds_adj (x y : DV p a) :
    (DS p a).Adj x y ↔ x ≠ y ∧ (dsRel p a x y ∨ dsRel p a y x) :=
  SimpleGraph.fromRel_adj _ _ _

theorem ds_adj_hub (x y : DV p a) (h : (DS p a).Adj x y) :
    x.2 = Sum.inl () ∨ y.2 = Sum.inl () := by
  rw [ds_adj] at h
  rcases x with ⟨b, (u | k | l)⟩ <;> rcases y with ⟨b', (u' | k' | l')⟩ <;>
    simp [dsRel] at h ⊢

theorem ds_sum (F : DV p a → ℕ) :
    ∑ v, F v = ∑ b : Bool, (F (b, Sum.inl ()) + (∑ k : Fin p, F (b, Sum.inr (Sum.inl k))
      + ∑ l : Fin a, F (b, Sum.inr (Sum.inr l)))) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

theorem ds_deg_hub (b : Bool) : (DS p a).degree (b, Sum.inl ()) = 2 * p + a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, ds_sum]
  cases b <;> simp [ds_adj, dsRel] <;> omega

theorem ds_deg_mid (b : Bool) (k : Fin p) : (DS p a).degree (b, Sum.inr (Sum.inl k)) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, ds_sum]
  simp [ds_adj, dsRel]

theorem ds_deg_leaf (b : Bool) (l : Fin a) : (DS p a).degree (b, Sum.inr (Sum.inr l)) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, ds_sum]
  simp [ds_adj, dsRel]

theorem ds_vol_univ : vol (DS p a) univ = 8 * p + 4 * a := by
  unfold vol
  rw [ds_sum]
  simp [ds_deg_hub, ds_deg_mid, ds_deg_leaf]
  omega

theorem ds_numEdges : numEdges (DS p a) = 4 * p + 2 * a := by
  have h := vol_add_compl (DS p a) univ
  rw [ds_vol_univ] at h
  simp [vol] at h
  omega

theorem ds_cut (S : Finset (DV p a)) (b : Bool) (h1 : ((b, Sum.inl ()) : DV p a) ∈ S)
    (h2 : ((!b, Sum.inl ()) : DV p a) ∉ S) : 2 * p ≤ edgesBetween (DS p a) S Sᶜ := by
  have hc : (Finset.univ : Finset (Bool × Fin p)).card = 2 * p := by simp
  rw [← hc]
  unfold edgesBetween
  apply Finset.card_le_card_of_injOn (fun w : Bool × Fin p =>
    if ((w.1, Sum.inr (Sum.inl w.2)) : DV p a) ∈ S then
      (((w.1, Sum.inr (Sum.inl w.2)) : DV p a), ((!b, Sum.inl ()) : DV p a))
    else (((b, Sum.inl ()) : DV p a), ((w.1, Sum.inr (Sum.inl w.2)) : DV p a)))
  · rintro ⟨c, k⟩ -
    by_cases hw : ((c, Sum.inr (Sum.inl k)) : DV p a) ∈ S
    · simp [hw, h2, ds_adj, dsRel]
    · simp [hw, h1, ds_adj, dsRel]
  · rintro ⟨c, k⟩ - ⟨c', k'⟩ - h
    by_cases hw : ((c, Sum.inr (Sum.inl k)) : DV p a) ∈ S <;>
      by_cases hw' : ((c', Sum.inr (Sum.inl k')) : DV p a) ∈ S <;>
      simp [hw, hw'] at h ⊢ <;> exact h

def dsFlip (p a : ℕ) : DV p a ≃ DV p a where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

def dsFlipIso (p a : ℕ) : DS p a ≃g DS p a where
  toEquiv := dsFlip p a
  map_rel_iff' := by
    intro x y
    rcases x with ⟨b, (u | k | l)⟩ <;> rcases y with ⟨b', (u' | k' | l')⟩ <;>
      simp [dsFlip, ds_adj, dsRel]

def dsS0 (p a : ℕ) : Finset (DV p a) := univ.filter (fun v => v.1 = true)

theorem dsS0_map : (dsS0 p a).map (dsFlipIso p a).toEquiv.toEmbedding = (dsS0 p a)ᶜ := by
  ext x
  rcases x with ⟨b, r⟩
  simp [dsS0, Finset.mem_map_equiv, dsFlipIso, dsFlip]

theorem dsS0_vol : vol (DS p a) (dsS0 p a) = numEdges (DS p a) ∧
    vol (DS p a) (dsS0 p a)ᶜ = numEdges (DS p a) := by
  have h1 := vol_iso (DS p a) (DS p a) (dsFlipIso p a) (dsS0 p a)
  rw [dsS0_map] at h1
  have h2 := vol_add_compl (DS p a) (dsS0 p a)
  omega

theorem dsS0_cut : edgesBetween (DS p a) (dsS0 p a) (dsS0 p a)ᶜ = 2 * p := by
  have hc : (dsS0 p a)ᶜ = univ.filter (fun v : DV p a => v.1 = false) := by
    ext x; simp [dsS0]
  rw [eb_eq_sum, hc]
  unfold dsS0
  rw [Finset.sum_filter, ds_sum]
  simp only [Finset.filter_filter, Finset.card_filter, ds_sum]
  simp [ds_adj, dsRel]
  omega

theorem ds_noIso (hp : 1 ≤ p) : NoIsolated (DS p a) := by
  rintro ⟨b, (⟨⟩ | k | l)⟩
  · rw [ds_deg_hub]; omega
  · rw [ds_deg_mid]; omega
  · rw [ds_deg_leaf]; omega

theorem dsS0_proper : dsS0 p a ∈ properSets (DV p a) := by
  rw [mem_properSets]
  refine ⟨⟨(true, Sum.inl ()), by simp [dsS0]⟩, ?_⟩
  intro h
  have : ((false, Sum.inl ()) : DV p a) ∈ dsS0 p a := by rw [h]; exact Finset.mem_univ _
  simp [dsS0] at this

theorem ds_hub_cases (x : DV p a) (h : x.2 = Sum.inl ()) :
    x = (true, Sum.inl ()) ∨ x = (false, Sum.inl ()) := by
  rcases x with ⟨b, r⟩
  simp only at h
  subst h
  cases b <;> simp

theorem ds_lower (hp : 1 ≤ p) (S : Finset (DV p a)) (hS : S ∈ properSets (DV p a)) :
    (p : ℚ) / (2 * p + a) ≤ condSet (DS p a) S := by
  have hG := ds_noIso (a := a) hp
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have ha' : (0 : ℚ) ≤ a := by positivity
  have hc1 : (p : ℚ) / (2 * p + a) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have key : ∀ b : Bool, ((b, Sum.inl ()) : DV p a) ∈ S → ((!b, Sum.inl ()) : DV p a) ∉ S →
      (p : ℚ) / (2 * p + a) ≤ condSet (DS p a) S := by
    intro b hb1 hb2
    apply le_condSet _ hG S hS
    have h1 := ds_cut S b hb1 hb2
    have h2 := min_vol_le (DS p a) S
    rw [ds_numEdges] at h2
    have h2' : ((min (vol (DS p a) S) (vol (DS p a) Sᶜ) : ℕ) : ℚ) ≤ 4 * p + 2 * a := by
      exact_mod_cast h2
    have h1' : (2 * p : ℚ) ≤ edgesBetween (DS p a) S Sᶜ := by exact_mod_cast h1
    calc (p : ℚ) / (2 * p + a) * ((min (vol (DS p a) S) (vol (DS p a) Sᶜ) : ℕ) : ℚ)
        ≤ (p : ℚ) / (2 * p + a) * (4 * p + 2 * a) := by gcongr
      _ = 2 * p := by field_simp; ring
      _ ≤ _ := h1'
  by_cases ht : ((true, Sum.inl ()) : DV p a) ∈ S <;>
    by_cases hf : ((false, Sum.inl ()) : DV p a) ∈ S
  · refine hc1.trans (one_le_condSet_of_indep_compl _ hG S hS (eb_eq_zero _ _ _ ?_))
    intro u hu v hv hadj
    rw [Finset.mem_compl] at hu hv
    rcases ds_adj_hub u v hadj with h | h
    · rcases ds_hub_cases u h with h | h <;> subst h <;> contradiction
    · rcases ds_hub_cases v h with h | h <;> subst h <;> contradiction
  · exact key true ht (by simpa using hf)
  · exact key false hf (by simpa using ht)
  · refine hc1.trans (one_le_condSet_of_indep _ hG S hS (eb_eq_zero _ _ _ ?_))
    intro u hu v hv hadj
    rcases ds_adj_hub u v hadj with h | h
    · rcases ds_hub_cases u h with h | h <;> subst h <;> contradiction
    · rcases ds_hub_cases v h with h | h <;> subst h <;> contradiction

theorem ds_conductance (hp : 1 ≤ p) : conductance (DS p a) = (p : ℚ) / (2 * p + a) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have ha' : (0 : ℚ) ≤ a := by positivity
  apply le_antisymm
  · refine (cond_le _ _ dsS0_proper).trans (le_of_eq ?_)
    unfold condSet
    rw [dsS0_cut, dsS0_vol.1, dsS0_vol.2, ds_numEdges, min_self]
    push_cast
    field_simp
    ring
  · exact le_cond _ ⟨_, dsS0_proper⟩ _ (ds_lower hp)

theorem ds_value (hp : 1 ≤ p) : IsConductanceValue ((p : ℚ) / (2 * p + a)) := by
  rw [← ds_conductance (a := a) hp]
  apply isCondValue_of _ _ (ds_noIso hp)
  simp [Fintype.card_prod, Fintype.card_sum]

theorem value_zero : IsConductanceValue 0 := by
  refine ⟨4, SimpleGraph.fromRel (fun i j : Fin 4 => i.val / 2 = j.val / 2), inferInstance,
    by norm_num, ?_, ?_⟩
  · unfold NoIsolated
    decide +kernel
  · unfold conductance properSets condSet edgesBetween vol
    decide +kernel

theorem conductance_values_le_half' (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) :
    IsConductanceValue q := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact value_zero
  · have hn : 0 < q.num := Rat.num_pos.mpr h
    obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = q.num := ⟨q.num.toNat, Int.toNat_of_nonneg hn.le⟩
    have hq : q = (p : ℚ) / (q.den : ℚ) := by
      rw [show (p : ℚ) = ((p : ℤ) : ℚ) by norm_cast, hp]
      exact (Rat.num_div_den q).symm
    have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have h2 : 2 * p ≤ q.den := by
      have h3 : (p : ℚ) / q.den ≤ 1 / 2 := hq ▸ h1
      rw [div_le_div_iff₀ hd (by norm_num)] at h3
      exact_mod_cast (by linarith : (2 * p : ℚ) ≤ q.den)
    have hp1 : 1 ≤ p := by omega
    have h4 := ds_value (p := p) (a := q.den - 2 * p) hp1
    rw [hq]
    convert h4 using 2
    push_cast [Nat.cast_sub h2]
    ring

end BL
end BassanSimonSkermanSpiro2026

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

section ModGen

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_modSets (S : Finset V) :
    S ∈ modSets G ↔ 0 < vol G S ∧ vol G S < vol G univ := by
  simp [modSets]

theorem vol_univ_eq (S : Finset V) : vol G univ = vol G S + vol G Sᶜ := by
  unfold vol
  rw [Finset.sum_add_sum_compl]

theorem vol_univ_eq_two : vol G univ = 2 * numEdges G := by
  unfold vol numEdges
  rw [G.sum_degrees_eq_twice_card_edges]

theorem mod_le (S : Finset V) (hS : S ∈ modSets G) : modConductance G ≤ modCondSet G S := by
  unfold modConductance
  rw [dif_pos ⟨S, hS⟩]
  exact Finset.inf'_le _ hS

theorem mod_exists (h : (modSets G).Nonempty) :
    ∃ S ∈ modSets G, modConductance G = modCondSet G S := by
  unfold modConductance
  rw [dif_pos h]
  obtain ⟨S, hS, e⟩ := Finset.exists_mem_eq_inf' h (modCondSet G)
  exact ⟨S, hS, e⟩

theorem le_mod (h : (modSets G).Nonempty) (c : ℚ)
    (hc : ∀ S ∈ modSets G, c ≤ modCondSet G S) : c ≤ modConductance G := by
  unfold modConductance
  rw [dif_pos h]
  exact (Finset.le_inf'_iff h _).mpr hc

theorem mod_of_empty (h : ¬ (modSets G).Nonempty) : modConductance G = 0 := by
  unfold modConductance
  rw [dif_neg h]

/-- Lower bound for `modCondSet` on a set of `modSets`. -/
theorem le_modCondSet (S : Finset V) (hS : S ∈ modSets G) (c : ℚ)
    (h : c * ((vol G S : ℚ) * vol G Sᶜ) ≤ (edgesBetween G S Sᶜ : ℚ) * numEdges G) :
    c ≤ modCondSet G S := by
  rw [mem_modSets] at hS
  have h1 := vol_univ_eq G S
  have hx : (0 : ℚ) < vol G S := by exact_mod_cast hS.1
  have hy : (0 : ℚ) < vol G Sᶜ := by exact_mod_cast (by omega : 0 < vol G Sᶜ)
  unfold modCondSet
  rw [le_div_iff₀ (mul_pos hx hy)]
  exact h

theorem half_le_mod_of_indep (S : Finset V) (hS : S ∈ modSets G)
    (h : edgesBetween G S S = 0) : 1 / 2 ≤ modCondSet G S := by
  apply le_modCondSet G S hS
  have hv := vol_split G S
  rw [h, zero_add] at hv
  have h2 := vol_add_compl G S
  have hy : (vol G Sᶜ : ℚ) ≤ 2 * numEdges G := by exact_mod_cast (by omega : vol G Sᶜ ≤ 2 * numEdges G)
  have hx : (0 : ℚ) ≤ vol G S := by positivity
  rw [← hv]
  nlinarith [mul_le_mul_of_nonneg_left hy hx]

theorem half_le_mod_of_indep_compl (S : Finset V) (hS : S ∈ modSets G)
    (h : edgesBetween G Sᶜ Sᶜ = 0) : 1 / 2 ≤ modCondSet G S := by
  apply le_modCondSet G S hS
  have hv := vol_compl_split G S
  rw [h, zero_add] at hv
  have h2 := vol_add_compl G S
  have hy : (vol G S : ℚ) ≤ 2 * numEdges G := by exact_mod_cast (by omega : vol G S ≤ 2 * numEdges G)
  have hx : (0 : ℚ) ≤ vol G Sᶜ := by positivity
  rw [← hv]
  nlinarith [mul_le_mul_of_nonneg_left hy hx]

/-- `vol S * vol Sᶜ ≤ e(G)^2`. -/
theorem vol_mul_le (S : Finset V) :
    (vol G S : ℚ) * vol G Sᶜ ≤ (numEdges G : ℚ) * numEdges G := by
  have h2 := vol_add_compl G S
  have h2' : (vol G S : ℚ) + vol G Sᶜ = 2 * numEdges G := by exact_mod_cast h2
  nlinarith [sq_nonneg ((vol G S : ℚ) - vol G Sᶜ)]

end ModGen

section ModIso

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]

theorem vol_univ_iso (φ : G ≃g H) : vol H univ = vol G univ := by
  rw [← vol_iso G H φ univ, Finset.map_univ_equiv]

theorem numEdges_iso (φ : G ≃g H) : numEdges H = numEdges G := by
  have h1 := vol_univ_eq_two G
  have h2 := vol_univ_eq_two H
  have h3 := vol_univ_iso G H φ
  omega

theorem modSets_iso (φ : G ≃g H) (S : Finset V) (hS : S ∈ modSets G) :
    S.map φ.toEquiv.toEmbedding ∈ modSets H := by
  rw [mem_modSets] at hS ⊢
  rw [vol_iso G H φ, vol_univ_iso G H φ]
  exact hS

theorem modCondSet_iso (φ : G ≃g H) (S : Finset V) :
    modCondSet H (S.map φ.toEquiv.toEmbedding) = modCondSet G S := by
  unfold modCondSet
  rw [compl_map_equiv, eb_iso G H φ, vol_iso G H φ, vol_iso G H φ, numEdges_iso G H φ]

theorem mod_iso_le (φ : G ≃g H) : modConductance H ≤ modConductance G := by
  by_cases h : (modSets G).Nonempty
  · obtain ⟨S, hS, e⟩ := mod_exists G h
    rw [e, ← modCondSet_iso G H φ S]
    exact mod_le H _ (modSets_iso G H φ S hS)
  · have h' : ¬ (modSets H).Nonempty := by
      rintro ⟨T, hT⟩
      exact h ⟨_, modSets_iso H G φ.symm T hT⟩
    rw [mod_of_empty G h, mod_of_empty H h']

theorem modConductance_iso (φ : G ≃g H) : modConductance G = modConductance H :=
  le_antisymm (mod_iso_le H G φ.symm) (mod_iso_le G H φ)

end ModIso

section ModValue

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem isModCondValue_of (hcard : 2 ≤ Fintype.card V) (hG : NoIsolated G) :
    IsModConductanceValue (modConductance G) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm.toEmbedding
  let φ : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  refine ⟨Fintype.card V, G', inferInstance, hcard, ?_, ?_⟩
  · intro i
    have h2 := hG (e.symm i)
    rw [SimpleGraph.degree_pos_iff_exists_adj] at h2 ⊢
    obtain ⟨w, hw⟩ := h2
    refine ⟨e w, ?_⟩
    show G.Adj (e.symm i) (e.symm (e w))
    simpa using hw
  · exact modConductance_iso G' G φ

end ModValue

end BL
end BassanSimonSkermanSpiro2026

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

section ModIndep

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem modSets_compl (S : Finset V) (hS : S ∈ modSets G) : Sᶜ ∈ modSets G := by
  rw [mem_modSets] at hS ⊢
  have h := vol_univ_eq G S
  omega

theorem modCondSet_compl (S : Finset V) : modCondSet G Sᶜ = modCondSet G S := by
  unfold modCondSet
  rw [compl_compl, eb_symm G Sᶜ S, mul_comm (vol G Sᶜ : ℚ)]

theorem mod_ge_of_indep (S : Finset V) (hS : S ∈ modSets G) (h : edgesBetween G S S = 0) :
    (numEdges G : ℚ) / (2 * numEdges G - 1) ≤ modCondSet G S := by
  apply le_modCondSet G S hS
  have hv := vol_split G S
  rw [h, zero_add] at hv
  have h2 := vol_add_compl G S
  rw [mem_modSets] at hS
  have hm : (1 : ℚ) ≤ numEdges G := by exact_mod_cast (by omega : 1 ≤ numEdges G)
  have hy : (vol G Sᶜ : ℚ) ≤ 2 * numEdges G - 1 := by
    have h3 : vol G Sᶜ + 1 ≤ 2 * numEdges G := by omega
    have h4 : ((vol G Sᶜ + 1 : ℕ) : ℚ) ≤ ((2 * numEdges G : ℕ) : ℚ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  have hx : (0 : ℚ) ≤ vol G S := by positivity
  have hc : (numEdges G : ℚ) / (2 * numEdges G - 1) * vol G Sᶜ ≤ numEdges G := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  rw [← hv]
  calc (numEdges G : ℚ) / (2 * numEdges G - 1) * ((vol G S : ℚ) * vol G Sᶜ)
      = (vol G S : ℚ) * ((numEdges G : ℚ) / (2 * numEdges G - 1) * vol G Sᶜ) := by ring
    _ ≤ (vol G S : ℚ) * numEdges G := by gcongr

theorem mod_ge_of_indep_compl (S : Finset V) (hS : S ∈ modSets G)
    (h : edgesBetween G Sᶜ Sᶜ = 0) :
    (numEdges G : ℚ) / (2 * numEdges G - 1) ≤ modCondSet G S := by
  rw [← modCondSet_compl]
  exact mod_ge_of_indep G Sᶜ (modSets_compl G S hS) h

theorem mod_eq_of_indep_one (S : Finset V) (h : edgesBetween G S S = 0) (h1 : vol G S = 1) :
    modCondSet G S = (numEdges G : ℚ) / (2 * numEdges G - 1) := by
  have hv := vol_split G S
  rw [h, zero_add] at hv
  have h2 := vol_add_compl G S
  have hy : (vol G Sᶜ : ℚ) = 2 * numEdges G - 1 := by
    have h3 : vol G Sᶜ + 1 = 2 * numEdges G := by omega
    have h4 : ((vol G Sᶜ + 1 : ℕ) : ℚ) = ((2 * numEdges G : ℕ) : ℚ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  unfold modCondSet
  rw [hy, ← hv, h1]
  simp

end ModIndep

/-! ### Stars -/

/-- The star `K_{1,t}` with centre `none`. -/
def starG (t : ℕ) : SimpleGraph (Option (Fin t)) :=
  SimpleGraph.fromRel (fun x _ => x = none)

instance starDec (t : ℕ) : DecidableRel (starG t).Adj :=
  fromRelDecidable (fun (x : Option (Fin t)) _ => x = none)

variable {t : ℕ}

theorem star_adj (x y : Option (Fin t)) :
    (starG t).Adj x y ↔ x ≠ y ∧ (x = none ∨ y = none) :=
  SimpleGraph.fromRel_adj _ _ _

theorem star_deg_none : (starG t).degree none = t := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Fintype.sum_option]
  simp [star_adj]

theorem star_deg_some (k : Fin t) : (starG t).degree (some k) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Fintype.sum_option]
  simp [star_adj]

theorem star_numEdges : numEdges (starG t) = t := by
  have h := vol_univ_eq_two (starG t)
  unfold vol at h
  rw [Fintype.sum_option] at h
  simp [star_deg_none, star_deg_some] at h
  omega

theorem star_noIso (ht : 1 ≤ t) : NoIsolated (starG t) := by
  rintro (_ | k)
  · rw [star_deg_none]; omega
  · rw [star_deg_some]; omega

theorem star_indep (S : Finset (Option (Fin t))) (h : none ∉ S) :
    edgesBetween (starG t) S S = 0 := by
  apply eb_eq_zero
  intro u hu v hv hadj
  rw [star_adj] at hadj
  rcases hadj.2 with h' | h' <;> subst h' <;> contradiction

theorem star_mod (ht : 1 ≤ t) : modConductance (starG t) = (t : ℚ) / (2 * t - 1) := by
  have hS0 : ({some ⟨0, ht⟩} : Finset (Option (Fin t))) ∈ modSets (starG t) := by
    rw [mem_modSets, vol_univ_eq_two, star_numEdges]
    simp [vol, star_deg_some]
    omega
  have hm := star_numEdges (t := t)
  apply le_antisymm
  · refine (mod_le _ _ hS0).trans (le_of_eq ?_)
    rw [mod_eq_of_indep_one _ _ (star_indep _ (by simp)) (by simp [vol, star_deg_some]), hm]
  · apply le_mod _ ⟨_, hS0⟩
    intro S hS
    by_cases hn : none ∈ S
    · have h := mod_ge_of_indep_compl _ S hS (star_indep _ (by simpa using hn))
      rwa [hm] at h
    · have h := mod_ge_of_indep _ S hS (star_indep _ hn)
      rwa [hm] at h

theorem star_mod_value (ht : 1 ≤ t) : IsModConductanceValue ((t : ℚ) / (2 * t - 1)) := by
  rw [← star_mod ht]
  apply isModCondValue_of _ _ (star_noIso ht)
  simp
  omega

theorem modConductance_values_near_half_infinite' (ε : ℚ) (hε : 0 < ε) :
    {q : ℚ | IsModConductanceValue q ∧ 1 / 2 < q ∧ q < 1 / 2 + ε}.Infinite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  apply Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((n + N + 1 : ℕ) : ℚ) / (2 * ((n + N + 1 : ℕ) : ℚ) - 1))
  · intro n n' h
    simp only at h
    have h1 : (1 : ℚ) ≤ ((n + N + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ n + N + 1)
    have h2 : (1 : ℚ) ≤ ((n' + N + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ n' + N + 1)
    rw [div_eq_div_iff (by linarith) (by linarith)] at h
    have h3 : ((n + N + 1 : ℕ) : ℚ) = ((n' + N + 1 : ℕ) : ℚ) := by linarith
    have h4 : n + N + 1 = n' + N + 1 := by exact_mod_cast h3
    omega
  · intro n
    have h1 : (1 : ℚ) ≤ ((n + N + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ n + N + 1)
    have hNn : (N : ℚ) < ((n + N + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : N < n + N + 1)
    refine ⟨star_mod_value (by omega), ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    · rw [div_lt_iff₀ (by linarith)]
      have h5 : 1 / ε < ((n + N + 1 : ℕ) : ℚ) := lt_trans hN hNn
      rw [div_lt_iff₀ hε] at h5
      nlinarith

end BL
end BassanSimonSkermanSpiro2026

open BassanSimonSkermanSpiro2026


theorem solution (ε : ℚ) (hε : 0 < ε) :
    {q : ℚ | IsModConductanceValue q ∧ 1 / 2 < q ∧ q < 1 / 2 + ε}.Infinite :=
  BL.modConductance_values_near_half_infinite' ε hε
