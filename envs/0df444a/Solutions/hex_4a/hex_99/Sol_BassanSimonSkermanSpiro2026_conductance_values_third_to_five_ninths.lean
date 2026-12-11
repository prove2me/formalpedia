-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.conductance_values_third_to_five_ninths
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:41:16.424012+00:00
-- url     : https://prove2.me/submissions/ff912bde-0cca-411f-a2fe-72ed881df2e9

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

/-- Vertices of the model of `G_{ℓ,n}`: hubs, right vertices, leaves `(hub, index)`. -/
abbrev HV (ℓ n : ℕ) := Fin 3 ⊕ Fin n ⊕ (Fin 3 × Fin ℓ)

def hbRel (ℓ n : ℕ) (x y : HV ℓ n) : Prop :=
  match x, y with
  | .inl _, .inr (.inl _) => True
  | .inl i, .inr (.inr p) => i = p.1
  | _, _ => False

instance hbRelDec (ℓ n : ℕ) : DecidableRel (hbRel ℓ n) := by
  intro x y
  unfold hbRel
  split <;> infer_instance

def HB (ℓ n : ℕ) : SimpleGraph (HV ℓ n) := SimpleGraph.fromRel (hbRel ℓ n)

instance hbDec (ℓ n : ℕ) : DecidableRel (HB ℓ n).Adj := fromRelDecidable (hbRel ℓ n)

variable {ℓ n : ℕ}

theorem hb_adj (x y : HV ℓ n) :
    (HB ℓ n).Adj x y ↔ x ≠ y ∧ (hbRel ℓ n x y ∨ hbRel ℓ n y x) :=
  SimpleGraph.fromRel_adj _ _ _

theorem hb_sum (F : HV ℓ n → ℕ) :
    ∑ v, F v = ∑ i, F (.inl i) + (∑ r, F (.inr (.inl r)) + ∑ i, ∑ k, F (.inr (.inr (i, k)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]

def cH (S : Finset (HV ℓ n)) : ℕ :=
  (univ.filter (fun i : Fin 3 => (Sum.inl i : HV ℓ n) ∈ S)).card

def cR (S : Finset (HV ℓ n)) : ℕ :=
  (univ.filter (fun r : Fin n => (Sum.inr (Sum.inl r) : HV ℓ n) ∈ S)).card

def cL (S : Finset (HV ℓ n)) (i : Fin 3) : ℕ :=
  (univ.filter (fun k : Fin ℓ => (Sum.inr (Sum.inr (i, k)) : HV ℓ n) ∈ S)).card

def cA (S T : Finset (HV ℓ n)) : ℕ :=
  ∑ i : Fin 3, if (Sum.inl i : HV ℓ n) ∈ S then cL T i else 0

theorem hb_nb_hub (T : Finset (HV ℓ n)) (i : Fin 3) :
    (T.filter (fun v => (HB ℓ n).Adj (.inl i) v)).card = cR T + cL T i := by
  rw [Finset.card_filter, ← Fintype.sum_ite_mem, hb_sum,
    show cR T + cL T i = 0 + (cR T + cL T i) by omega]
  congr 1
  · apply Finset.sum_eq_zero
    intro i' _
    simp [hb_adj, hbRel]
  · congr 1
    · unfold cR
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro r _
      simp [hb_adj, hbRel]
    · rw [Finset.sum_eq_single i]
      · unfold cL
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro k _
        simp [hb_adj, hbRel]
      · intro i' _ hne
        apply Finset.sum_eq_zero
        intro k _
        simp [hb_adj, hbRel, Ne.symm hne]
      · intro h
        exact absurd (Finset.mem_univ i) h

theorem hb_nb_right (T : Finset (HV ℓ n)) (r : Fin n) :
    (T.filter (fun v => (HB ℓ n).Adj (.inr (.inl r)) v)).card = cH T := by
  rw [Finset.card_filter, ← Fintype.sum_ite_mem, hb_sum,
    show cH T = cH T + (0 + 0) by omega]
  congr 1
  · unfold cH
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i' _
    simp [hb_adj, hbRel]
  · congr 1
    · apply Finset.sum_eq_zero
      intro r' _
      simp [hb_adj, hbRel]
    · apply Finset.sum_eq_zero
      intro i' _
      apply Finset.sum_eq_zero
      intro k _
      simp [hb_adj, hbRel]

theorem hb_nb_leaf (T : Finset (HV ℓ n)) (i : Fin 3) (k : Fin ℓ) :
    (T.filter (fun v => (HB ℓ n).Adj (.inr (.inr (i, k))) v)).card
      = if (Sum.inl i : HV ℓ n) ∈ T then 1 else 0 := by
  rw [Finset.card_filter, ← Fintype.sum_ite_mem, hb_sum,
    show (if (Sum.inl i : HV ℓ n) ∈ T then 1 else 0)
      = (if (Sum.inl i : HV ℓ n) ∈ T then 1 else 0) + (0 + 0) by omega]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [hb_adj, hbRel]
    · intro i' _ hne
      simp [hb_adj, hbRel, hne]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · congr 1
    · apply Finset.sum_eq_zero
      intro r' _
      simp [hb_adj, hbRel]
    · apply Finset.sum_eq_zero
      intro i' _
      apply Finset.sum_eq_zero
      intro k' _
      simp [hb_adj, hbRel]

theorem hb_cH_univ : cH (univ : Finset (HV ℓ n)) = 3 := by simp [cH]

theorem hb_cR_univ : cR (univ : Finset (HV ℓ n)) = n := by simp [cR]

theorem hb_cL_univ (i : Fin 3) : cL (univ : Finset (HV ℓ n)) i = ℓ := by simp [cL]

theorem hb_deg_hub (i : Fin 3) : (HB ℓ n).degree (.inl i) = n + ℓ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have h := hb_nb_hub (univ : Finset (HV ℓ n)) i
  rw [hb_cR_univ, hb_cL_univ] at h
  exact h

theorem hb_deg_right (r : Fin n) : (HB ℓ n).degree (.inr (.inl r)) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have h := hb_nb_right (univ : Finset (HV ℓ n)) r
  rw [hb_cH_univ] at h
  exact h

theorem hb_deg_leaf (i : Fin 3) (k : Fin ℓ) : (HB ℓ n).degree (.inr (.inr (i, k))) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have h := hb_nb_leaf (univ : Finset (HV ℓ n)) i k
  simpa using h

theorem hb_vol (S : Finset (HV ℓ n)) :
    vol (HB ℓ n) S = cH S * (n + ℓ) + (cR S * 3 + ∑ i, cL S i) := by
  unfold vol
  rw [← Fintype.sum_ite_mem, hb_sum]
  congr 1
  · unfold cH
    rw [Finset.card_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hb_deg_hub]
    split_ifs <;> simp
  · congr 1
    · unfold cR
      rw [Finset.card_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [hb_deg_right]
      split_ifs <;> simp
    · apply Finset.sum_congr rfl
      intro i _
      unfold cL
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro k _
      rw [hb_deg_leaf]

theorem hb_eb (S T : Finset (HV ℓ n)) :
    edgesBetween (HB ℓ n) S T = cH S * cR T + cA S T + (cR S * cH T + cA T S) := by
  rw [eb_eq_sum, ← Fintype.sum_ite_mem, hb_sum]
  simp only [hb_nb_hub, hb_nb_right, hb_nb_leaf]
  congr 1
  · unfold cH cA
    rw [Finset.card_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  · congr 1
    · unfold cR
      rw [Finset.card_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> simp
    · unfold cA cL
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_filter]
      by_cases h : (Sum.inl i : HV ℓ n) ∈ T <;> simp [h]

theorem card_mem_split {α W : Type} [Fintype α] [Fintype W] [DecidableEq W] (g : α → W)
    (S : Finset W) :
    (univ.filter (fun a => g a ∈ S)).card + (univ.filter (fun a => g a ∈ Sᶜ)).card
      = Fintype.card α := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : g a ∈ S <;> simp [h]

theorem hb_cH_split (S : Finset (HV ℓ n)) : cH S + cH Sᶜ = 3 := by
  have h := card_mem_split (fun i : Fin 3 => (Sum.inl i : HV ℓ n)) S
  rw [Fintype.card_fin] at h
  exact h

theorem hb_cR_split (S : Finset (HV ℓ n)) : cR S + cR Sᶜ = n := by
  have h := card_mem_split (fun r : Fin n => (Sum.inr (Sum.inl r) : HV ℓ n)) S
  rw [Fintype.card_fin] at h
  exact h

theorem hb_cL_split (S : Finset (HV ℓ n)) (i : Fin 3) : cL S i + cL Sᶜ i = ℓ := by
  have h := card_mem_split (fun k : Fin ℓ => (Sum.inr (Sum.inr (i, k)) : HV ℓ n)) S
  rw [Fintype.card_fin] at h
  exact h

theorem hb_cA_self (S : Finset (HV ℓ n)) : cA S S + cA S Sᶜ = cH S * ℓ := by
  unfold cA cH
  rw [Finset.card_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := hb_cL_split S i
  split_ifs <;> simp
  exact h

theorem hb_leaf_sum (S : Finset (HV ℓ n)) : ∑ i, cL S i = cA S S + cA Sᶜ S := by
  unfold cA
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (Sum.inl i : HV ℓ n) ∈ S <;> simp [h]

theorem hb_arith_int (n ℓ R a b : ℤ) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ n) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (5 * n + ℓ) * (n + 2 * ℓ + 3 * R - a + b) ≤ (9 * n + 9 * ℓ) * (n + R + a + b) ∨
    (5 * n + ℓ) * (5 * n + 4 * ℓ - 3 * R + a - b) ≤ (9 * n + 9 * ℓ) * (n + R + a + b) := by
  have hn : 0 ≤ n := le_trans hℓ0 hℓ
  rcases le_or_gt (3 * R) (2 * n + ℓ) with hc | hc
  · left
    nlinarith [mul_nonneg (sub_nonneg.mpr hℓ) (sub_nonneg.mpr hc), mul_nonneg hn ha,
      mul_nonneg hℓ0 ha, mul_nonneg hn hb, mul_nonneg hℓ0 hb]
  · right
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * n + ℓ)
      (by linarith : (0 : ℤ) ≤ 3 * R - (2 * n + ℓ)), mul_nonneg hn ha,
      mul_nonneg hℓ0 ha, mul_nonneg hn hb, mul_nonneg hℓ0 hb]

theorem hb_arith (n ℓ H H' R R' p a p' b : ℕ) (hℓ : ℓ ≤ n) (hH : H + H' = 3)
    (hR : R + R' = n) (hp : p + a = H * ℓ) (hp' : p' + b = H' * ℓ) :
    (5 * n + ℓ) * min (H * (n + ℓ) + (R * 3 + (p + b))) (H' * (n + ℓ) + (R' * 3 + (p' + a)))
      ≤ (9 * n + 9 * ℓ) * (H * R' + a + (R * H' + b)) := by
  have key : (5 * n + ℓ) * (H * (n + ℓ) + (R * 3 + (p + b)))
        ≤ (9 * n + 9 * ℓ) * (H * R' + a + (R * H' + b)) ∨
      (5 * n + ℓ) * (H' * (n + ℓ) + (R' * 3 + (p' + a)))
        ≤ (9 * n + 9 * ℓ) * (H * R' + a + (R * H' + b)) := by
    have h3 : H ≤ 3 := by omega
    have zn : (0 : ℤ) ≤ n := by positivity
    have zl : (0 : ℤ) ≤ ℓ := by positivity
    have zR0 : (0 : ℤ) ≤ R := by positivity
    have zR0' : (0 : ℤ) ≤ R' := by positivity
    have za0 : (0 : ℤ) ≤ a := by positivity
    have zb0 : (0 : ℤ) ≤ b := by positivity
    have zln : (ℓ : ℤ) ≤ n := by exact_mod_cast hℓ
    have zR' : (R' : ℤ) = n - R := by omega
    have zR : (R : ℤ) = n - R' := by omega
    interval_cases H
    · obtain rfl : H' = 3 := by omega
      obtain rfl : p = 0 := by omega
      obtain rfl : a = 0 := by omega
      left
      zify
      nlinarith [mul_nonneg zn zR0, mul_nonneg zn zb0, mul_nonneg zl zR0, mul_nonneg zl zb0]
    · obtain rfl : H' = 2 := by omega
      have zp : (p : ℤ) = ℓ - a := by omega
      have zp' : (p' : ℤ) = 2 * ℓ - b := by omega
      rcases hb_arith_int n ℓ R a b zl zln zR0 za0 zb0 with k | k
      · left
        zify
        rw [zR', zp]
        linarith
      · right
        zify
        rw [zR', zp']
        linarith
    · obtain rfl : H' = 1 := by omega
      have zp : (p : ℤ) = 2 * ℓ - a := by omega
      have zp' : (p' : ℤ) = ℓ - b := by omega
      rcases hb_arith_int n ℓ R' b a zl zln zR0' zb0 za0 with k | k
      · right
        zify
        rw [zR, zp']
        linarith
      · left
        zify
        rw [zR, zp]
        linarith
    · obtain rfl : H' = 0 := by omega
      obtain rfl : p' = 0 := by omega
      obtain rfl : b = 0 := by omega
      right
      zify
      nlinarith [mul_nonneg zn zR0', mul_nonneg zn za0, mul_nonneg zl zR0', mul_nonneg zl za0]
  rcases key with k | k
  · exact le_trans (Nat.mul_le_mul_left _ (min_le_left _ _)) k
  · exact le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) k

theorem hb_lower (hℓ : ℓ ≤ n) (S : Finset (HV ℓ n)) :
    (5 * n + ℓ) * min (vol (HB ℓ n) S) (vol (HB ℓ n) Sᶜ)
      ≤ (9 * n + 9 * ℓ) * edgesBetween (HB ℓ n) S Sᶜ := by
  have v1 := hb_vol S
  have v2 := hb_vol Sᶜ
  have e := hb_eb S Sᶜ
  have l1 := hb_leaf_sum S
  have l2 := hb_leaf_sum Sᶜ
  rw [compl_compl] at l2
  rw [l1] at v1
  rw [l2] at v2
  rw [v1, v2, e]
  have h4 := hb_cA_self Sᶜ
  rw [compl_compl] at h4
  exact hb_arith n ℓ _ _ _ _ _ _ _ _ hℓ (hb_cH_split S) (hb_cR_split S) (hb_cA_self S) h4

theorem hb_noIso (hn : 1 ≤ n) : NoIsolated (HB ℓ n) := by
  rintro (i | r | ⟨i, k⟩)
  · rw [hb_deg_hub]; omega
  · rw [hb_deg_right]; omega
  · rw [hb_deg_leaf]; omega

end BL
end BassanSimonSkermanSpiro2026

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

variable {ℓ n : ℕ}

/-- The witness: hub `0`, its leaves, and the first `J` right vertices. -/
def hbS0b (ℓ n J : ℕ) : HV ℓ n → Bool
  | .inl i => decide (i = 0)
  | .inr (.inl r) => decide (r.val < J)
  | .inr (.inr p) => decide (p.1 = 0)

def hbS0 (ℓ n J : ℕ) : Finset (HV ℓ n) := univ.filter (fun v => hbS0b ℓ n J v = true)

theorem hbS0_hub (J : ℕ) (i : Fin 3) : (Sum.inl i : HV ℓ n) ∈ hbS0 ℓ n J ↔ i = 0 := by
  unfold hbS0
  rw [Finset.mem_filter]
  simp [hbS0b]

theorem hbS0_right (J : ℕ) (r : Fin n) :
    (Sum.inr (Sum.inl r) : HV ℓ n) ∈ hbS0 ℓ n J ↔ r.val < J := by
  unfold hbS0
  rw [Finset.mem_filter]
  simp [hbS0b]

theorem hbS0_leaf (J : ℕ) (i : Fin 3) (k : Fin ℓ) :
    (Sum.inr (Sum.inr (i, k)) : HV ℓ n) ∈ hbS0 ℓ n J ↔ i = 0 := by
  unfold hbS0
  rw [Finset.mem_filter]
  simp [hbS0b]

theorem hbS0_cH (J : ℕ) : cH (hbS0 ℓ n J) = 1 := by
  unfold cH
  simp only [hbS0_hub]
  rw [Finset.filter_eq']
  simp

theorem hbS0_cR (J : ℕ) (hJ : J ≤ n) : cR (hbS0 ℓ n J) = J := by
  unfold cR
  simp only [hbS0_right]
  rw [Fin.card_filter_val_lt]
  omega

theorem hbS0_a (J : ℕ) : cA (hbS0 ℓ n J) (hbS0 ℓ n J)ᶜ = 0 := by
  unfold cA
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with h
  · rw [hbS0_hub] at h
    unfold cL
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    rw [Finset.mem_compl, hbS0_leaf]
    exact fun h' => h' h
  · rfl

theorem hbS0_b (J : ℕ) : cA (hbS0 ℓ n J)ᶜ (hbS0 ℓ n J) = 0 := by
  unfold cA
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with h
  · rw [Finset.mem_compl, hbS0_hub] at h
    unfold cL
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    rw [hbS0_leaf]
    exact h
  · rfl

theorem hbS0_proper (J : ℕ) : hbS0 ℓ n J ∈ properSets (HV ℓ n) := by
  rw [mem_properSets]
  refine ⟨⟨Sum.inl 0, (hbS0_hub J 0).mpr rfl⟩, ?_⟩
  intro h
  have h1 : (Sum.inl 1 : HV ℓ n) ∈ hbS0 ℓ n J := by rw [h]; exact Finset.mem_univ _
  rw [hbS0_hub] at h1
  exact absurd h1 (by decide)

theorem hb_conductance (n' ℓ' : ℕ) (hlt : ℓ' < n') :
    conductance (HB (3 * ℓ') (3 * n')) = (5 * n' + ℓ' : ℚ) / (9 * n' + 9 * ℓ') := by
  have hn0 : (0 : ℚ) < n' := by exact_mod_cast (by omega : 0 < n')
  have hl0 : (0 : ℚ) ≤ ℓ' := by positivity
  have hG : NoIsolated (HB (3 * ℓ') (3 * n')) := hb_noIso (by omega)
  have hprop := hbS0_proper (ℓ := 3 * ℓ') (n := 3 * n') (2 * n' + ℓ')
  apply le_antisymm
  · refine (cond_le _ _ hprop).trans (le_of_eq ?_)
    have hH := hbS0_cH (ℓ := 3 * ℓ') (n := 3 * n') (2 * n' + ℓ')
    have hR := hbS0_cR (ℓ := 3 * ℓ') (n := 3 * n') (2 * n' + ℓ') (by omega)
    have ha := hbS0_a (ℓ := 3 * ℓ') (n := 3 * n') (2 * n' + ℓ')
    have hb := hbS0_b (ℓ := 3 * ℓ') (n := 3 * n') (2 * n' + ℓ')
    have s1 := hb_cH_split (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))
    have s2 := hb_cR_split (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))
    have s3 := hb_cA_self (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))
    have s4 := hb_cA_self (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))ᶜ
    rw [compl_compl] at s4
    have v1 := hb_vol (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))
    have v2 := hb_vol (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))ᶜ
    have e := hb_eb (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ')) (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))ᶜ
    have l1 := hb_leaf_sum (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))
    have l2 := hb_leaf_sum (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))ᶜ
    rw [compl_compl] at l2
    have hH' : cH (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))ᶜ = 2 := by omega
    rw [hH, ha] at s3
    rw [hH', hb] at s4
    rw [l1, hH, hR, hb] at v1
    rw [l2, hH', ha] at v2
    rw [hH, hR, ha, hb, hH'] at e
    have hv1 : vol (HB (3 * ℓ') (3 * n')) (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))
        = 9 * n' + 9 * ℓ' := by omega
    have hv2 : vol (HB (3 * ℓ') (3 * n')) (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))ᶜ
        = 9 * n' + 9 * ℓ' := by omega
    have he : edgesBetween (HB (3 * ℓ') (3 * n')) (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))
        (hbS0 (3 * ℓ') (3 * n') (2 * n' + ℓ'))ᶜ = 5 * n' + ℓ' := by omega
    unfold condSet
    rw [he, hv1, hv2, min_self]
    push_cast
    rfl
  · apply le_cond _ ⟨_, hprop⟩
    intro S hS
    apply le_condSet _ hG S hS
    have h := hb_lower (ℓ := 3 * ℓ') (n := 3 * n') (by omega) S
    have h' : (((5 * (3 * n') + 3 * ℓ') * min (vol (HB (3 * ℓ') (3 * n')) S)
        (vol (HB (3 * ℓ') (3 * n')) Sᶜ) : ℕ) : ℚ)
        ≤ (((9 * (3 * n') + 9 * (3 * ℓ')) * edgesBetween (HB (3 * ℓ') (3 * n')) S Sᶜ : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast at h' ⊢
    linarith

/-! ### The isomorphism with `hairyBipartite` -/

def hbFun (ℓ n : ℕ) : HV ℓ n → Fin (n + 3 + 3 * ℓ)
  | .inl i => ⟨i.val, by have := i.isLt; omega⟩
  | .inr (.inl r) => ⟨3 + r.val, by have := r.isLt; omega⟩
  | .inr (.inr p) => ⟨n + 3 + (ℓ * p.1.val + p.2.val), by
      have h1 : ℓ * p.1.val ≤ ℓ * 2 := Nat.mul_le_mul_left _ (by have := p.1.isLt; omega)
      have h2 := p.2.isLt
      omega⟩

theorem divmod_unique (ℓ i i' k k' : ℕ) (hk : k < ℓ) (hk' : k' < ℓ)
    (h : ℓ * i + k = ℓ * i' + k') : i = i' ∧ k = k' := by
  have h1 : (ℓ * i + k) / ℓ = i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
  have h2 : (ℓ * i' + k') / ℓ = i' := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk', add_zero]
  have h3 : i = i' := by rw [← h1, ← h2, h]
  subst h3
  exact ⟨rfl, by omega⟩

theorem hbFun_inj (ℓ n : ℕ) : Function.Injective (hbFun ℓ n) := by
  intro x y h
  rcases x with i | r | ⟨i, k⟩ <;> rcases y with i' | r' | ⟨i', k'⟩ <;>
    simp only [hbFun, Fin.mk.injEq] at h
  · rw [Fin.ext h]
  · exfalso; have := i.isLt; omega
  · exfalso; have := i.isLt; omega
  · exfalso; have := i'.isLt; omega
  · have h' : r = r' := Fin.ext (by omega)
    rw [h']
  · exfalso; have := r.isLt; omega
  · exfalso; have := i'.isLt; omega
  · exfalso; have := r'.isLt; omega
  · have h' := divmod_unique ℓ i.val i'.val k.val k'.val k.isLt k'.isLt (by omega)
    have e1 : i = i' := Fin.ext h'.1
    have e2 : k = k' := Fin.ext h'.2
    rw [e1, e2]

noncomputable def hbEquiv (ℓ n : ℕ) : HV ℓ n ≃ Fin (n + 3 + 3 * ℓ) :=
  Equiv.ofBijective (hbFun ℓ n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hbFun_inj ℓ n, by simp [Fintype.card_sum, Fintype.card_prod]; omega⟩)

theorem hb_rel_iff (ℓ n : ℕ) (x y : HV ℓ n) :
    (((hbFun ℓ n x).val < 3 ∧ 3 ≤ (hbFun ℓ n y).val ∧ (hbFun ℓ n y).val < n + 3) ∨
      (n + 3 ≤ (hbFun ℓ n y).val ∧ (hbFun ℓ n x).val < 3 ∧
        ((hbFun ℓ n y).val - (n + 3)) / ℓ = (hbFun ℓ n x).val)) ↔ hbRel ℓ n x y := by
  rcases x with i | r | ⟨i, k⟩ <;> rcases y with i' | r' | ⟨i', k'⟩ <;>
    simp only [hbFun, hbRel]
  · have := i'.isLt
    refine ⟨fun h => ?_, fun h => h.elim⟩
    omega
  · have := r'.isLt
    exact ⟨fun _ => trivial, fun _ => Or.inl ⟨i.isLt, by omega, by omega⟩⟩
  · have hd : (n + 3 + (ℓ * i'.val + k'.val) - (n + 3)) / ℓ = i'.val := by
      rw [Nat.add_sub_cancel_left, Nat.mul_add_div (by have := k'.isLt; omega),
        Nat.div_eq_of_lt k'.isLt, add_zero]
    constructor
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
      · omega
      · rw [hd] at h
        exact Fin.ext h.symm
    · intro h
      subst h
      exact Or.inr ⟨by omega, i.isLt, hd⟩
  · refine ⟨fun h => ?_, fun h => h.elim⟩
    omega
  · refine ⟨fun h => ?_, fun h => h.elim⟩
    omega
  · refine ⟨fun h => ?_, fun h => h.elim⟩
    omega
  · refine ⟨fun h => ?_, fun h => h.elim⟩
    omega
  · refine ⟨fun h => ?_, fun h => h.elim⟩
    omega
  · refine ⟨fun h => ?_, fun h => h.elim⟩
    omega

noncomputable def hbIso (ℓ n : ℕ) : HB ℓ n ≃g hairyBipartite ℓ n where
  toEquiv := hbEquiv ℓ n
  map_rel_iff' := by
    intro x y
    show (hairyBipartite ℓ n).Adj (hbFun ℓ n x) (hbFun ℓ n y) ↔ (HB ℓ n).Adj x y
    unfold hairyBipartite
    rw [SimpleGraph.fromRel_adj, hb_adj]
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨fun e => hne (by rw [e]), h.imp (hb_rel_iff ℓ n x y).mp (hb_rel_iff ℓ n y x).mp⟩
    · rintro ⟨hne, h⟩
      exact ⟨fun e => hne (hbFun_inj ℓ n e),
        h.imp (hb_rel_iff ℓ n x y).mpr (hb_rel_iff ℓ n y x).mpr⟩

theorem noIso_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (φ : G ≃g H) (hG : NoIsolated G) : NoIsolated H := by
  intro w
  have h := φ.degree_eq (φ.symm w)
  rw [φ.apply_symm_apply] at h
  rw [h]
  exact hG _

theorem hairyBipartite_conductance' (ℓ n : ℕ) (hℓ : 3 ∣ ℓ) (hn : 3 ∣ n) (hlt : ℓ < n) :
    conductance (hairyBipartite ℓ n) = (5 * n + ℓ : ℚ) / (9 * n + 9 * ℓ) := by
  obtain ⟨ℓ', rfl⟩ := hℓ
  obtain ⟨n', rfl⟩ := hn
  have hn0 : (0 : ℚ) < n' := by exact_mod_cast (by omega : 0 < n')
  have hl0 : (0 : ℚ) ≤ ℓ' := by positivity
  rw [← conductance_iso _ _ (hbIso (3 * ℓ') (3 * n')), hb_conductance n' ℓ' (by omega)]
  push_cast
  rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
  ring

theorem hairy_noIso (ℓ n : ℕ) (hn : 1 ≤ n) : NoIsolated (hairyBipartite ℓ n) :=
  noIso_iso _ _ (hbIso ℓ n) (hb_noIso hn)

end BL
end BassanSimonSkermanSpiro2026

namespace BassanSimonSkermanSpiro2026
namespace BL

open Finset

theorem third_to_five_ninths' (q : ℚ) (h0 : 1 / 3 < q) (h1 : q ≤ 5 / 9) :
    IsConductanceValue q := by
  have hq0 : 0 < q := by linarith
  have hn : 0 < q.num := Rat.num_pos.mpr hq0
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = q.num := ⟨q.num.toNat, Int.toNat_of_nonneg hn.le⟩
  obtain ⟨d, hdd⟩ : ∃ d : ℕ, d = q.den := ⟨q.den, rfl⟩
  have hq : q = (p : ℚ) / (d : ℚ) := by
    rw [show (p : ℚ) = ((p : ℤ) : ℚ) by norm_cast, hp, hdd]
    exact (Rat.num_div_den q).symm
  have hd : 0 < (d : ℚ) := by rw [hdd]; exact_mod_cast q.den_pos
  have a1 : d < 3 * p := by
    have h3 : (1 : ℚ) / 3 < p / d := hq ▸ h0
    rw [div_lt_div_iff₀ (by norm_num) hd] at h3
    exact_mod_cast (by linarith : (d : ℚ) < 3 * p)
  have a2 : 9 * p ≤ 5 * d := by
    have h3 : (p : ℚ) / d ≤ 5 / 9 := hq ▸ h1
    rw [div_le_div_iff₀ hd (by norm_num)] at h3
    exact_mod_cast (by linarith : (9 * p : ℚ) ≤ 5 * d)
  obtain ⟨N', hN⟩ : ∃ N', 9 * p = d + N' := ⟨9 * p - d, by omega⟩
  obtain ⟨L', hL⟩ : ∃ L', 5 * d = 9 * p + L' := ⟨5 * d - 9 * p, by omega⟩
  have hlt : 3 * L' < 3 * N' := by omega
  have hc := hairyBipartite_conductance' (3 * L') (3 * N') ⟨L', rfl⟩ ⟨N', rfl⟩ hlt
  refine ⟨3 * N' + 3 + 3 * (3 * L'), hairyBipartite (3 * L') (3 * N'), inferInstance,
    by omega, hairy_noIso _ _ (by omega), ?_⟩
  rw [hc, hq]
  have eN : (N' : ℚ) = 9 * p - d := by
    have h3 : ((9 * p : ℕ) : ℚ) = ((d + N' : ℕ) : ℚ) := by exact_mod_cast hN
    push_cast at h3
    linarith
  have eL : (L' : ℚ) = 5 * d - 9 * p := by
    have h3 : ((5 * d : ℕ) : ℚ) = ((9 * p + L' : ℕ) : ℚ) := by exact_mod_cast hL
    push_cast at h3
    linarith
  push_cast
  rw [eN, eL, div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt hd)]
  ring

theorem le_five_ninths' (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 5 / 9) : IsConductanceValue q := by
  rcases le_or_gt q (1 / 2) with h | h
  · exact conductance_values_le_half' q h0 h
  · exact third_to_five_ninths' q (by linarith) h1

end BL
end BassanSimonSkermanSpiro2026

open BassanSimonSkermanSpiro2026


theorem solution (q : ℚ) (h0 : 1 / 3 < q) (h1 : q ≤ 5 / 9) :
    IsConductanceValue q :=
  BL.third_to_five_ninths' q h0 h1
