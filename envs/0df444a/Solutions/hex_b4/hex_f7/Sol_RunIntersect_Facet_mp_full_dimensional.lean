-- Prove2me | solution 1 for RunIntersect.Facet.mp_full_dimensional
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-19T14:12:44.739881+00:00
-- url     : https://prove2.me/submissions/f852902a-1e9f-4082-8f81-e122848f6571

import Mathlib
import Definitions.hex_2d.hex_28.Def_RunIntersect_Facet_Setting
set_option autoImplicit false
namespace RunIntersect.Facet
theorem _root_.solution {α : Type*} [Fintype α] [DecidableEq α] (G : Hypergraph α) :
    Module.finrank ℝ (vectorSpan ℝ (MP G)) = G.V.card + G.E.card := by
  classical
  let C := G.V.disjSum G.E
  let D := α ⊕ Finset α
  let δ : D → D → ℝ := fun p q => if p = q then 1 else 0
  let B : Submodule ℝ (D → ℝ) :=
    { carrier := {f | ∀ q ∉ C, f q = 0}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg q hq
        exact show f q + g q = 0 by rw [hf q hq,hg q hq,add_zero]
      smul_mem' := by
        intro r f hf q hq
        exact show r * f q = 0 by rw [hf q hq,mul_zero] }
  have hcoords (q : D) : q ∈ G.coords ↔ q ∈ C := by
    constructor
    · rintro (⟨v,hv,rfl⟩ | ⟨e,he,rfl⟩)
      · exact Finset.mem_disjSum.mpr (Or.inl ⟨v,hv,rfl⟩)
      · exact Finset.mem_disjSum.mpr (Or.inr ⟨e,he,rfl⟩)
    · intro h
      rcases Finset.mem_disjSum.mp h with ⟨v,hv,rfl⟩ | ⟨e,he,rfl⟩
      · exact Or.inl ⟨v,hv,rfl⟩
      · exact Or.inr ⟨e,he,rfl⟩
  have dLL (v w : α) : δ (Sum.inl v) (Sum.inl w) = if v = w then 1 else 0 := by
    by_cases h : v = w
    · simp [δ,h]
    · have hn : (Sum.inl v : D) ≠ Sum.inl w := fun he => h (Sum.inl.inj he)
      simp only [δ,if_neg hn,if_neg h]
  have dRR (e f : Finset α) : δ (Sum.inr e) (Sum.inr f) = if e = f then 1 else 0 := by
    by_cases h : e = f
    · simp [δ,h]
    · have hn : (Sum.inr e : D) ≠ Sum.inr f := fun he => h (Sum.inr.inj he)
      simp only [δ,if_neg hn,if_neg h]
  have dLR (v : α) (e : Finset α) : δ (Sum.inl v) (Sum.inr e) = 0 := by simp [δ]
  have dRL (e : Finset α) (v : α) : δ (Sum.inr e) (Sum.inl v) = 0 := by simp [δ]
  let c : Finset α → D → ℝ := fun S p => match p with
    | Sum.inl v => if v ∈ S then 1 else 0
    | Sum.inr e => if e ∈ G.E ∧ e ⊆ S then 1 else 0
  have hc (S : Finset α) (hS : S ⊆ G.V) : c S ∈ multilinearSet G := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      by_cases h : v ∈ S <;> simp [c,h]
    · intro e he
      change (if e ∈ G.E ∧ e ⊆ S then (1:ℝ) else 0) =
        ∏ v ∈ e, (if v ∈ S then (1:ℝ) else 0)
      by_cases hh : e ⊆ S
      · rw [if_pos ⟨he,hh⟩]
        exact (Finset.prod_eq_one fun v hv => if_pos (hh hv)).symm
      · obtain ⟨v,hv,hn⟩ : ∃ v ∈ e, v ∉ S := by simpa [Finset.subset_iff] using hh
        rw [if_neg (fun h => hh h.2), Finset.prod_eq_zero hv (if_neg hn)]
    · intro q hq
      have hq' := mt (hcoords q).mpr hq
      cases q with
      | inl v =>
        have hn : v ∉ S := fun h => hq' (Finset.mem_disjSum.mpr (Or.inl ⟨v,hS h,rfl⟩))
        simp [c,hn]
      | inr e =>
        have hn : e ∉ G.E := fun h => hq' (Finset.mem_disjSum.mpr (Or.inr ⟨e,h,rfl⟩))
        simp [c,hn]
  have h0 : (0 : D → ℝ) ∈ MP G := by
    have hzero : c ∅ = 0 := by
      funext q
      cases q with
      | inl v => simp [c]
      | inr e =>
        by_cases hh : e ∈ G.E
        · have hn : ¬ e ⊆ ∅ := by
            intro h
            have hle := Finset.card_le_card h
            have := G.two_le_card e hh
            have hz : e.card ≤ 0 := by simpa only [Finset.card_empty] using hle
            omega
          simp [c, hh, hn]
        · simp [c,hh]
    rw [← hzero]
    exact subset_convexHull ℝ _ (hc ∅ (Finset.empty_subset _))
  have hSpan : vectorSpan ℝ (MP G) = Submodule.span ℝ (MP G) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
    simp
  let L := Submodule.span ℝ (MP G)
  have hLB : L ≤ B := by
    apply Submodule.span_le.mpr
    apply convexHull_min _ B.convex
    intro f hf q hq
    exact hf.2.2 q (mt (hcoords q).mp hq)
  have hcL (S : Finset α) (hS : S ⊆ G.V) : c S ∈ L :=
    Submodule.subset_span (subset_convexHull ℝ _ (hc S hS))
  have hleft (v : α) (hv : v ∈ G.V) : δ (Sum.inl v) ∈ L := by
    have heq : δ (Sum.inl v) = c {v} := by
      funext q
      cases q with
      | inl w => simp [dLL,c,eq_comm]
      | inr f =>
        by_cases hf : f ∈ G.E
        · have hn : ¬ f ⊆ {v} := by
            intro h
            have hle := Finset.card_le_card h
            have := G.two_le_card f hf
            simp at hle
            omega
          simp [δ,c,hf,hn]
        · simp [δ,c,hf]
    rw [heq]
    exact hcL _ (Finset.singleton_subset_iff.mpr hv)
  have hright (e : Finset α) (he : e ∈ G.E) : δ (Sum.inr e) ∈ L := by
    induction e using (measure (fun S : Finset α => S.card)).wf.induction with
    | h e ih =>
      let R := G.E.filter (fun f => f ⊂ e)
      have hh : δ (Sum.inr e) =
          c e - (∑ v ∈ e, δ (Sum.inl v)) - (∑ f ∈ R, δ (Sum.inr f)) := by
        funext q
        cases q with
        | inl w =>
          simp [dLL,dRL,c,Finset.sum_apply,Finset.sum_ite_eq']
        | inr f =>
          by_cases hfe : f = e
          · subst f
            simp [dRR,dLR,c,he,R,Finset.sum_apply,Finset.sum_ite_eq']
          · have hr : f ∈ R ↔ f ∈ G.E ∧ f ⊆ e := by
              simp only [R,Finset.mem_filter]
              exact and_congr_right fun _ => ⟨fun h => h.subset, fun h => lt_of_le_of_ne h hfe⟩
            simp [dRR,dLR,c,hr,Ne.symm hfe,Finset.sum_apply,Finset.sum_ite_eq']
      rw [hh]
      apply L.sub_mem
      · exact L.sub_mem (hcL e (G.edge_subset e he))
          (L.sum_mem fun v hv => hleft v (G.edge_subset e he hv))
      · apply L.sum_mem
        intro f hf
        obtain ⟨hfG,hfe⟩ := Finset.mem_filter.mp hf
        exact ih f (Finset.card_lt_card hfe) hfG
  have hδ (q : D) (hq : q ∈ C) : δ q ∈ L := by
    rcases Finset.mem_disjSum.mp hq with ⟨v,hv,rfl⟩ | ⟨e,he,rfl⟩
    · exact hleft v hv
    · exact hright e he
  have hBL : B ≤ L := by
    intro f hf
    have eq : f = ∑ q ∈ C, f q • δ q := by
      funext p
      by_cases hp : p ∈ C
      · simp [δ,Finset.sum_apply,Finset.sum_ite_eq',hp, mul_ite]
      · have hfp : f p = 0 := hf p hp
        simp [δ,Finset.sum_apply,Finset.sum_ite_eq',hp,hfp,mul_ite]
    rw [eq]
    exact L.sum_mem fun q hq => L.smul_mem (f q) (hδ q hq)
  have heq : L = B := le_antisymm hLB hBL
  let E : B ≃ₗ[ℝ] (↥C → ℝ) :=
    { toFun := fun f q => f.1 q.1
      invFun := fun g => ⟨fun q => if h : q ∈ C then g ⟨q,h⟩ else 0,
        by intro q hq; simp [hq]⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext q
        by_cases hq : q ∈ C
        · simp [hq]
        · exact (dif_neg hq).trans (f.2 q hq).symm
      right_inv := by intro g; funext q; simp [q.2]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [hSpan, show Submodule.span ℝ (MP G) = L from rfl, heq, E.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_disjSum]
end RunIntersect.Facet
