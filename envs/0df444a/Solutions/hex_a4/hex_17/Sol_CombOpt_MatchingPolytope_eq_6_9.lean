-- Prove2me | solution 1 for CombOpt.MatchingPolytope.eq_6_9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:01:36.628813+00:00
-- url     : https://prove2.me/submissions/85562e95-e12f-42bf-87bf-f0699032a0f0

import Mathlib
import Definitions.hex_ee.hex_a6.Def_CombOpt_MatchingPolytope_Graph
import Definitions.hex_f8.hex_4a.Def_CombOpt_MatchingPolytope_Graph_IsLoopless
import Definitions.hex_df.hex_14.Def_CombOpt_MatchingPolytope_Graph_IsMatching
import Definitions.hex_a4.hex_ca.Def_CombOpt_MatchingPolytope_charVec
import Definitions.hex_ef.hex_cb.Def_CombOpt_MatchingPolytope_Graph_matchingPolytope
import Definitions.hex_da.hex_dc.Def_CombOpt_MatchingPolytope_Graph_cut
import Definitions.hex_96.hex_7b.Def_CombOpt_MatchingPolytope_Graph_gamma
import Definitions.hex_49.hex_cb.Def_CombOpt_MatchingPolytope_Graph_system67
import Definitions.hex_f0.hex_47.Def_CombOpt_MatchingPolytope_IsValid
import Definitions.hex_a8.hex_18.Def_CombOpt_MatchingPolytope_IsSupportingHyperplane
import Definitions.hex_5f.hex_4a.Def_CombOpt_MatchingPolytope_IsFace
import Definitions.hex_d5.hex_2e.Def_CombOpt_MatchingPolytope_IsProperFace
import Definitions.hex_9a.hex_6f.Def_CombOpt_MatchingPolytope_IsFacet
import Definitions.hex_4a.hex_a7.Def_CombOpt_MatchingPolytope_inducedFace
import Theorems.hex_63.hex_b4.Thm_CombOpt_MatchingPolytope_theorem_6_20
import Theorems.hex_45.hex_24.Thm_CombOpt_MatchingPolytope_corollary_6_19
open CombOpt.MatchingPolytope
open scoped Matrix
private lemma match_mem {V E : Type*} [Fintype E] {G : CombOpt.MatchingPolytope.Graph V E} {M : Finset E} (h : G.IsMatching M) : charVec M ∈ G.matchingPolytope := subset_convexHull ℝ _ ⟨M,h,rfl⟩
private lemma indicator_dot {E : Type*} [Fintype E] (M : Finset E) (x : E → ℝ) : charVec M ⬝ᵥ x = ∑ e ∈ M, x e := by
  classical
  simp [dotProduct,charVec,ite_mul,Finset.sum_ite_mem]
private abbrev OddNodeSets (V : Type*) [Fintype V] := {T : Finset V // 3 ≤ T.card ∧ Odd T.card}
private abbrev FacetRow (V E : Type*) [Fintype V] := V ⊕ (OddNodeSets V ⊕ E)
private noncomputable def row69 {V E : Type*} [Fintype V] [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) : FacetRow V E → E → ℝ := fun i => by
  classical
  exact i.elim (fun v => charVec (G.cut {v})) (Sum.elim (fun T => charVec (G.gamma T.val)) (fun e => -charVec {e}))
private noncomputable def bound69 {V E : Type*} [Fintype V] : FacetRow V E → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun T => (T.val.card-1 : ℝ)/2) (fun _ => 0))
private lemma rows69 {V E : Type*} [Fintype V] [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) (x : E → ℝ) : x ∈ G.system67 ↔ ∀ i : FacetRow V E, row69 G i ⬝ᵥ x ≤ bound69 i := by
  classical
  constructor
  · rintro ⟨deg,blossom,pos⟩ (v|T|e)
    · simpa [row69,bound69,indicator_dot] using deg v
    · simpa [row69,bound69,indicator_dot] using blossom T.val T.property.1 T.property.2
    · simpa [row69,bound69,neg_dotProduct,indicator_dot] using pos e
  · intro h
    exact ⟨fun v => by simpa [row69,bound69,indicator_dot] using h (.inl v),fun T ht ho => by simpa [row69,bound69,indicator_dot] using h (.inr (.inl ⟨T,ht,ho⟩)),fun e => by simpa [row69,bound69,neg_dotProduct,indicator_dot] using h (.inr (.inr e))⟩

private lemma get_row69 {E I : Type*} [Fintype E] [Fintype I] (A : I → E → ℝ) (b : I → ℝ) (P F : Set (E → ℝ)) (rows : ∀ x, x ∈ P ↔ ∀ i, A i ⬝ᵥ x ≤ b i) (hf : IsFacet P F)
    (provide : ∀ {q : ℕ} (A : Fin q → E → ℝ) (b : Fin q → ℝ), ∃ g : {F : Set (E → ℝ) // IsFacet (systemSol (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) A b) F} → Fin q, Function.Injective g ∧ ∀ F, F.val = inducedFace (systemSol (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) A b) (A (g F)) (b (g F))) : ∃ i, F = inducedFace P (A i) (b i) := by
  classical
  let f := Fintype.equivFin I
  have eq : P = systemSol (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (A ∘ f.symm) (b ∘ f.symm) := by
    ext x; rw [rows]; constructor
    · intro h; exact ⟨fun j => j.elim0,fun j => h (f.symm j)⟩
    · intro h i; simpa [Function.comp_def] using h.2 (f i)
  obtain ⟨g,_,hg⟩ := provide (A ∘ f.symm) (b ∘ f.symm)
  rw [eq] at hf ⊢; exact ⟨f.symm (g ⟨F,hf⟩),hg ⟨F,hf⟩⟩

private lemma zero69 {V E : Type*} [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) : (0 : E → ℝ) ∈ G.matchingPolytope := by
  classical
  have h : G.IsMatching ∅ := by intro v; simp
  have eq : charVec (∅ : Finset E) = 0 := by ext; simp [charVec]
  exact eq ▸ match_mem h
private lemma single69 {V E : Type*} [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) (e : E) : charVec {e} ∈ G.matchingPolytope := by
  classical
  apply match_mem; intro v; exact (Finset.card_filter_le _ _).trans (by simp)
private lemma positive_rhs69 {V E : Type*} [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) (w : E → ℝ) (t : ℝ) (valid : IsValid G.matchingPolytope w t) (facet : IsFacet G.matchingPolytope (inducedFace G.matchingPolytope w t)) (hw : ∀ e, 0 ≤ w e) : 0 < t := by
  classical
  have wle e : w e ≤ t := by simpa [dotProduct_comm w,indicator_dot] using (valid (single69 G e) : w ⬝ᵥ _ ≤ t)
  by_contra! ht
  have wt : w = 0 := by ext e; exact le_antisymm ((wle e).trans ht) (hw e)
  have nonneg : 0 ≤ t := by simpa using (valid (zero69 G) : w ⬝ᵥ 0 ≤ t)
  have tz := le_antisymm ht nonneg
  apply facet.1.2.2; ext x; simp [inducedFace,wt,tz]
private lemma some_positive69 {V E : Type*} [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) (w : E → ℝ) (t : ℝ) (ht : 0 < t) (facet : IsFacet G.matchingPolytope (inducedFace G.matchingPolytope w t)) (pos : ∀ x ∈ G.matchingPolytope, ∀ e, 0 ≤ x e) (e : E) : ∃ x ∈ inducedFace G.matchingPolytope w t, 0 < x e := by
  classical
  let a : E → ℝ := -charVec {e}
  have val x : a ⬝ᵥ x = -x e := by simp [a,neg_dotProduct,indicator_dot]
  have v : IsValid G.matchingPolytope a 0 := fun x hx => by change a ⬝ᵥ x ≤ 0; rw [val]; exact neg_nonpos.mpr (pos x hx e)
  let F := inducedFace G.matchingPolytope w t
  let H := inducedFace G.matchingPolytope a 0
  by_contra! no
  have incl : F ⊆ H := by intro x hx; refine ⟨hx.1,?_⟩; rw [val]; exact neg_eq_zero.mpr (le_antisymm (no x hx) (pos x hx.1 e))
  have ne : H ≠ G.matchingPolytope := by intro h; have hh : charVec {e} ∈ H := h.symm ▸ single69 G e; have a0 := hh.2; rw [val] at a0; simp [charVec] at a0
  have eq := facet.2 H ⟨Or.inr (Or.inr ⟨a,0,⟨by intro eq; have hh := val (charVec {e}); simp [eq,charVec] at hh,v,facet.1.2.1.mono incl⟩,rfl⟩),facet.1.2.1.mono incl,ne⟩ incl
  have z : (0 : E → ℝ) ∈ inducedFace G.matchingPolytope w t := eq ▸ (show (0 : E → ℝ) ∈ H from ⟨zero69 G,by simp⟩)
  exact ht.ne (by simpa using z.2)

private lemma delete69 {E : Type*} [Fintype E] [DecidableEq E] (x a : E → ℝ) (e : E) : a ⬝ᵥ Function.update x e 0 = a ⬝ᵥ x - a e*x e := by
  have eq : Function.update x e 0 = x - x e • charVec {e} := by ext j; by_cases h : j=e <;> simp [Function.update,charVec,h]
  rw [eq,dotProduct_sub,dotProduct_smul,dotProduct_comm a (charVec {e}),indicator_dot]; simp [mul_comm]
private lemma odd_weights69 {V E : Type*} [Fintype V] [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) (poly : G.matchingPolytope = G.system67) (T : Finset V) (w : E → ℝ) (t k : ℝ) (ht : 0 < t) (hw : ∀ e, 0 ≤ w e) (facet : IsFacet G.matchingPolytope (inducedFace G.matchingPolytope w t)) (face : inducedFace G.matchingPolytope w t = inducedFace G.matchingPolytope (charVec (G.gamma T)) k) (e : E) : 0 < w e ↔ e ∈ G.gamma T := by
  classical
  let a := charVec (G.gamma T)
  obtain ⟨x,hx,positive⟩ := some_positive69 G w t ht facet (fun x hx => (poly ▸ hx).2.2) e
  have hx' : x ∈ inducedFace G.matchingPolytope a k := face ▸ hx
  let z := Function.update x e 0
  have hsys : x ∈ G.system67 := poly ▸ hx.1
  have lower j : z j ≤ x j := by by_cases h : j=e <;> simp [z,h,hsys.2.2]
  have zp : z ∈ G.matchingPolytope := by
    rw [poly]; refine ⟨fun v => (Finset.sum_le_sum (fun j _ => lower j)).trans (hsys.1 v),fun T hT ho => (Finset.sum_le_sum (fun j _ => lower j)).trans (hsys.2.1 T hT ho),?_⟩
    intro j; by_cases h : j=e <;> simp [z,h,hsys.2.2]
  have val (b : E → ℝ) : b ⬝ᵥ z = b ⬝ᵥ x - b e*x e := delete69 x b e
  have same : w e = 0 ↔ a e = 0 := by
    constructor
    · intro h; have hz : z ∈ inducedFace G.matchingPolytope w t := ⟨zp,by rw [val,h,hx.2]; ring⟩; have hh := (face ▸ hz : z ∈ inducedFace G.matchingPolytope a k).2; rw [val,hx'.2] at hh; exact (mul_eq_zero.mp (by linarith : a e*x e = 0)).resolve_right positive.ne'
    · intro h; have hz : z ∈ inducedFace G.matchingPolytope a k := ⟨zp,by rw [val,h,hx'.2]; ring⟩; have hh := (face.symm ▸ hz : z ∈ inducedFace G.matchingPolytope w t).2; rw [val,hx.2] at hh; exact (mul_eq_zero.mp (by linarith : w e*x e = 0)).resolve_right positive.ne'
  by_cases he : e ∈ G.gamma T
  · have nz : w e ≠ 0 := fun eq => by have heq := same.mp eq; simp [a,charVec,he] at heq
    simp [he,lt_of_le_of_ne (hw e) (Ne.symm nz)]
  · have eq := same.mpr (by simp [a,charVec,he]); simp [eq,he]

open scoped Sym2
namespace BlossomCount
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
theorem ends_eq (G : CombOpt.MatchingPolytope.Graph V E) (hG : G.IsLoopless) (e : E) :
    ∃ a b : V, a ≠ b ∧ G.ends e = s(a, b) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (G.ends e)
  refine ⟨a, b, ?_, hab.symm⟩
  intro h
  apply hG e
  rw [← hab]
  exact (Sym2.mk_isDiag_iff).2 h

theorem sum_charVec (M T : Finset E) :
    ∑ e ∈ T, charVec M e = ((T.filter (· ∈ M)).card : ℝ) := by
  classical
  simp [charVec]
  congr 1
  ext j; simp

private lemma bound (G : CombOpt.MatchingPolytope.Graph V E) (hG : G.IsLoopless) (M : Finset E) (hM : G.IsMatching M) (S : Finset V) : 2*((G.gamma S).filter (· ∈ M)).card ≤ S.card := by
  set T := (G.gamma S).filter (· ∈ M) with hT
  -- double counting: 2 |T| ≤ |S|
  have hdc : ∑ e ∈ T, (S.filter (fun v => v ∈ G.ends e)).card
      = ∑ v ∈ S, (T.filter (fun e => v ∈ G.ends e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hl : ∀ e ∈ T, (S.filter (fun v => v ∈ G.ends e)).card = 2 := by
    intro e he
    simp only [hT, Finset.mem_filter, Graph.gamma, Finset.mem_univ, true_and] at he
    obtain ⟨a, b, hne, hab⟩ := ends_eq G hG e
    have ha : a ∈ S := he.1 a (by rw [hab]; exact Sym2.mem_mk_left a b)
    have hb : b ∈ S := he.1 b (by rw [hab]; exact Sym2.mem_mk_right a b)
    have : S.filter (fun v => v ∈ G.ends e) = {a, b} := by
      ext w
      simp only [Finset.mem_filter, hab, Sym2.mem_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hb, Or.inr rfl⟩
    rw [this, Finset.card_pair hne]
  have hr : ∀ v ∈ S, (T.filter (fun e => v ∈ G.ends e)).card ≤ 1 := by
    intro v _
    refine le_trans (Finset.card_le_card ?_) (hM v)
    intro e he
    simp only [hT, Finset.mem_filter] at he ⊢
    exact ⟨he.1.2, he.2⟩
  have h2 : 2 * T.card ≤ S.card := by
    have e1 : ∑ e ∈ T, (S.filter (fun v => v ∈ G.ends e)).card = 2 * T.card := by
      rw [Finset.sum_congr rfl hl, Finset.sum_const, smul_eq_mul, mul_comm]
    have e2 : ∑ v ∈ S, (T.filter (fun e => v ∈ G.ends e)).card ≤ S.card := by
      calc _ ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum hr
        _ = S.card := by simp
    omega
  exact h2
end BlossomCount

private lemma inside_gamma69 {V E : Type*} [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) (S : Finset V) (e : E) : e ∈ G.gamma S ↔ ∀ a ∈ G.ends e, a ∈ S := by classical simp [Graph.gamma]
private lemma blossom_nodes {V E : Type*} [Fintype V] [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) (hG : G.IsLoopless) (S T : Finset V) (size : 3 ≤ T.card) (ends : ∀ a, a ∈ S ↔ ∃ e ∈ G.gamma T, a ∈ G.ends e) (miss : ∀ v, ∃ M : Finset E, G.IsMatching M ∧ (∑ e ∈ G.gamma T, charVec M e) = ((T.card : ℝ)-1)/2 ∧ ∀ e ∈ M, v ∉ G.ends e) : S = T := by
  classical
  apply Finset.Subset.antisymm
  · intro a ha; obtain ⟨e,he,m⟩ := (ends a).mp ha; exact ((inside_gamma69 G T e).mp he) a m
  · intro u hu; by_contra outside
    have eraseSize := Finset.card_erase_of_mem hu
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (T.erase u).card by omega)
    obtain ⟨M,hm,tight,uncovered⟩ := miss v
    let A := (T.erase u).erase v
    have incl : (G.gamma T).filter (· ∈ M) ⊆ (G.gamma A).filter (· ∈ M) := by
      intro e he; obtain ⟨hT,hM⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨(inside_gamma69 G A e).mpr ?_,hM⟩
      intro a ha; have haS := (ends a).mpr ⟨e,hT,ha⟩
      exact Finset.mem_erase.mpr ⟨fun eq => uncovered e hM (eq ▸ ha),Finset.mem_erase.mpr ⟨fun eq => outside (eq ▸ haS),((inside_gamma69 G T e).mp hT) a ha⟩⟩
    have small := (Nat.mul_le_mul_left 2 (Finset.card_le_card incl)).trans (BlossomCount.bound G hG M hm A)
    have acard : A.card + 2 = T.card := by dsimp [A]; have := Finset.card_erase_of_mem hv; omega
    rw [BlossomCount.sum_charVec] at tight
    have hreal : (2 : ℝ)*(((G.gamma T).filter (· ∈ M)).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast small
    have ar : (A.card : ℝ)+2 = (T.card : ℝ) := by exact_mod_cast acard
    linarith

theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : CombOpt.MatchingPolytope.Graph V E) (hG : G.IsLoopless)
    (w : E → ℝ) (t : ℝ) (hvalid : IsValid G.matchingPolytope w t)
    (hfacet : IsFacet G.matchingPolytope (inducedFace G.matchingPolytope w t))
    (hw : ∀ e : E, 0 ≤ w e)
    (hmiss : ∀ v : V, ∃ M : Finset E, G.IsMatching M ∧ w ⬝ᵥ charVec M = t ∧
      ∀ e ∈ M, v ∉ G.ends e)
    (S : Finset V) (hS : ∀ v : V, v ∈ S ↔ ∃ e : E, 0 < w e ∧ v ∈ G.ends e)
    (M : Finset E) (hM : G.IsMatching M) (hMt : w ⬝ᵥ charVec M = t) :
    ∑ e ∈ G.gamma S, charVec M e = ((S.card : ℝ) - 1) / 2 := by
  classical
  have poly := CombOpt.MatchingPolytope.theorem_6_20 G hG
  have ht := positive_rhs69 G w t hvalid hfacet hw
  obtain ⟨row,face⟩ := get_row69 (row69 G) bound69 G.matchingPolytope _ (fun x => by rw [poly]; exact rows69 G x) hfacet (fun A b => CombOpt.MatchingPolytope.corollary_6_19 (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) A b)
  rcases row with v | T | e
  · obtain ⟨N,hm,val,missing⟩ := hmiss v
    have hn : charVec N ∈ inducedFace G.matchingPolytope w t := ⟨match_mem hm,val⟩
    have eq := (face ▸ hn : charVec N ∈ inducedFace G.matchingPolytope _ _).2
    have emp : (G.cut {v}).filter (· ∈ N) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro j hj
      simp only [Finset.mem_filter,Graph.cut,Finset.mem_univ,true_and,Finset.mem_singleton] at hj
      obtain ⟨⟨a,ha,rfl⟩,_⟩ := hj.1; exact missing j hj.2 ha
    simp [row69,bound69,indicator_dot,BlossomCount.sum_charVec,emp] at eq
  · change inducedFace G.matchingPolytope w t = inducedFace G.matchingPolytope (charVec (G.gamma T.val)) (((T.val.card : ℝ)-1)/2) at face
    have tight {N : Finset E} (hm : G.IsMatching N) (val : w ⬝ᵥ charVec N = t) : (∑ e ∈ G.gamma T.val, charVec N e) = ((T.val.card : ℝ)-1)/2 := by
      have hn : charVec N ∈ inducedFace G.matchingPolytope w t := ⟨match_mem hm,val⟩
      rw [← indicator_dot]; exact (face ▸ hn : charVec N ∈ inducedFace G.matchingPolytope _ _).2
    have nodes := blossom_nodes G hG S T.val T.property.1 (fun a => by rw [hS a]; simp_rw [odd_weights69 G poly T.val w t _ ht hw hfacet face]) (fun v => by obtain ⟨N,hm,val,miss⟩ := hmiss v; exact ⟨N,hm,tight hm val,miss⟩)
    rw [nodes]; exact tight hM hMt
  · obtain ⟨x,hx,pos⟩ := some_positive69 G w t ht hfacet (fun x hx => (poly ▸ hx).2.2) e
    have eq := (face ▸ hx : x ∈ inducedFace G.matchingPolytope _ _).2
    simp [row69,bound69,neg_dotProduct,indicator_dot] at eq
    linarith
