-- Prove2me | solution 1 for OnlineCRS.Matching.selectability_event
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:49.454536+00:00
-- url     : https://prove2.me/submissions/bc7fbb32-4000-40ff-bedd-6ad10486ec4b

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Notation.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_80.hex_d4.Def_OnlineCRS_Matching_Model
set_option autoImplicit false
set_option maxHeartbeats 2000000
/- Helper proofs adapted, with proof bodies retained, from public accepted Prove2Me
submission 728b439d-d65f-49a6-8221-a57189bf41a6 by sometik179, for matching OCRS.
Original mathematical source: Feldman, Svensson, and Zenklusen, Theorem 2.7.
The target-specific event equivalence and exponential conversion are proved below. -/
-- BEGIN FiniteWeights
noncomputable section
namespace OCRSMatchingProof
open OnlineCRS.Matroid
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

def finsetBoolEquiv : Finset α ≃ (α → Bool) where
  toFun A i := decide (i ∈ A)
  invFun f := Finset.univ.filter (fun i => f i = true)
  left_inv A := by ext i; simp
  right_inv f := by funext i; simp

lemma sum_finset_prod (f : α → Bool → ℝ) :
    (∑ A : Finset α, ∏ i, f i (decide (i ∈ A))) = ∏ i, (f i true + f i false) := by
  calc
    _ = ∑ c : α → Bool, ∏ i, f i (c i) :=
      Fintype.sum_equiv finsetBoolEquiv _ _ (fun _ => rfl)
    _ = ∏ i, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ = _ := by simp only [Fintype.sum_bool]

lemma sum_finset_finset_prod (f : α → Bool → Bool → ℝ) :
    (∑ K : Finset α, ∑ A : Finset α,
      ∏ i, f i (decide (i ∈ K)) (decide (i ∈ A))) =
    ∏ i, (f i true true + f i true false + (f i false true + f i false false)) := by
  simp_rw [sum_finset_prod]
  exact sum_finset_prod (fun i b => f i b true + f i b false)

lemma activeProb_nonneg (p : α → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (A : Finset α) :
    0 ≤ activeProb p A := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

lemma sum_activeProb (p : α → ℝ) : (∑ A : Finset α, activeProb p A) = 1 := by
  have h := sum_finset_prod (fun i b => if b then p i else 1-p i)
  simpa [activeProb] using h

end OCRSMatchingProof
end
-- END FiniteWeights

-- BEGIN FiniteWeightsEvent
noncomputable section
namespace OCRSMatchingProof
open OnlineCRS.Matroid
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

def edgeLocalWeight (q p : α → ℝ) (e : α) (D : Finset α) (i : α) (k a : Bool) : ℝ :=
  (if k then q i else 1-q i) * (if a then p i else 1-p i) *
    if (i = e → k = true) ∧ (i ∈ D → ¬(k = true ∧ a = true)) then 1 else 0

omit [Fintype α] in
lemma edgeLocalWeight_sum (q p : α → ℝ) (e : α) (D : Finset α) (he : e ∉ D) (i : α) :
    edgeLocalWeight q p e D i true true + edgeLocalWeight q p e D i true false +
    (edgeLocalWeight q p e D i false true + edgeLocalWeight q p e D i false false) =
    (if i=e then q e else 1) * (if i∈D then 1-q i*p i else 1) := by
  by_cases hi : i=e
  · subst i
    simp [edgeLocalWeight,he]
    ring
  · by_cases hd : i∈D <;> simp [edgeLocalWeight,hi,hd] <;> ring

lemma successful_event_prod (q p : α → ℝ) (e : α) (D K A : Finset α) :
    activeProb q K * activeProb p A *
      (if e ∈ K ∧ ∀ i ∈ D, ¬(i ∈ K ∧ i ∈ A) then (1 : ℝ) else 0) =
    ∏ i, edgeLocalWeight q p e D i (decide (i∈K)) (decide (i∈A)) := by
  have he : (∀ i : α, (i=e → i∈K) ∧ (i∈D → ¬(i∈K ∧ i∈A))) ↔
      e∈K ∧ ∀ i∈D, ¬(i∈K ∧ i∈A) := by
    constructor
    · intro h
      exact ⟨(h e).1 rfl, fun i hi => (h i).2 hi⟩
    · rintro ⟨hk,hd⟩ i
      exact ⟨fun h => h ▸ hk, fun h => hd i h⟩
  simp only [edgeLocalWeight, decide_eq_true_eq]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Fintype.prod_ite_zero]
  simp only [he]
  split_ifs
  · simp_rw [← mul_ite]
    rw [Finset.prod_mul_distrib]
    rfl
  · rfl

lemma successful_event_mass (q p : α → ℝ) (e : α) (D : Finset α) (he : e ∉ D) :
    (∑ K : Finset α, ∑ A : Finset α,
      activeProb q K * activeProb p A *
        (if e ∈ K ∧ ∀ i ∈ D, ¬(i ∈ K ∧ i ∈ A) then (1 : ℝ) else 0)) =
    q e * ∏ i ∈ D, (1-q i*p i) := by
  simp_rw [successful_event_prod]
  rw [sum_finset_finset_prod]
  simp_rw [edgeLocalWeight_sum q p e D he]
  rw [Finset.prod_mul_distrib]
  simp

end OCRSMatchingProof
end
-- END FiniteWeightsEvent

-- BEGIN Inclusion
noncomputable section
namespace OCRSMatchingProof
open OnlineCRS.Matching

lemma incl_bounds {E : Type} (x : E → ℝ) (e : E) : 0 ≤ incl x e ∧ incl x e ≤ 1 := by
  unfold incl
  split_ifs with hx hz
  · norm_num
  · have ht : 0 < x e := lt_of_le_of_ne hx (Ne.symm hz)
    have he : Real.exp (-x e) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have hl := Real.add_one_le_exp (-x e)
    constructor
    · exact div_nonneg (by linarith) ht.le
    · exact (div_le_one ht).mpr (by linarith)
  · norm_num

lemma incl_mul {E : Type} (x : E → ℝ) (e : E) (hx : 0 ≤ x e) :
    incl x e * x e = 1 - Real.exp (-x e) := by
  unfold incl
  rw [if_pos hx]
  split_ifs with hz
  · simp [hz]
  · exact div_mul_cancel₀ _ hz

lemma exp_neg_le_incl {E : Type} (x : E → ℝ) (e : E) (hx : 0 ≤ x e) :
    Real.exp (-x e) ≤ incl x e := by
  by_cases hz : x e = 0
  · simp [incl,hz]
  have ht : 0 < x e := lt_of_le_of_ne hx (Ne.symm hz)
  rw [incl,if_pos hx,if_neg hz,le_div_iff₀ ht]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x e)) (Real.exp_pos (-x e)).le
  have he : Real.exp (x e) * Real.exp (-x e) = 1 := by rw [← Real.exp_add]; simp
  rw [he] at h
  nlinarith

end OCRSMatchingProof
end
-- END Inclusion

-- BEGIN GraphFamilies
noncomputable section
namespace OCRSMatchingProof
open OnlineCRS.Matching OnlineCRS.Matroid EdmondsMatching65.Polyhedron
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] in
lemma mem_famK (G : EdmondsMatching65.Polyhedron.Graph V E) (K I : Finset E) :
    I ∈ famK G K ↔ I ⊆ K ∧ IsMatching G I := by
  simp [famK]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma matching_empty (G : EdmondsMatching65.Polyhedron.Graph V E) : IsMatching G ∅ := by simp [IsMatching]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma matching_mono (G : EdmondsMatching65.Polyhedron.Graph V E) {I J : Finset E} (h : IsMatching G I) (hJI : J ⊆ I) :
    IsMatching G J := by
  intro e he f hf hne v hv
  exact h e (hJI he) f (hJI hf) hne v hv

omit [Fintype V] [DecidableEq V] in
lemma famK_greedy (G : EdmondsMatching65.Polyhedron.Graph V E) (K : Finset E) : IsGreedyFamily (IsMatching G) (famK G K) := by
  refine ⟨(mem_famK G K ∅).mpr ⟨Finset.empty_subset _,matching_empty G⟩,?_,?_⟩
  · intro I hI J hJI
    have h := (mem_famK G K I).mp hI
    exact (mem_famK G K J).mpr ⟨hJI.trans h.1,matching_mono G h.2 hJI⟩
  · intro I hI
    exact ((mem_famK G K I).mp hI).2

omit [Fintype V] [DecidableEq V] in
lemma mem_edgeStar (G : EdmondsMatching65.Polyhedron.Graph V E) (u : V) (e : E) : e ∈ edgeStar G u ↔ u ∈ G.ends e := by
  simp [edgeStar]

omit [Fintype V] [DecidableEq V] in
lemma edge_not_otherIncident (G : EdmondsMatching65.Polyhedron.Graph V E) (u v : V) (e : E) :
    e ∉ otherIncident G u v e := by simp [otherIncident]

omit [Fintype V] [DecidableEq V] in
lemma mem_otherIncident (G : EdmondsMatching65.Polyhedron.Graph V E) (u v : V) (e f : E) :
    f ∈ otherIncident G u v e ↔ (u ∈ G.ends f ∨ v ∈ G.ends f) ∧ f ≠ e := by
  simp [otherIncident,edgeStar]

omit [Fintype V] [DecidableEq V] in
lemma successful_selectable (G : EdmondsMatching65.Polyhedron.Graph V E) (A K : Finset E) (e : E) (u v : V)
    (he : G.ends e = s(u,v)) (heK : e ∈ K)
    (havoid : ∀ f ∈ otherIncident G u v e, ¬(f ∈ K ∧ f ∈ A)) :
    Selectable (famK G K) A e := by
  intro I hIA hI
  have hIK := ((mem_famK G K I).mp hI).1
  have hmatch := ((mem_famK G K I).mp hI).2
  have hconf : ∀ f ∈ I, f ≠ e → ∀ w : V, w ∈ G.ends e → w ∉ G.ends f := by
    intro f hf hfe w hwe hwf
    have hw : w = u ∨ w = v := by simpa [he] using hwe
    have hN : f ∈ otherIncident G u v e := by
      apply (mem_otherIncident G u v e f).mpr
      refine ⟨?_,hfe⟩
      rcases hw with rfl | rfl
      · exact Or.inl hwf
      · exact Or.inr hwf
    exact havoid f hN ⟨hIK hf,hIA hf⟩
  apply (mem_famK G K (insert e I)).mpr
  refine ⟨Finset.insert_subset heK hIK,?_⟩
  intro f hfIns g hgIns hfg w hwf
  rcases Finset.mem_insert.mp hfIns with rfl | hf
  · rcases Finset.mem_insert.mp hgIns with rfl | hg
    · exact (hfg rfl).elim
    · exact hconf g hg (Ne.symm hfg) w hwf
  · rcases Finset.mem_insert.mp hgIns with rfl | hg
    · exact fun hwe => hconf f hf hfg w hwe hwf
    · exact hmatch f hf g hg hfg w hwf

end OCRSMatchingProof
end
-- END GraphFamilies


open OnlineCRS.Matching

/-- Proof of Theorem 2.7, p. 13: selectability for the sampled matching family. -/
theorem solution {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : EdmondsMatching65.Polyhedron.Graph V E)
    (K A : Finset E) (g : E) (u v : V)
    (hg : G.ends g = s(u, v)) :
    OnlineCRS.Matroid.Selectable (famK G K) A g ↔
      g ∈ K ∧ A ∩ K ∩ otherIncident G u v g = ∅ := by
  classical
  constructor
  · intro h
    have hempty : (∅ : Finset E) ∈ famK G K :=
      (OCRSMatchingProof.mem_famK G K ∅).mpr
        ⟨Finset.empty_subset _, OCRSMatchingProof.matching_empty G⟩
    have hgK : g ∈ K := by
      have hsingle := (OCRSMatchingProof.mem_famK G K {g}).mp
        (h ∅ (Finset.empty_subset _) hempty)
      exact hsingle.1 (Finset.mem_singleton_self g)
    refine ⟨hgK, ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    rcases Finset.mem_inter.mp hf with ⟨hfAK, hfD⟩
    rcases Finset.mem_inter.mp hfAK with ⟨hfA, hfK⟩
    rcases (OCRSMatchingProof.mem_otherIncident G u v g f).mp hfD with ⟨hfends, hfg⟩
    have hfFam : ({f} : Finset E) ∈ famK G K := by
      apply (OCRSMatchingProof.mem_famK G K {f}).mpr
      refine ⟨Finset.singleton_subset_iff.mpr hfK, ?_⟩
      intro a ha b hb hab
      have haeq : a = f := Finset.mem_singleton.mp ha
      have hbeq : b = f := Finset.mem_singleton.mp hb
      exact (hab (haeq.trans hbeq.symm)).elim
    have hmatch := ((OCRSMatchingProof.mem_famK G K (insert g {f})).mp
      (h {f} (Finset.singleton_subset_iff.mpr hfA) hfFam)).2
    have hdisj := hmatch g (Finset.mem_insert_self _ _) f
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Ne.symm hfg)
    rcases hfends with hu | hv
    · exact hdisj u (by simp [hg]) hu
    · exact hdisj v (by simp [hg]) hv
  · rintro ⟨hgK, hnone⟩
    apply OCRSMatchingProof.successful_selectable G A K g u v hg hgK
    intro f hf hfa
    have hfmem : f ∈ A ∩ K ∩ otherIncident G u v g :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hfa.2, hfa.1⟩, hf⟩
    rw [hnone] at hfmem
    exact Finset.notMem_empty f hfmem



