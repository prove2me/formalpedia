-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.fully_dynamic_weighted_from_unweighted
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T00:00:01.520354+00:00
-- url     : https://prove2.me/submissions/4bd5a9d0-5bdd-451d-9228-93fc1f2da746

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
import Definitions.hex_76.hex_56.Def_VehicleRoutingSurvey_Routing_ArithmeticMachine

/- weighted-reduction-lift.lean -/
section
set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Weight classes occupy disjoint intervals of vertex labels. -/
def liftClassEdge (n bucket : ℕ) (e : Edge) : Edge :=
  ⟨e.id, n * bucket + e.u, n * bucket + e.v, 1⟩

/-- Decoding uses the first endpoint's class, so a reversed edge in the
subroutine output receives the same weight as the forward orientation. -/
def decodeClassEdge (n : ℕ) (scale : ℕ → ℝ) (e : Edge) : Edge :=
  ⟨e.id, e.u % n, e.v % n, scale (e.u / n) * e.weight⟩

theorem decode_lifted_endpoints (n bucket : ℕ) (scale : ℕ → ℝ) (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (w : ℝ) :
    decodeClassEdge n scale {liftClassEdge n bucket e with weight := w} =
      {e with weight := scale bucket * w} := by
  simp [decodeClassEdge, liftClassEdge, Nat.mul_add_div (by omega : 0 < n),
    Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

def packedOutputRow (s : ArithmeticState) (i : ℕ) : Edge :=
  ⟨s.nm (3*i+1), s.nm (3*i+2), s.nm (3*i+3), s.rm i⟩

/-- Pull a quadratic-form test vector back to all vertex copies. -/
noncomputable def classTest (n : ℕ) (scale : ℕ → ℝ) (x : ℕ → ℝ) (v : ℕ) : ℝ :=
  Real.sqrt (scale (v / n)) * x (v % n)

theorem classTest_energy (n : ℕ) (scale : ℕ → ℝ) (x : ℕ → ℝ) (e : Edge)
    (hc : e.u / n = e.v / n) (hs : 0 ≤ scale (e.u / n)) :
    e.weight * (classTest n scale x e.u - classTest n scale x e.v)^2 =
      (decodeClassEdge n scale e).weight *
        (x (decodeClassEdge n scale e).u - x (decodeClassEdge n scale e).v)^2 := by
  simp only [classTest, decodeClassEdge, ← hc, ← mul_sub, mul_pow, Real.sq_sqrt hs]
  ring

def edgeSum (G : Graph) (x : ℕ → ℝ) : ℝ :=
  (G.map fun e => e.weight * (x e.u - x e.v)^2).sum

theorem decodeClass_energy (n : ℕ) (scale : ℕ → ℝ) (x : ℕ → ℝ) (G : Graph)
    (hc : ∀ e ∈ G, e.u / n = e.v / n) (hs : ∀ j, 0 ≤ scale j) :
    edgeSum G (classTest n scale x) = edgeSum (G.map (decodeClassEdge n scale)) x := by
  unfold edgeSum
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  exact classTest_energy n scale x e (hc e he) (hs _)

theorem decodeClass_approx (n : ℕ) (scale : ℕ → ℝ) (G H : Graph) (ε : ℝ)
    (hG : ∀ e ∈ G, e.u / n = e.v / n) (hH : ∀ e ∈ H, e.u / n = e.v / n)
    (hs : ∀ j, 0 ≤ scale j)
    (hApprox : ∀ y, (1-ε)*edgeSum G y ≤ edgeSum H y ∧ edgeSum H y ≤ (1+ε)*edgeSum G y) :
    ∀ x, (1-ε)*edgeSum (G.map (decodeClassEdge n scale)) x ≤
      edgeSum (H.map (decodeClassEdge n scale)) x ∧
      edgeSum (H.map (decodeClassEdge n scale)) x ≤ (1+ε)*edgeSum (G.map (decodeClassEdge n scale)) x := by
  intro x
  simpa only [decodeClass_energy n scale x G hG hs, decodeClass_energy n scale x H hH hs]
    using hApprox (classTest n scale x)

open SpectralSparsify.Sampling

private theorem singleEdge_form {n : ℕ} (e : Edge) (hu : e.u < n) (hv : e.v < n)
    (hne : e.u ≠ e.v) (x : ℕ → ℝ) :
    lapForm (pairWeights n [e]) (fun v => x v.val) = e.weight * (x e.u - x e.v)^2 := by
  classical
  let a : Fin n := ⟨e.u, hu⟩
  let b : Fin n := ⟨e.v, hv⟩
  have hij : a ≠ b := fun h => hne (congrArg Fin.val h)
  have hPair (u v : Fin n) : pairWeights n [e] u v * (x u.val - x v.val)^2 =
      (if u = a then if v = b then e.weight * (x e.u - x e.v)^2 else 0 else 0) +
      (if u = b then if v = a then e.weight * (x e.u - x e.v)^2 else 0 else 0) := by
    have hau : e.u = u.val ↔ u = a := by change a.val = u.val ↔ u = a; simp [Fin.ext_iff, eq_comm]
    have hav : e.u = v.val ↔ v = a := by change a.val = v.val ↔ v = a; simp [Fin.ext_iff, eq_comm]
    have hbu : e.v = u.val ↔ u = b := by change b.val = u.val ↔ u = b; simp [Fin.ext_iff, eq_comm]
    have hbv : e.v = v.val ↔ v = b := by change b.val = v.val ↔ v = b; simp [Fin.ext_iff, eq_comm]
    simp only [pairWeights, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hau, hav, hbu, hbv]
    by_cases ua : u = a <;> by_cases vb : v = b <;> by_cases ub : u = b <;> by_cases va : v = a <;>
      simp_all [a,b,Fin.ext_iff] <;> ring <;> tauto
  unfold lapForm
  simp_rw [hPair, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel, a, b] <;> ring

theorem graph_form_eq_edgeSum (n : ℕ) (G : Graph) (x : ℕ → ℝ)
    (hEndpoints : ∀ e ∈ G, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) :
    lapForm (pairWeights n G) (fun v => x v.val) = edgeSum G x := by
  induction G with
  | nil => simp [lapForm, pairWeights, edgeSum]
  | cons e es ih =>
    obtain ⟨hu,hv,hne⟩ := hEndpoints e (by simp)
    have ht := ih (fun f hf => hEndpoints f (by simp [hf]))
    have hp (u v : Fin n) : pairWeights n (e :: es) u v =
        pairWeights n [e] u v + pairWeights n es u v := by simp [pairWeights]
    have hadd : lapForm (pairWeights n (e :: es)) (fun v => x v.val) =
        lapForm (pairWeights n [e]) (fun v => x v.val) +
        lapForm (pairWeights n es) (fun v => x v.val) := by
      simp [lapForm, hp, add_mul, Finset.sum_add_distrib, mul_add]
    rw [hadd, ht, singleEdge_form e hu hv hne]
    simp [edgeSum]

def liftedInput {K : ℕ} (n : ℕ) (bucket : Edge → Fin K) (G : Graph) : Graph :=
  G.map fun e => liftClassEdge n (bucket e).val e

theorem liftedInput_valid {K n : ℕ} (bucket : Edge → Fin K) {G : Graph} (hg : ValidGraph n G) :
    ValidGraph (n*K) (liftedInput n bucket G) := by
  constructor
  · simpa [liftedInput, liftClassEdge, List.map_map, Function.comp_def] using hg.1
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hu,hv,hne,_⟩ := hg.2 e he
    have hb := Nat.mul_le_mul_left n (Nat.succ_le_of_lt (bucket e).isLt)
    rw [Nat.mul_succ] at hb
    exact ⟨by dsimp [liftClassEdge]; omega, by dsimp [liftClassEdge]; omega,
      by dsimp [liftClassEdge]; omega, by norm_num [liftClassEdge]⟩

theorem liftedInput_class {K n : ℕ} (bucket : Edge → Fin K) {G : Graph} (hg : ValidGraph n G)
    (f : Edge) (hf : f ∈ liftedInput n bucket G) : f.u / n = f.v / n := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hu,hv,_,_⟩ := hg.2 e he
  simp [liftClassEdge, Nat.mul_add_div (by omega : 0 < n),
    Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv]

theorem decoded_liftedInput {K n : ℕ} (bucket : Edge → Fin K) (scale : ℕ → ℝ)
    {G : Graph} (hg : ValidGraph n G) :
    (liftedInput n bucket G).map (decodeClassEdge n scale) =
      G.map (fun e => {e with weight := scale (bucket e).val}) := by
  unfold liftedInput
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  simpa [liftClassEdge] using decode_lifted_endpoints n (bucket e).val scale e
    (hg.2 e he).1 (hg.2 e he).2.1 1

theorem liftedInput_weightBound {K : ℕ} (n : ℕ) (bucket : Edge → Fin K) (G : Graph) :
    WeightBound 0 (n*K) (liftedInput n bucket G) := by
  intro f hf
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
  simp [liftClassEdge]

theorem deliver_lifted_insert {K n m : ℕ} (bucket : Edge → Fin K) (G : Graph) (e : Edge)
    (hG : ValidGraph n (G ++ [e])) (hm : (G ++ [e]).length ≤ m) :
    let f := liftClassEdge n (bucket e).val e
    deliver (n*K) m 0 false (liftedInput n bucket G) ([0,f.id,f.u,f.v],[1]) =
      some (liftedInput n bucket (G ++ [e])) := by
  classical
  let f := liftClassEdge n (bucket e).val e
  have hAppend : liftedInput n bucket (G ++ [e]) = liftedInput n bucket G ++ [f] := by
    simp [liftedInput, f]
  have hv := liftedInput_valid bucket hG
  have hw := liftedInput_weightBound n bucket (G ++ [e])
  have hLen : (liftedInput n bucket (G ++ [e])).length ≤ m := by simpa [liftedInput] using hm
  rw [hAppend] at hv hw hLen ⊢
  change (if ¬ (false : Bool) = true ∧ ValidGraph (n*K) (liftedInput n bucket G ++ [f]) ∧
      (liftedInput n bucket G ++ [f]).length ≤ m ∧ WeightBound 0 (n*K) (liftedInput n bucket G ++ [f])
    then some (liftedInput n bucket G ++ [f]) else none) = _
  rw [if_pos ⟨by decide,hv,hLen,hw⟩]

theorem deliver_lifted_delete {K n m : ℕ} (bucket : Edge → Fin K) (G : Graph) (id : ℕ)
    (h : ∃ e ∈ G, e.id = id) :
    deliver (n*K) m 0 false (liftedInput n bucket G) ([1,id],[]) =
      some (liftedInput n bucket (G.filter fun e => decide (e.id ≠ id))) := by
  simpa [deliver, liftedInput, liftClassEdge, List.filter_map, Function.comp_def, h]

theorem decoded_output_support {K n : ℕ} (bucket : Edge → Fin K) (scale : ℕ → ℝ)
    {G H : Graph} (hg : ValidGraph n G) (hs : ∀ k, 0 ≤ scale k)
    (hH : ReweightedSubgraph (n*K) (liftedInput n bucket G) H) :
    ReweightedSubgraph n G (H.map (decodeClassEdge n scale)) := by
  constructor
  · simpa [decodeClassEdge,List.map_map,Function.comp_def] using hH.1
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,_,_,hw,l,hl,hid,hEnds⟩ := hH.2 e he
    obtain ⟨g,hgmem,rfl⟩ := List.mem_map.mp hl
    obtain ⟨hu,hv,hne,_⟩ := hg.2 g hgmem
    have hU : (liftClassEdge n (bucket g).val g).u % n = g.u := by simp [liftClassEdge,Nat.mod_eq_of_lt hu]
    have hV : (liftClassEdge n (bucket g).val g).v % n = g.v := by simp [liftClassEdge,Nat.mod_eq_of_lt hv]
    have hw' := mul_nonneg (hs (e.u / n)) hw
    rcases hEnds with ⟨eu,ev⟩ | ⟨eu,ev⟩
    · exact ⟨by simpa [decodeClassEdge,eu,hU] using hu, by simpa [decodeClassEdge,ev,hV] using hv,
        by simpa [decodeClassEdge,eu,ev,hU,hV] using hne, hw', g,hgmem,hid,
        Or.inl ⟨(congrArg (· % n) eu).trans hU,(congrArg (· % n) ev).trans hV⟩⟩
    · exact ⟨by simpa [decodeClassEdge,eu,hV] using hv, by simpa [decodeClassEdge,ev,hU] using hu,
        by simpa [decodeClassEdge,eu,ev,hU,hV] using hne.symm, hw', g,hgmem,hid,
        Or.inr ⟨(congrArg (· % n) eu).trans hV,(congrArg (· % n) ev).trans hU⟩⟩

/-- The finite vertex table covers legal lifted labels. While the child
is preparing a row its endpoints may hold arbitrary intermediate values. -/
def LegalRowMirror (n N cap : ℕ) (scale : ℕ → ℝ) (child parent : ArithmeticState) : Prop :=
  child.nm 0 = parent.nm 0 ∧
    ∀ i < cap, (packedOutputRow child i).u < N → (packedOutputRow child i).v < N →
      packedOutputRow parent i = decodeClassEdge n scale (packedOutputRow child i)

theorem legalRowMirror_zero (n N cap : ℕ) (scale : ℕ → ℝ) (child parent : ArithmeticState)
    (hChildNat : ∀ a, child.nm a = 0) (hChildReal : ∀ a, child.rm a = 0)
    (hParentNat : ∀ a ≤ 3*cap, parent.nm a = 0)
    (hParentReal : ∀ a < cap, parent.rm a = 0) :
    LegalRowMirror n N cap scale child parent := by
  refine ⟨(hChildNat 0).trans (hParentNat 0 (Nat.zero_le _)).symm,?_⟩
  intro i hi _ _
  simp [packedOutputRow,decodeClassEdge,hChildNat,hChildReal,hParentReal i hi,
    hParentNat (3*i+1) (by omega),hParentNat (3*i+2) (by omega),hParentNat (3*i+3) (by omega)]

theorem legalRowMirror_output {n N cap : ℕ} {scale : ℕ → ℝ} {c p : ArithmeticState}
    (h : LegalRowMirror n N cap scale c p) (hcap : c.nm 0 ≤ cap)
    (hEnds : ∀ e ∈ readOutput c, e.u < N ∧ e.v < N) :
    readOutput p = (readOutput c).map (decodeClassEdge n scale) := by
  change (List.range (p.nm 0)).map (packedOutputRow p) = ((List.range (c.nm 0)).map (packedOutputRow c)).map _
  rw [← h.1,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hmem : packedOutputRow c i ∈ readOutput c := List.mem_map.mpr ⟨i,hi,rfl⟩
  exact h.2 i ((List.mem_range.mp hi).trans_le hcap) (hEnds _ hmem).1 (hEnds _ hmem).2

theorem legalRowMirror_update {n N cap j : ℕ} {scale : ℕ → ℝ} {c p c' p' : ArithmeticState}
    (h : LegalRowMirror n N cap scale c p) (hLen : c'.nm 0 = p'.nm 0)
    (hOther : ∀ i < cap, i ≠ j → packedOutputRow c' i = packedOutputRow c i ∧
      packedOutputRow p' i = packedOutputRow p i)
    (hNew : j < cap → (packedOutputRow c' j).u < N → (packedOutputRow c' j).v < N →
      packedOutputRow p' j = decodeClassEdge n scale (packedOutputRow c' j)) :
    LegalRowMirror n N cap scale c' p' := by
  refine ⟨hLen,?_⟩
  intro i hi hu hv
  by_cases hij : i = j
  · subst i; exact hNew hi hu hv
  · obtain ⟨hc,hp⟩ := hOther i hi hij
    rw [hc] at hu hv ⊢
    rw [hp]
    exact h.2 i hi hu hv

theorem legalRowMirror_frame {n N cap : ℕ} {scale : ℕ → ℝ} {c p c' p' : ArithmeticState}
    (h : LegalRowMirror n N cap scale c p)
    (hcn : ∀ a ≤ 3*cap, c'.nm a = c.nm a) (hcr : ∀ a < cap, c'.rm a = c.rm a)
    (hpn : ∀ a ≤ 3*cap, p'.nm a = p.nm a) (hpr : ∀ a < cap, p'.rm a = p.rm a) :
    LegalRowMirror n N cap scale c' p' := by
  apply legalRowMirror_update (j := cap) h
  · rw [hcn 0 (Nat.zero_le _),hpn 0 (Nat.zero_le _)]
    exact h.1
  · intro i hi _
    have h1 : 3*i+1 ≤ 3*cap := by omega
    have h2 : 3*i+2 ≤ 3*cap := by omega
    have h3 : 3*i+3 ≤ 3*cap := by omega
    simp [packedOutputRow,hcn _ h1,hcn _ h2,hcn _ h3,hcr _ hi,hpn _ h1,hpn _ h2,hpn _ h3,hpr _ hi]
  · exact fun hi => (Nat.lt_irrefl _ hi).elim

/-- The physical mirror only needs one slot per allowed input edge. -/
theorem reweightedSubgraph_length_le {n : ℕ} {G H : Graph}
    (h : ReweightedSubgraph n G H) : H.length ≤ G.length := by
  classical
  have hids : (H.map Edge.id).toFinset ⊆ (G.map Edge.id).toFinset := by
    intro id hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨_,_,_,_,f,hf,hid,_⟩ := h.2 e he
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨f,hf,hid.symm⟩
  simpa only [List.toFinset_card_of_nodup h.1, List.length_map] using
    (Finset.card_le_card hids).trans (List.toFinset_card_le (G.map Edge.id))

/-- A successful child yield only exposes legal rows within the mirrored
capacity, even if its work in between yields used arbitrary scratch rows. -/
theorem legalRowMirror_successfulYield {n N cap : ℕ} {scale : ℕ → ℝ}
    {c p : ArithmeticState} {U : Graph}
    (h : LegalRowMirror n N cap scale c p) (hcap : U.length ≤ cap)
    (hsub : ReweightedSubgraph N U (readOutput c)) :
    readOutput p = (readOutput c).map (decodeClassEdge n scale) := by
  have hbound := (reweightedSubgraph_length_le hsub).trans hcap
  exact legalRowMirror_output h (by simpa [readOutput] using hbound)
    (fun e he => ⟨(hsub.2 e he).1,(hsub.2 e he).2.1⟩)

end AdaptiveRefresh.Main.Reduction
end

/- weighted-bucketing.lean -/
section
set_option autoImplicit false
open Matrix SpectralSparsify.Sampling WeightedSpectralSketch.LowerBound

namespace AdaptiveRefresh.Main.Reduction

-- These bridge lemmas also appear in the proof of Property 3.1.
private lemma pairWeights_symm (n : ℕ) (G : Graph) (u v : Fin n) :
    pairWeights n G u v = pairWeights n G v u := by
  simp only [pairWeights]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact propext (by tauto)

private lemma pairWeights_diag_of (n : ℕ) (G : Graph) (hdiag : ∀ e ∈ G, e.u ≠ e.v) (u : Fin n) :
    pairWeights n G u u = 0 := by
  simp only [pairWeights]
  have hzero : ∀ e ∈ G,
      (if (e.u = u.val ∧ e.v = u.val) ∨ (e.v = u.val ∧ e.u = u.val) then e.weight else 0) = 0 := by
    intro e he
    have hne := hdiag e he
    split_ifs with h
    · exfalso
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.trans h2.symm)
      · exact hne (h2.trans h1.symm)
    · rfl
  rw [List.map_congr_left hzero]
  simp

private lemma pairWeight_slotWeights_eq (n : ℕ) (G : Graph) (hG : ValidGraph n G) :
    pairWeight (slotWeights n G) = pairWeights n G := by
  funext u v
  by_cases huv : u = v
  · subst huv
    simp [pairWeight, pairWeights_diag_of n G (fun e he => (hG.2 e he).2.2.1)]
  · simp [pairWeight, huv, slotWeights]

private lemma lapMat_isSymm {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ u v, w u v = w v u) :
    (lapMat w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, lapMat, degMat, adjMat, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply, hw u v]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

private lemma dotProduct_lapMat_mulVec_eq_lapForm {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) (x : Fin n → ℝ) :
    x ⬝ᵥ (lapMat w *ᵥ x) = lapForm w x := by
  have hL : x ⬝ᵥ (lapMat w *ᵥ x) =
      ∑ u : Fin n, ∑ v : Fin n, (w u v * x u ^ 2 - w u v * x u * x v) := by
    simp only [dotProduct, Matrix.mulVec, lapMat, degMat, adjMat, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, wDegree]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdiag : (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) =
        (∑ v : Fin n, w u v) * x u := by
      simp [Finset.sum_ite_eq]
    have hsplit : (∑ v : Fin n, ((if u = v then ∑ z : Fin n, w u z else 0) - w u v) * x v) =
        (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) -
          ∑ v : Fin n, w u v * x v := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hdiag, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
  have hswap : (∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) =
      ∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hw u v]
  have hR : lapForm w x =
      (1 / 2) * ((∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2) -
        2 * (∑ u : Fin n, ∑ v : Fin n, w u v * x u * x v) +
        ∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) := by
    simp only [lapForm]
    congr 1
    have hexp : ∀ u v : Fin n, w u v * (x u - x v) ^ 2 =
        w u v * x u ^ 2 - 2 * (w u v * x u * x v) + w u v * x v ^ 2 := fun u v => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hL, hR, hswap]
  simp only [Finset.sum_sub_distrib]
  ring

noncomputable def weightedEnergy (n : ℕ) (G : Graph) (x : Fin n → ℝ) : ℝ :=
  lapForm (pairWeights n G) x

private theorem spectralApprox_iff_energy {n : ℕ} {ε : ℝ} {G H : Graph}
    (hG : ValidGraph n G) :
    SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
      (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
      weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x := by
  unfold SpectralApprox IsSpectralApprox
  have hs : (lapMat (pairWeights n H)).IsSymm := lapMat_isSymm _ (pairWeights_symm n H)
  simp only [hs, true_and, laplacian, laplacianForm, pairWeight_slotWeights_eq n G hG,
    dotProduct_lapMat_mulVec_eq_lapForm _ (pairWeights_symm n H), weightedEnergy]

private theorem weightedEnergy_perm (n : ℕ) {G H : Graph} (h : G.Perm H) (x : Fin n → ℝ) :
    weightedEnergy n G x = weightedEnergy n H x := by
  have he : pairWeights n G = pairWeights n H := by
    funext u v
    unfold pairWeights
    exact (h.map _).sum_eq
  simp only [weightedEnergy, he]

/-- A packed output can choose any order for the reweighted edges. -/
theorem sparsifierSpec_of_perm {n : ℕ} {ε : ℝ} {G packed ideal : Graph}
    (hG : ValidGraph n G) (hPerm : packed.Perm ideal)
    (hSub : ReweightedSubgraph n G ideal) (hSpec : SpectralApprox n ε G ideal) :
    ReweightedSubgraph n G packed ∧ SpectralApprox n ε G packed ∧ packed.length = ideal.length := by
  refine ⟨⟨(hPerm.map Edge.id).nodup_iff.mpr hSub.1,
    fun e he => hSub.2 e (hPerm.mem_iff.mp he)⟩, ?_, hPerm.length_eq⟩
  apply (spectralApprox_iff_energy hG).mpr
  intro x
  rw [weightedEnergy_perm n hPerm x]
  exact (spectralApprox_iff_energy hG).mp hSpec x

noncomputable def bucketLower (lower ε : ℝ) (i : ℕ) : ℝ :=
  lower * (1 + ε / 2) ^ i

noncomputable def polynomialBucketCount (n r : ℕ) (ε : ℝ) : ℕ :=
  ⌈8 * (r : ℝ) * Real.log (max 2 n : ℕ) / ε⌉₊ + 1

/-- The bucket overhead fits one additional logarithmic factor and one
additional inverse-accuracy factor in the machine's resource bounds. -/
theorem polynomialBucketCount_le_logCapacity {n m r : ℕ} {ε : ℝ}
    (hn : n ≤ m) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (polynomialBucketCount n r ε : ℝ) ≤
      (8 * (r : ℝ) + 2) * logCapacity m * ε⁻¹ := by
  let N : ℝ := (max 2 n : ℕ)
  let M : ℝ := (max 2 m : ℕ)
  have hN : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (le_max_left 2 n)
  have hM : (2 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast (le_max_left 2 m)
  have hNM : N ≤ M := by dsimp [N, M]; exact_mod_cast (max_le_max (le_refl 2) hn)
  have hL : 1 ≤ logCapacity m := by
    change 1 ≤ 1 + Real.log M
    linarith [Real.log_nonneg (show 1 ≤ M by linarith)]
  have hLog : Real.log N ≤ logCapacity m := by
    change Real.log N ≤ 1 + Real.log M
    linarith [Real.log_le_log (show 0 < N by linarith) hNM]
  have hInv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hCeil := Nat.ceil_lt_add_one (show 0 ≤ 8 * (r : ℝ) * Real.log N / ε from
    div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hε.le)
  have hK : (polynomialBucketCount n r ε : ℝ) < 8 * (r : ℝ) * Real.log N / ε + 2 := by
    rw [polynomialBucketCount, Nat.cast_add, Nat.cast_one]
    change (⌈8 * (r : ℝ) * Real.log N / ε⌉₊ : ℝ) + 1 < _
    linarith
  have hScaled : 8 * (r : ℝ) * Real.log N / ε ≤ 8 * (r : ℝ) * logCapacity m * ε⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by positivity))
      (inv_nonneg.mpr hε.le)
  have hExtra : (2 : ℝ) ≤ 2 * logCapacity m * ε⁻¹ := by nlinarith [mul_le_mul hL hInv (by norm_num) (by linarith)]
  linarith [show (8 * (r : ℝ) + 2) * logCapacity m * ε⁻¹ =
    8 * (r : ℝ) * logCapacity m * ε⁻¹ + 2 * logCapacity m * ε⁻¹ by ring]

private theorem bucketLower_strictMono {lower ε : ℝ} (hlo : 0 < lower) (hε : 0 < ε) :
    StrictMono (bucketLower lower ε) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith) hij) hlo

private theorem bucketLower_succ (lower ε : ℝ) (i : ℕ) :
    bucketLower lower ε (i + 1) = (1 + ε / 2) * bucketLower lower ε i := by
  unfold bucketLower
  rw [pow_succ]
  ring

/-- The final threshold lies strictly above the largest admissible weight.
The strict endpoint also handles an exact match with a power of the base. -/
theorem polynomialBucketCount_covers (n r : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ((max 2 n : ℕ) : ℝ) ^ r <
      bucketLower ((((max 2 n : ℕ) : ℝ) ^ r)⁻¹) ε (polynomialBucketCount n r ε) := by
  let N : ℝ := ((max 2 n : ℕ) : ℝ)
  let a : ℝ := 1 + ε / 2
  let K := polynomialBucketCount n r ε
  have hN : 0 < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (le_max_left 2 n))
  have ha : 0 < a := by dsimp [a]; linarith
  have hlog : ε / 4 ≤ Real.log a := by
    have hv : a⁻¹ ≤ 1 - ε / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ ha]
      dsimp [a]
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    exact (show ε / 4 ≤ 1 - a⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos ha)
  have hk : 8 * (r : ℝ) * Real.log N / ε < (K : ℝ) := by
    have hceil := Nat.le_ceil (8 * (r : ℝ) * Real.log N / ε)
    change _ < ((⌈8 * (r : ℝ) * Real.log N / ε⌉₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hmul := (div_lt_iff₀ hε).mp hk
  have hKlog := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg K)
  have hLogs : Real.log (N ^ r * N ^ r) < Real.log (a ^ K) := by
    rw [← pow_add, Real.log_pow, Real.log_pow, Nat.cast_add]
    linarith
  have hpow := (Real.log_lt_log_iff (by positivity : 0 < N ^ r * N ^ r)
    (pow_pos ha K)).mp hLogs
  change N ^ r < (N ^ r)⁻¹ * a ^ K
  rw [inv_mul_eq_div, lt_div_iff₀ (pow_pos hN r)]
  exact hpow

private theorem bucketThreshold_exists {K : ℕ} {lower ε w : ℝ}
    (hw₁ : lower ≤ w)
    (hw₂ : w < bucketLower lower ε K) :
    ∃ i : Fin K, bucketLower lower ε i.val ≤ w ∧
      w < bucketLower lower ε (i.val + 1) := by
  classical
  have hFound : ∃ k, w < bucketLower lower ε k := ⟨K, hw₂⟩
  let k := Nat.find hFound
  have hUpper : w < bucketLower lower ε k := Nat.find_spec hFound
  have hBound : k ≤ K := Nat.find_min' hFound hw₂
  have hPos : 0 < k := by
    by_contra! hz
    have he : k = 0 := Nat.eq_zero_of_le_zero hz
    have : w < lower := by simpa [he, bucketLower] using hUpper
    exact (not_lt_of_ge hw₁) this
  have hs : k - 1 + 1 = k := Nat.sub_add_cancel hPos
  refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hFound (by change k - 1 < k; omega))
  · change w < bucketLower lower ε (k - 1 + 1)
    rwa [hs]

/-- A single unweighted sparsifier on disjoint vertex copies induces a
spectral sparsifier of the rounded input after decoding the edge records. -/
theorem spectralApprox_decode_single_instance {n N : ℕ} {ε : ℝ} {U H : Graph}
    (scale : ℕ → ℝ) (hs : ∀ k, 0 ≤ scale k) (hU : ValidGraph N U)
    (hH : ReweightedSubgraph N U H) (hApprox : SpectralApprox N ε U H)
    (hClass : ∀ e ∈ U, e.u / n = e.v / n)
    (hDecoded : ValidGraph n (U.map (decodeClassEdge n scale))) (hn : 0 < n) :
    SpectralApprox n ε (U.map (decodeClassEdge n scale)) (H.map (decodeClassEdge n scale)) := by
  have hHC (e : Edge) (he : e ∈ H) : e.u / n = e.v / n := by
    obtain ⟨_, _, _, _, f, hf, _, hEnds⟩ := hH.2 e he
    rcases hEnds with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · simpa only [hu,hv] using hClass f hf
    · simpa only [hu,hv] using (hClass f hf).symm
  have hLifted (y : ℕ → ℝ) := (spectralApprox_iff_energy hU).mp hApprox (fun v => y v.val)
  have hEdge (y : ℕ → ℝ) :
      (1-ε)*edgeSum U y ≤ edgeSum H y ∧ edgeSum H y ≤ (1+ε)*edgeSum U y := by
    have hu := graph_form_eq_edgeSum N U y (fun e he =>
      ⟨(hU.2 e he).1,(hU.2 e he).2.1,(hU.2 e he).2.2.1⟩)
    have hh := graph_form_eq_edgeSum N H y (fun e he =>
      ⟨(hH.2 e he).1,(hH.2 e he).2.1,(hH.2 e he).2.2.1⟩)
    simpa only [weightedEnergy,hu,hh] using hLifted y
  apply (spectralApprox_iff_energy hDecoded).mpr
  intro x
  let y : ℕ → ℝ := fun v => x ⟨v % n, Nat.mod_lt v hn⟩
  have hx : (fun v : Fin n => y v.val) = x := by
    funext v
    dsimp [y]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
  have hdH (e : Edge) (he : e ∈ H.map (decodeClassEdge n scale)) :
      e.u < n ∧ e.v < n ∧ e.u ≠ e.v := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    refine ⟨Nat.mod_lt _ hn,Nat.mod_lt _ hn,?_⟩
    intro hmod
    have hm : f.u % n = f.v % n := hmod
    have hc := hHC f hf
    apply (hH.2 f hf).2.2.1
    calc
      f.u = f.u % n + n * (f.u / n) := (Nat.mod_add_div _ _).symm
      _ = f.v % n + n * (f.v / n) := by rw [hm,hc]
      _ = f.v := Nat.mod_add_div _ _
  have hu := graph_form_eq_edgeSum n _ y (fun e he =>
    ⟨(hDecoded.2 e he).1,(hDecoded.2 e he).2.1,(hDecoded.2 e he).2.2.1⟩)
  have hh := graph_form_eq_edgeSum n _ y hdH
  rw [hx] at hu hh
  simpa only [weightedEnergy,hu,hh] using
    decodeClass_approx n scale U H ε hClass hHC hs hEdge y

private theorem roundedEdgeSum_bounds {K : ℕ} (bucket : Edge → Fin K) (scale : ℕ → ℝ)
    (G : Graph) (x : ℕ → ℝ) (ε : ℝ)
    (hBand : ∀ e ∈ G, scale (bucket e).val ≤ e.weight ∧
      e.weight ≤ (1+ε/2) * scale (bucket e).val) :
    let R := G.map (fun e => {e with weight := scale (bucket e).val})
    edgeSum R x ≤ edgeSum G x ∧ edgeSum G x ≤ (1+ε/2) * edgeSum R x := by
  induction G with
  | nil => simp [edgeSum]
  | cons e es ih =>
    have ht := ih (fun f hf => hBand f (List.mem_cons_of_mem _ hf))
    obtain ⟨hl,hu⟩ := hBand e (by simp)
    have hl' := mul_le_mul_of_nonneg_right hl (sq_nonneg (x e.u - x e.v))
    have hu' := mul_le_mul_of_nonneg_right hu (sq_nonneg (x e.u - x e.v))
    simpa only [edgeSum, List.map_cons, List.sum_cons, mul_add, mul_assoc] using
      And.intro (add_le_add hl' ht.1) (add_le_add hu' ht.2)

/-- Static correctness of the single-instance weighted reduction, including
rounding, orientation, support, and the exact number of output records. -/
theorem singleInstance_weighted_sparsifier {n K : ℕ} {ε : ℝ} (bucket : Edge → Fin K)
    (scale : ℕ → ℝ) {G H : Graph} (hn : 0 < n) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hs : ∀ k, 0 < scale k) (hg : ValidGraph n G)
    (hBand : ∀ e ∈ G, scale (bucket e).val ≤ e.weight ∧ e.weight ≤ (1+ε/2)*scale (bucket e).val)
    (hSub : ReweightedSubgraph (n*K) (liftedInput n bucket G) H)
    (hSpec : SpectralApprox (n*K) (ε/2) (liftedInput n bucket G) H) :
    let out := H.map (decodeClassEdge n scale)
    ReweightedSubgraph n G out ∧ SpectralApprox n ε G out ∧ out.length = H.length := by
  let R := G.map fun e => {e with weight := scale (bucket e).val}
  let out := H.map (decodeClassEdge n scale)
  have hR : ValidGraph n R := by
    refine ⟨by simpa [R,List.map_map,Function.comp_def] using hg.1, ?_⟩
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact ⟨(hg.2 f hf).1,(hg.2 f hf).2.1,(hg.2 f hf).2.2.1, hs _⟩
  have hDecode : (liftedInput n bucket G).map (decodeClassEdge n scale) = R :=
    decoded_liftedInput bucket scale hg
  have hApprox : SpectralApprox n (ε/2) R out := by
    rw [← hDecode]
    exact spectralApprox_decode_single_instance scale (fun j => (hs j).le)
      (liftedInput_valid bucket hg) hSub hSpec (liftedInput_class bucket hg) (hDecode.symm ▸ hR) hn
  refine ⟨decoded_output_support bucket scale hg (fun j => (hs j).le) hSub, ?_, List.length_map _⟩
  apply (spectralApprox_iff_energy hg).mpr
  intro x
  let y : ℕ → ℝ := fun i => x ⟨i % n,Nat.mod_lt i hn⟩
  have hx : (fun v : Fin n => y v.val) = x := by
    funext v; dsimp [y]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
  have hForm (A : Graph) (ha : ValidGraph n A) : weightedEnergy n A x = edgeSum A y := by
    have h := graph_form_eq_edgeSum n A y (fun e he => ⟨(ha.2 e he).1,(ha.2 e he).2.1,(ha.2 e he).2.2.1⟩)
    rwa [hx] at h
  have ⟨hrg,hgr⟩ := roundedEdgeSum_bounds bucket scale G y ε hBand
  change edgeSum R y ≤ edgeSum G y at hrg
  change edgeSum G y ≤ _ * edgeSum R y at hgr
  rw [← hForm R hR, ← hForm G hg] at hrg hgr
  obtain ⟨hl,hu⟩ := (spectralApprox_iff_energy hR).mp hApprox x
  have hr : 0 ≤ weightedEnergy n R x := by
    rw [hForm R hR]
    apply List.sum_nonneg
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg (hR.2 e he).2.2.2.le (sq_nonneg _)
  constructor
  · exact (mul_le_mul_of_nonneg_left hgr (by linarith)).trans
      ((show (1-ε)*((1+ε/2)*weightedEnergy n R x) ≤ (1-ε/2)*weightedEnergy n R x by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) hr).trans hl)
  · exact hu.trans ((mul_le_mul_of_nonneg_left hrg (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hr.trans hrg)))

/-- The smallest strict upper threshold is the class count computed by
running the RAM classifier on the largest admissible weight. -/
noncomputable def runtimeClassCount (n r : ℕ) (ε : ℝ) (hε : 0 < ε) (he : ε ≤ 1) : ℕ :=
  Nat.find (show ∃ k, (max 2 n : ℝ)^r < bucketLower (((max 2 n : ℝ)^r)⁻¹) ε k from
    ⟨polynomialBucketCount n r ε, by exact_mod_cast polynomialBucketCount_covers n r hε he⟩)

theorem runtimeClassCount_spec (n r : ℕ) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    let K := runtimeClassCount n r ε hε he
    let U := (max 2 n : ℝ)^r
    0 < K ∧ K ≤ polynomialBucketCount n r ε ∧
      bucketLower U⁻¹ ε (K-1) ≤ U ∧ U < bucketLower U⁻¹ ε K := by
  let U := (max 2 n : ℝ)^r
  have hU : 1 ≤ U := one_le_pow₀ (le_trans (by norm_num) (le_max_left _ _))
  have hc : U < bucketLower U⁻¹ ε (polynomialBucketCount n r ε) := by
    dsimp [U]
    exact_mod_cast polynomialBucketCount_covers n r hε he
  let witness : ∃ k, U < bucketLower U⁻¹ ε k := ⟨_, hc⟩
  let k := Nat.find witness
  have hh : U < bucketLower U⁻¹ ε k := Nat.find_spec witness
  have hk : 0 < k := by
    by_contra! hz
    have hk0 : k = 0 := by omega
    have hh' : U < U⁻¹ := by simpa [hk0, bucketLower] using hh
    exact (not_lt_of_ge (inv_le_one_of_one_le₀ hU |>.trans hU)) hh'
  exact ⟨hk, Nat.find_min' witness hc,
    le_of_not_gt (Nat.find_min witness (show k-1 < k by omega)), hh⟩

noncomputable def runtimeBucket {K : ℕ} (lower ε : ℝ) (hK : 0 < K) (e : Edge) : Fin K := by
  classical
  exact if h : ∃ i : Fin K, bucketLower lower ε i.val ≤ e.weight ∧
      e.weight < bucketLower lower ε (i.val+1) then h.choose else ⟨0,hK⟩

theorem runtimeBucket_band {K : ℕ} {lower ε : ℝ} (hK : 0 < K) (e : Edge)
    (hlo : lower ≤ e.weight) (hhi : e.weight < bucketLower lower ε K) :
    let k := (runtimeBucket lower ε hK e).val
    bucketLower lower ε k ≤ e.weight ∧ e.weight < bucketLower lower ε (k+1) := by
  classical
  have h := bucketThreshold_exists hlo hhi
  simpa only [runtimeBucket, dif_pos h] using h.choose_spec

theorem runtimeBucket_unique {K : ℕ} {lower ε : ℝ} (hK : 0 < K) (e : Edge)
    (hl : 0 < lower) (hε : 0 < ε) (i : Fin K)
    (hlo : bucketLower lower ε i.val ≤ e.weight)
    (hhi : e.weight < bucketLower lower ε (i.val+1)) :
    runtimeBucket lower ε hK e = i := by
  have hm := bucketLower_strictMono hl hε
  have hstart : lower ≤ bucketLower lower ε i.val := by
    simpa [bucketLower] using hm.monotone (Nat.zero_le i.val)
  have hfinal := hm.monotone (Nat.succ_le_of_lt i.isLt)
  have hb := runtimeBucket_band hK e (hstart.trans hlo) (hhi.trans_le hfinal)
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge (hm.monotone (Nat.succ_le_of_lt h))) (hlo.trans_lt hb.2)
  · exact (not_lt_of_ge (hm.monotone (Nat.succ_le_of_lt h))) (hb.1.trans_lt hhi)

/-- Specialization to the class count the initializer can actually compute. -/
theorem runtime_weighted_sparsifier (n r : ℕ) {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (he : ε ≤ 1) (G H : Graph) (hg : ValidGraph n G)
    (hrange : ∀ e ∈ G, ((max 2 n : ℝ)^r)⁻¹ ≤ e.weight ∧ e.weight ≤ (max 2 n : ℝ)^r) :
    let K := runtimeClassCount n r ε hε he
    let lower := ((max 2 n : ℝ)^r)⁻¹
    let bucket := runtimeBucket lower ε (runtimeClassCount_spec n r hε he).1
    ReweightedSubgraph (n*K) (liftedInput n bucket G) H →
    SpectralApprox (n*K) (ε/2) (liftedInput n bucket G) H →
    let out := H.map (decodeClassEdge n (bucketLower lower ε))
    ReweightedSubgraph n G out ∧ SpectralApprox n ε G out ∧ out.length = H.length := by
  dsimp only
  intro hsub hspec
  apply singleInstance_weighted_sparsifier _ _ hn hε he _ hg _ hsub hspec
  · intro k
    dsimp [bucketLower]
    positivity
  · intro e hmem
    have h := runtimeClassCount_spec n r hε he
    obtain ⟨hlo, hup⟩ := hrange e hmem
    obtain ⟨h1, h2⟩ := runtimeBucket_band h.1 e hlo (hup.trans_lt h.2.2.2)
    exact ⟨h1, (bucketLower_succ _ _ _ ▸ h2).le⟩

theorem exact_weighted_sparsifier {n : ℕ} {ε : ℝ} {G out : Graph} (hε : 0 ≤ ε)
    (hg : ValidGraph n G) (hp : out.Perm G) :
    ReweightedSubgraph n G out ∧ SpectralApprox n ε G out ∧ out.length = G.length := by
  apply sparsifierSpec_of_perm hg hp
  · refine ⟨hg.1, ?_⟩
    intro e hmem
    obtain ⟨hu,hv,hne,hw⟩ := hg.2 e hmem
    exact ⟨hu,hv,hne,hw.le,e,hmem,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · apply (spectralApprox_iff_energy hg).mpr
    intro x
    let y : ℕ → ℝ := fun i => if h : i < n then x ⟨i,h⟩ else 0
    have hx : (fun v : Fin n => y v.val) = x := by funext v; simp [y, v.isLt]
    have form := graph_form_eq_edgeSum n G y (fun e he =>
      ⟨(hg.2 e he).1,(hg.2 e he).2.1,(hg.2 e he).2.2.1⟩)
    rw [hx] at form
    have hn : 0 ≤ weightedEnergy n G x := by
      rw [weightedEnergy, form]
      apply List.sum_nonneg
      intro a ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg (hg.2 e he).2.2.2.le (sq_nonneg _)
    constructor <;> nlinarith [mul_nonneg hε hn]

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-decode-ram.lean -/
section
set_option autoImplicit false
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.Reduction

/-- Input registers contain the target row, the child edge's identity and
lifted endpoints, and the vertex-table base. Real register zero holds the
child weight. Each vertex-table position holds both a projected vertex
in natural memory and a bucket scale in real memory. -/
def translateRowCode : List ArithmeticInstruction :=
  [.natConst 5 1, .natAdd 6 0 0, .natAdd 6 6 0, .natAdd 6 6 5,
   .natAdd 7 6 5, .natAdd 8 7 5, .natAdd 9 4 2, .natAdd 10 4 3,
   .natLoad 11 9, .natLoad 12 10, .realLoad 1 9, .realMul 2 1 0,
   .natStore 6 1, .natStore 7 11, .natStore 8 12, .realStore 0 2]

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-blocks.lean -/
section
set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Move an instruction block by adding the base address to its branch
targets. The natural and real register addresses are unchanged. -/
def relocateBranch (base : ℕ) : ArithmeticInstruction → ArithmeticInstruction
  | .natBranch x y a b => .natBranch x y (base + a) (base + b)
  | .realBranch x y a b => .realBranch x y (base + a) (base + b)
  | .jump t => .jump (base + t)
  | instruction => instruction

private def shiftPC (base : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := base + s.pc}

theorem relocateBranch_step (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc < block.length) :
    arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hGet : (leading ++ block.map (relocateBranch leading.length) ++ trailing)[leading.length + s.pc]? =
      some (relocateBranch leading.length block[s.pc]) := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  simp only [List.append_assoc] at hGet
  by_cases h : s.halted = true
  · simp [arithmeticStep, shiftPC, h]
  · have hh : s.halted = false := Bool.eq_false_iff.mpr h
    have hCore := List.getElem?_eq_getElem hpc
    generalize hOp : block[s.pc] = op at hGet hCore
    cases op <;> simp [arithmeticStep, shiftPC, hh, hGet, hCore, relocateBranch, Nat.add_assoc] <;>
      split <;> simp_all

/-- Relocation preserves the exact number of arithmetic steps up to the
first exit from the block. The exit program counter is relocated too. -/
theorem relocateBranch_run (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self i)))]
    exact relocateBranch_step leading block trailing _ (hpc i (Nat.lt_succ_self i))

/-- Convert a core block into the middle of an online program. -/
def embedCoreBlock (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) : OnlineProgram :=
  leading ++ block.map (fun ins => .core (relocateBranch leading.length ins)) ++ trailing

private theorem embeddedCore_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (decode : OnlineInstruction → ArithmeticInstruction)
    (hDecode : ∀ op, decode (.core op) = op) (s : ArithmeticState) (hpc : s.pc < block.length) :
    arithmeticStep ((embedCoreBlock leading block trailing).map decode)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hMap : (embedCoreBlock leading block trailing).map decode =
      leading.map decode ++ block.map (relocateBranch leading.length) ++ trailing.map decode := by
    simp [embedCoreBlock, List.map_map, Function.comp_def, hDecode]
  rw [hMap]
  simpa only [List.length_map] using
    relocateBranch_step (leading.map decode) block (trailing.map decode) s hpc

theorem embedCoreBlock_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hdone : s.done = false) (hhalt : s.machine.halted = false)
    (hpc : s.machine.pc < block.length) :
    onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length (arithmeticStep block s.machine)
          work := s.work + 1} := by
  have hGet : (embedCoreBlock leading block trailing)[leading.length + s.machine.pc]? =
      some (.core (relocateBranch leading.length block[s.machine.pc])) := by
    rw [embedCoreBlock, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa), List.getElem?_map,
      List.getElem?_eq_getElem hpc]
    rfl
  unfold onlineStep
  simp only [shiftPC, hdone, hhalt, Bool.false_eq_true, or_self, if_false, hGet]
  congr 1
  have hState : ({
      pc := leading.length + s.machine.pc
      nr := s.machine.nr
      rr := s.machine.rr
      nm := s.machine.nm
      rm := s.machine.rm} : ArithmeticState) = shiftPC leading.length s.machine := by
    simp [shiftPC, hhalt]
  rw [hState]
  exact embeddedCore_step leading block trailing _ (fun _ => rfl) s.machine hpc

/-- The mission counts one unit of work per relocated core instruction.
The input graph, transcript, and output history are preserved by the block. -/
theorem embedCoreBlock_run (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).pc < block.length)
    (hhalt : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω)^[steps]
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
          work := s.work + steps} := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self steps)))
      (fun j hj => hhalt j (hj.trans (Nat.lt_succ_self steps)))]
    exact embedCoreBlock_step leading block trailing n m b T ε G decremental S ω
      {s with machine := (arithmeticStep block)^[steps] s.machine, work := s.work + steps}
      hdone (hhalt steps (Nat.lt_succ_self steps)) (hpc steps (Nat.lt_succ_self steps))

private theorem arithmeticRun_halted (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ) : (arithmeticStep block)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, arithmeticStep, hh]

theorem arithmeticRun_live_prefix (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false := by
  intro i hi
  cases hflag : ((arithmeticStep block)^[i] s).halted with
  | false => rfl
  | true =>
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply,
      arithmeticRun_halted _ _ hflag] at h
    simp [hflag] at h

theorem arithmeticRun_live_addresses (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length := by
  have hprefix := arithmeticRun_live_prefix block s steps h
  intro i hi
  by_contra! hout
  have hnext := hprefix (i+1) hi
  rw [Function.iterate_succ_apply'] at hnext
  simp [arithmeticStep, hprefix i hi.le, List.getElem?_eq_none hout] at hnext

theorem relocateBranch_liveRun (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) :=
  relocateBranch_run leading block trailing s steps (arithmeticRun_live_addresses block s steps h)

/-- A certified live final state suffices to embed the whole block.
Leaving the local instruction list earlier would have halted the machine. -/
theorem embedCoreBlock_liveRun (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps} := by
  have hprefix := arithmeticRun_live_prefix block s.machine steps hlive
  apply embedCoreBlock_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdone
  · exact arithmeticRun_live_addresses block s.machine steps hlive
  · exact fun i hi => hprefix i hi.le

/-- Move an online block without changing the input, update, or random registers. -/
def relocateOnline (base : ℕ) : OnlineInstruction → OnlineInstruction
  | .core op => .core (relocateBranch base op)
  | op => op

theorem relocateOnline_add (x y : ℕ) (op : OnlineInstruction) :
    relocateOnline x (relocateOnline y op) = relocateOnline (x+y) op := by
  cases op with
  | core ins => cases ins <;> simp [relocateOnline,relocateBranch,Nat.add_assoc]
  | _ => rfl

def relocateInteraction (base : ℕ) (s : InteractionState) : InteractionState :=
  {s with machine := shiftPC base s.machine}

private def eraseOnline : OnlineInstruction → ArithmeticInstruction
  | .core op => op
  | _ => .halt

private theorem erase_relocate (op : OnlineInstruction) (base : ℕ) :
    eraseOnline (relocateOnline base op) = relocateBranch base (eraseOnline op) := by
  cases op <;> rfl

/-- Moving a block changes only its program counter and branch targets,
including when an instruction reads from the environment or emits a snapshot. -/
theorem relocateOnline_step (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc < block.length) :
    onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
        n m b T ε G dec S ω (relocateInteraction leading.length s) =
      relocateInteraction leading.length (onlineStep block n m b T ε G dec S ω s) := by
  let P := leading ++ block.map (relocateOnline leading.length) ++ trailing
  have hGet : P[leading.length+s.machine.pc]? =
      some (relocateOnline leading.length block[s.machine.pc]) := by
    rw [show P = leading ++ (block.map (relocateOnline leading.length) ++ trailing) by
      simp [P,List.append_assoc]]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  have hcoreMap : P.map eraseOnline = leading.map eraseOnline ++
      (block.map eraseOnline).map (relocateBranch leading.length) ++ trailing.map eraseOnline := by
    simp [P,List.map_map,Function.comp_def,erase_relocate]
  have hcore : arithmeticStep (P.map eraseOnline) (shiftPC leading.length s.machine) =
      shiftPC leading.length (arithmeticStep (block.map eraseOnline) s.machine) := by
    rw [hcoreMap]
    simpa only [List.length_map] using relocateBranch_step (leading.map eraseOnline)
      (block.map eraseOnline) (trailing.map eraseOnline) s.machine (by simpa)
  change onlineStep P n m b T ε G dec S ω (relocateInteraction leading.length s) = _
  have hLocal := List.getElem?_eq_getElem hpc
  generalize hOp : block[s.machine.pc] = op at hGet hLocal
  cases op <;>
    simp only [onlineStep, relocateInteraction, shiftPC, hGet, hLocal, relocateOnline,
      Nat.add_assoc] <;>
    split <;> simp_all [relocateInteraction, shiftPC, readOutput, eraseOnline]
  all_goals
    first
    | split <;> simp_all [relocateInteraction, shiftPC, readOutput] <;>
        split <;> simp_all [relocateInteraction, shiftPC, readOutput]
    | congr 1
      rw [← hcoreMap] at hcore
      exact hcore

theorem relocateOnline_run (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hpc : ∀ i < steps, ((onlineStep block n m b T ε G dec S ω)^[i] s).machine.pc < block.length) :
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s) := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self i)))]
    exact relocateOnline_step leading block trailing n m b T ε G dec S ω _ (hpc i (Nat.lt_succ_self i))

private theorem onlineRun_inactive (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : s.done = true ∨ s.machine.halted = true) (k : ℕ) :
    (onlineStep P n m b T ε G dec S ω)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply',ih,onlineStep,h]

/-- An execution that is still active at its endpoint has fetched all its
preceding instructions from within the block. -/
theorem onlineRun_active_addresses (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hd : ((onlineStep P n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep P n m b T ε G dec S ω)^[steps] s).machine.halted = false) :
    ∀ i < steps, ((onlineStep P n m b T ε G dec S ω)^[i] s).machine.pc < P.length := by
  let f := onlineStep P n m b T ε G dec S ω
  change (f^[steps] s).done = false at hd
  change (f^[steps] s).machine.halted = false at hh
  have hactive (i : ℕ) (hi : i ≤ steps) : (f^[i] s).done = false ∧ (f^[i] s).machine.halted = false := by
    by_cases h : (f^[i] s).done = true ∨ (f^[i] s).machine.halted = true
    · have hs : f^[steps] s = f^[i] s := by
        rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply]
        exact onlineRun_inactive P n m b T ε G dec S ω _ h (steps-i)
      rw [hs] at hd hh
      simp [hd,hh] at h
    · exact ⟨Bool.eq_false_iff.mpr (fun q => h (Or.inl q)),
        Bool.eq_false_iff.mpr (fun q => h (Or.inr q))⟩
  intro i hi
  obtain ⟨hdi,hhi⟩ := hactive i hi.le
  have hn := (hactive (i+1) hi).2
  by_contra! hpc
  have hf : P[(f^[i] s).machine.pc]? = none := List.getElem?_eq_none hpc
  rw [Function.iterate_succ_apply'] at hn
  have hfhalt : (f (f^[i] s)).machine.halted = true := by
    let t := f^[i] s
    change t.done = false at hdi
    change t.machine.halted = false at hhi
    change P[t.machine.pc]? = none at hf
    change (onlineStep P n m b T ε G dec S ω t).machine.halted = true
    simp only [onlineStep, hdi,hhi,Bool.false_eq_true,or_self,if_false,hf]
  rw [hfhalt] at hn
  contradiction

theorem relocateOnline_activeRun (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hd : ((onlineStep block n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep block n m b T ε G dec S ω)^[steps] s).machine.halted = false) :
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s) :=
  relocateOnline_run leading block trailing n m b T ε G dec S ω s steps
    (onlineRun_active_addresses block n m b T ε G dec S ω s steps hd hh)

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-compiler.lean -/
section
set_option autoImplicit false
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.Reduction

/-- Registers below 64 are reserved for the wrapper. Register 16 contains
the base of the child memory, which occupies the unbounded upper region. -/
def childReg (r : ℕ) := 64 + r

def virtualState (s : ArithmeticState) (pc : ℕ) : ArithmeticState :=
  {pc := pc
   nr := fun i => s.nr (childReg i)
   rr := fun i => s.rr (childReg i)
   nm := fun i => s.nm (s.nr 16 + i)
   rm := fun i => s.rm (s.nr 16 + i)
   halted := s.halted}

/-- Wrapper-local work preserves the entire child state when its writes
stay below the child register and memory banks. -/
theorem virtualState_frame {s t : ArithmeticState} (pc : ℕ)
    (hbase : t.nr 16 = s.nr 16) (hh : t.halted = s.halted)
    (hnr : ∀ i, 64 ≤ i → t.nr i = s.nr i)
    (hrr : ∀ i, 64 ≤ i → t.rr i = s.rr i)
    (hnm : ∀ i, s.nr 16 ≤ i → t.nm i = s.nm i)
    (hrm : ∀ i, s.nr 16 ≤ i → t.rm i = s.rm i) :
    virtualState t pc = virtualState s pc := by
  have nregs : (fun i => t.nr (childReg i)) = (fun i => s.nr (childReg i)) := by
    funext i
    exact hnr _ (by unfold childReg; omega)
  have rregs : (fun i => t.rr (childReg i)) = (fun i => s.rr (childReg i)) := by
    funext i
    exact hrr _ (by unfold childReg; omega)
  have nmem : (fun i => t.nm (t.nr 16+i)) = (fun i => s.nm (s.nr 16+i)) := by
    funext i
    rw [hbase]
    exact hnm _ (by omega)
  have rmem : (fun i => t.rm (t.nr 16+i)) = (fun i => s.rm (s.nr 16+i)) := by
    funext i
    rw [hbase]
    exact hrm _ (by omega)
  unfold virtualState
  rw [nregs,rregs,nmem,rmem,hh]

/-- The update adapter uses only its four natural payload cells and one
real payload cell in the wrapper region. -/
theorem virtualState_insertBuffer_frame {s t : ArithmeticState} (pc id u v : ℕ)
    (hbase : t.nr 16 = s.nr 16) (hh : t.halted = s.halted)
    (hnr : ∀ i, 64 ≤ i → t.nr i = s.nr i)
    (hrr : ∀ i, 64 ≤ i → t.rr i = s.rr i)
    (hN : s.nr 19+3 < s.nr 16) (hR : s.nr 20 < s.nr 16)
    (hnm : t.nm = Function.update (Function.update (Function.update (Function.update s.nm
      (s.nr 19) 0) (s.nr 19+1) id) (s.nr 19+2) u) (s.nr 19+3) v)
    (hrm : t.rm = Function.update s.rm (s.nr 20) 1) :
    virtualState t pc = virtualState s pc := by
  apply virtualState_frame pc hbase hh hnr hrr
  · intro i hi
    rw [hnm]
    repeat rw [Function.update_of_ne (by omega)]
  · intro i hi
    rw [hrm, Function.update_of_ne (by omega)]

theorem virtualState_deleteBuffer_frame {s t : ArithmeticState} (pc id : ℕ)
    (hbase : t.nr 16 = s.nr 16) (hh : t.halted = s.halted)
    (hnr : ∀ i, 64 ≤ i → t.nr i = s.nr i) (hrr : t.rr = s.rr)
    (hN : s.nr 19+1 < s.nr 16)
    (hnm : t.nm = Function.update (Function.update s.nm (s.nr 19) 1) (s.nr 19+1) id)
    (hrm : t.rm = s.rm) :
    virtualState t pc = virtualState s pc := by
  apply virtualState_frame pc hbase hh hnr (fun i _ => congrFun hrr i)
  · intro i hi
    rw [hnm]
    repeat rw [Function.update_of_ne (by omega)]
  · intro i _
    exact congrFun hrm i

/-- The address is computed before the access, including when the source
address and destination refer to the same child register. -/
def childMemoryCode (realField store : Bool) (address value : ℕ) : List ArithmeticInstruction :=
  [.natAdd 31 16 (childReg address),
   match realField, store with
   | false, false => .natLoad (childReg value) 31
   | false, true => .natStore 31 (childReg value)
   | true, false => .realLoad (childReg value) 31
   | true, true => .realStore 31 (childReg value)]

def childMemoryOp (realField store : Bool) (address value : ℕ) : ArithmeticInstruction :=
  match realField, store with
  | false, false => .natLoad value address
  | false, true => .natStore address value
  | true, false => .realLoad value address
  | true, true => .realStore address value

theorem childMemoryCode_simulates (realField store : Bool) (address value : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let final := (arithmeticStep (childMemoryCode realField store address value))^[2] s
    final.pc = 2 ∧ virtualState final 1 =
      arithmeticStep [childMemoryOp realField store address value] (virtualState s 0) := by
  cases realField <;> cases store <;>
    simp [childMemoryCode, childMemoryOp, virtualState, Function.iterate_succ_apply',
      arithmeticStep, hpc, hh, Function.update_apply, childReg] <;>
    (repeat' apply And.intro) <;> (try funext j) <;>
    split_ifs <;> (try simp_all) <;> omega

theorem childStore_memory (field : Bool) (address value : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false) :
    let target := s.nr 16+s.nr (childReg address)
    let u := (arithmeticStep (childMemoryCode field true address value))^[2] s
    u.pc = 2 ∧ u.halted = false ∧ u.nr = Function.update s.nr 31 target ∧ u.rr = s.rr ∧
    u.nm = (if field then s.nm else Function.update s.nm target (s.nr (childReg value))) ∧
    u.rm = (if field then Function.update s.rm target (s.rr (childReg value)) else s.rm) := by
  have hv : childReg value ≠ 31 := by unfold childReg; omega
  cases field <;> simp [childMemoryCode,Function.iterate_succ_apply',arithmeticStep,hp,hh,
    Function.update_of_ne hv]

/-- A bounded input read returns zero outside the virtual array as required
by the online machine. The two paths join at instruction address start+5. -/
def virtualReadCode (realField : Bool) (start base len dst address : ℕ) : List ArithmeticInstruction :=
  [.natBranch len (childReg address) (start+4) (start+1),
   .natAdd 31 base (childReg address),
   if realField then .realLoad (childReg dst) 31 else .natLoad (childReg dst) 31,
   .jump (start+5),
   if realField then .realConst (childReg dst) 0 else .natConst (childReg dst) 0]

/-- Hooks use local branch offsets. The store hook receives the original
child address in its child register. The yield hook runs after delivery. -/
structure WrapperHooks where
  afterStore : Bool → ℕ → OnlineProgram
  afterYield : OnlineProgram

theorem virtualReadCode_correct (realField : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let i := s.nr (childReg address)
    let inside := i < s.nr len
    let f := (arithmeticStep (virtualReadCode realField 0 base len dst address))^[if inside then 4 else 2] s
    f.pc = 5 ∧ f.halted = false ∧ f.nm = s.nm ∧ f.rm = s.rm ∧
      (if realField then f.rr (childReg dst) = (if inside then s.rm (s.nr base + i) else 0)
       else f.nr (childReg dst) = (if inside then s.nm (s.nr base + i) else 0)) := by
  dsimp only
  by_cases h : s.nr (childReg address) < s.nr len
  · have h' := not_le.mpr h
    cases realField <;> simp [h,h',virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh]
  · have h' := le_of_not_gt h
    cases realField <;> simp [h,h',virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh]

private theorem virtualReadCode_registers (field : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let cost := if s.nr (childReg address) < s.nr len then 4 else 2
    let u := (arithmeticStep (virtualReadCode field 0 base len dst address))^[cost] s
    (∀ j < 64, j ≠ 31 → u.nr j = s.nr j) ∧ (∀ j < 64, u.rr j = s.rr j) := by
  have hbranch : s.nr len ≤ s.nr (childReg address) ↔ ¬s.nr (childReg address) < s.nr len := by omega
  constructor
  · intro j hj h31
    have hj' : j ≠ childReg dst := by unfold childReg; omega
    by_cases hi : s.nr (childReg address) < s.nr len <;> cases field <;>
      simp [hi,hbranch,virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh,
        Function.update_of_ne h31,Function.update_of_ne hj']
  · intro j hj
    have hj' : j ≠ childReg dst := by unfold childReg; omega
    by_cases hi : s.nr (childReg address) < s.nr len <;> cases field <;>
      simp [hi,hbranch,virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh,
        Function.update_of_ne hj']

private def rebase (base : ℕ) : OnlineInstruction → OnlineInstruction
  | .core (.natBranch x y a b) => .core (.natBranch x y (base+a) (base+b))
  | .core (.realBranch x y a b) => .core (.realBranch x y (base+a) (base+b))
  | .core (.jump t) => .core (.jump (base+t))
  | op => op

private theorem rebase_eq_relocate (base : ℕ) : rebase base = relocateOnline base := by
  funext op
  cases op with
  | core ins => cases ins <;> rfl
  | _ => rfl

/-- A virtual input read modifies only the selected child register in the
projected state. This includes reads at and beyond the payload length. -/
theorem virtualReadCode_simulates (field : Bool) (base len dst address pc : ℕ)
    (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false) :
    let i := s.nr (childReg address)
    let valid := i < s.nr len
    let u := (arithmeticStep (virtualReadCode field 0 base len dst address))^[if valid then 4 else 2] s
    let q := virtualState s (pc+1)
    virtualState u (pc+1) =
      if field then {q with rr := Function.update q.rr dst (if valid then s.rm (s.nr base+i) else 0)}
      else {q with nr := Function.update q.nr dst (if valid then s.nm (s.nr base+i) else 0)} := by
  have h16 (r : ℕ) : (16 : ℕ) ≠ 64+r := by omega
  have h31 (r : ℕ) : 64+r ≠ 31 := by omega
  dsimp only
  by_cases hin : s.nr (childReg address) < s.nr len <;>
    have hbranch : (s.nr len ≤ s.nr (childReg address)) ↔ ¬s.nr (childReg address) < s.nr len := by omega
  all_goals
    unfold childReg at hin hbranch
    cases field <;>
      simp [virtualReadCode, virtualState, hin, hbranch, Function.iterate_succ_apply',
        arithmeticStep, hp, hh, Function.update_apply, childReg, h16, h31] <;>
      funext i <;> simp [Function.update_apply]

theorem virtualReadCode_relocate (field : Bool) (start base len dst address : ℕ) :
    (virtualReadCode field 0 base len dst address).map (relocateBranch start) =
      virtualReadCode field start base len dst address := by
  cases field <;> rfl

/-- A read from any of the four virtual arrays has the advertised cost
and changes only the selected child register. -/
theorem embeddedVirtualRead_simulates (leading trailing : OnlineProgram) (field : Bool)
    (base len dst address pc : ℕ) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = leading.length) (hh : s.machine.halted = false) (hd : s.done = false) :
    let i := s.machine.nr (childReg address)
    let inside := i < s.machine.nr len
    let cost := if inside then 4 else 2
    let u := (onlineStep (leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing)
      n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = leading.length+5 ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then
        {q with
          rr := Function.update q.rr dst (if inside then s.machine.rm (s.machine.nr base+i) else 0)}
      else
        {q with
          nr := Function.update q.nr dst (if inside then s.machine.nm (s.machine.nr base+i) else 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j) := by
  let ops := virtualReadCode field 0 base len dst address
  let cost := if s.machine.nr (childReg address) < s.machine.nr len then 4 else 2
  let localState := {s with machine := {s.machine with pc := 0}}
  let localResult := (arithmeticStep ops)^[cost] localState.machine
  obtain ⟨hpc,hl,hn,hr,_⟩ := virtualReadCode_correct field base len dst address localState.machine rfl hh
  obtain ⟨hnr,hrr⟩ := virtualReadCode_registers field base len dst address localState.machine rfl hh
  have hsim := virtualReadCode_simulates field base len dst address pc localState.machine rfl hh
  have run := embedCoreBlock_liveRun leading ops trailing n m b T ε G dec S ω localState cost hd hl
  have hembed : embedCoreBlock leading ops trailing =
      leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing := by
    unfold embedCoreBlock
    change leading ++ ops.map (fun op => .core (relocateBranch leading.length op)) ++ trailing = _
    rw [← virtualReadCode_relocate, List.map_map]
    all_goals rfl
  rw [hembed] at run
  change _^[cost] {s with machine := {s.machine with pc := leading.length+0}} =
    {s with
      machine := {localResult with pc := leading.length+localResult.pc}
      work := s.work+cost} at run
  have hstart : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    rw [Nat.add_zero, ← hp]
  rw [hstart] at run
  dsimp only
  rw [run]
  refine ⟨?_,rfl,hn,hr,rfl,rfl,rfl,rfl,hd,hsim,hnr,hrr⟩
  change leading.length+localResult.pc = leading.length+5
  rw [hpc]

def compileChildOp (hooks : WrapperHooks) (entry : ℕ → ℕ) (start : ℕ) :
    OnlineInstruction → OnlineProgram
  | .core (.natConst d v) => [.core (.natConst (childReg d) v)]
  | .core (.natAdd d x y) => [.core (.natAdd (childReg d) (childReg x) (childReg y))]
  | .core (.natSub d x y) => [.core (.natSub (childReg d) (childReg x) (childReg y))]
  | .core (.realConst d v) => [.core (.realConst (childReg d) v)]
  | .core (.realAdd d x y) => [.core (.realAdd (childReg d) (childReg x) (childReg y))]
  | .core (.realSub d x y) => [.core (.realSub (childReg d) (childReg x) (childReg y))]
  | .core (.realMul d x y) => [.core (.realMul (childReg d) (childReg x) (childReg y))]
  | .core (.realDiv d x y) => [.core (.realDiv (childReg d) (childReg x) (childReg y))]
  | .core (.natBranch x y a b) => [.core (.natBranch (childReg x) (childReg y) (entry a) (entry b))]
  | .core (.realBranch x y a b) => [.core (.realBranch (childReg x) (childReg y) (entry a) (entry b))]
  | .core (.jump t) => [.core (.jump (entry t))]
  | .core .halt => [.core .halt]
  | .core (.natLoad d a) => (childMemoryCode false false a d).map .core
  | .core (.realLoad d a) => (childMemoryCode true false a d).map .core
  | .core (.natStore a v) => (childMemoryCode false true a v).map .core ++
      (hooks.afterStore false a).map (rebase (start+2))
  | .core (.realStore a v) => (childMemoryCode true true a v).map .core ++
      (hooks.afterStore true a).map (rebase (start+2))
  | .inputNat d a => (virtualReadCode false start 17 21 d a).map .core
  | .inputReal d a => (virtualReadCode true start 18 22 d a).map .core
  | .updateNat d a => (virtualReadCode false start 19 23 d a).map .core
  | .updateReal d a => (virtualReadCode true start 20 24 d a).map .core
  | .uniform d => [.uniform (childReg d)]
  | .yield => .yield :: hooks.afterYield.map (rebase (start+1))

def childBlockWidth (hooks : WrapperHooks) (op : OnlineInstruction) : ℕ :=
  (compileChildOp hooks (fun _ => 0) 0 op).length

/-- Every core instruction the compiler emits as a single instruction
preserves the virtual machine and takes the correct translated branch. -/
theorem compiled_single_core (hooks : WrapperHooks) (entry : ℕ → ℕ)
    (src dst : List ArithmeticInstruction) (op physicalOp : ArithmeticInstruction)
    (s : ArithmeticState) (pc : ℕ) (hpc : s.pc = entry pc) (hh : s.halted = false)
    (hchild : src[pc]? = some op) (hparent : dst[s.pc]? = some physicalOp)
    (hcompile : compileChildOp hooks entry s.pc (.core op) = [.core physicalOp])
    (hnext : entry (pc+1) = s.pc+1) :
    let child := arithmeticStep src (virtualState s pc)
    let parent := arithmeticStep dst s
    parent.pc = entry child.pc ∧ virtualState parent child.pc = child := by
  cases op <;>
    simp [compileChildOp, childMemoryCode] at hcompile <;> subst physicalOp <;>
    simp [arithmeticStep, virtualState, hh, hchild, hparent, hnext, childReg,
      Function.update_apply, ← hpc] <;>
    (try funext i) <;> split_ifs <;> simp_all <;>
    first | omega | (funext i; simp [Function.update_apply])

theorem compileChildOp_length (hooks : WrapperHooks) (entry : ℕ → ℕ) (start : ℕ) (op : OnlineInstruction) :
    (compileChildOp hooks entry start op).length = childBlockWidth hooks op := by
  cases op with
  | core op => cases op <;> simp [childBlockWidth,compileChildOp,childMemoryCode]
  | _ => simp [childBlockWidth,compileChildOp,virtualReadCode]

def childEntry (start : ℕ) (hooks : WrapperHooks) (child : OnlineProgram) (pc : ℕ) : ℕ :=
  start + ((child.take pc).map (childBlockWidth hooks)).sum

def emitChildBlocks (hooks : WrapperHooks) (entry : ℕ → ℕ) : ℕ → OnlineProgram → OnlineProgram
  | _, [] => []
  | pc, op :: rest => compileChildOp hooks entry (entry pc) op ++ emitChildBlocks hooks entry (pc+1) rest

def compileChildProgram (init : OnlineProgram) (hooks : WrapperHooks) (child : OnlineProgram) : OnlineProgram :=
  init ++ emitChildBlocks hooks (childEntry init.length hooks child) 0 child

theorem emitChildBlocks_length (hooks : WrapperHooks) (entry : ℕ → ℕ) (pc : ℕ) (ops : OnlineProgram) :
    (emitChildBlocks hooks entry pc ops).length = (ops.map (childBlockWidth hooks)).sum := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op rest ih => simp [emitChildBlocks,compileChildOp_length,ih]

theorem emitChildBlocks_append (hooks : WrapperHooks) (entry : ℕ → ℕ) (pc : ℕ) (xs ys : OnlineProgram) :
    emitChildBlocks hooks entry pc (xs ++ ys) =
      emitChildBlocks hooks entry pc xs ++ emitChildBlocks hooks entry (pc+xs.length) ys := by
  induction xs generalizing pc with
  | nil => simp [emitChildBlocks]
  | cons op rest ih =>
    simp only [List.cons_append,emitChildBlocks,ih,List.length_cons,List.append_assoc]
    rw [show pc+1+rest.length = pc+(rest.length+1) by omega]

theorem compileChildProgram_block (init : OnlineProgram) (hooks : WrapperHooks)
    (before after : OnlineProgram) (op : OnlineInstruction) :
    let prog := before ++ op :: after
    let entry := childEntry init.length hooks prog
    ∃ leading trailing : OnlineProgram, leading.length = entry before.length ∧
      compileChildProgram init hooks prog =
        leading ++ compileChildOp hooks entry (entry before.length) op ++ trailing := by
  dsimp only
  let entry := childEntry init.length hooks (before ++ op :: after)
  refine ⟨init ++ emitChildBlocks hooks entry 0 before,
    emitChildBlocks hooks entry (before.length+1) after, ?_, ?_⟩
  · simp [childEntry,emitChildBlocks_length]
  · simp [compileChildProgram,emitChildBlocks_append,emitChildBlocks,entry,List.append_assoc]

theorem childEntry_succ (start : ℕ) (hooks : WrapperHooks) (child : OnlineProgram)
    {pc : ℕ} {op : OnlineInstruction} (h : child[pc]? = some op) :
    childEntry start hooks child (pc+1) =
      childEntry start hooks child pc + childBlockWidth hooks op := by
  have hi : pc < child.length := by
    by_contra! he
    rw [List.getElem?_eq_none he] at h
    contradiction
  have hOp := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)
  simp [childEntry, List.take_succ_eq_append_getElem hi, hOp, Nat.add_assoc]

theorem compileChildProgram_fetch (init : OnlineProgram) (hooks : WrapperHooks)
    (child : OnlineProgram) {pc j : ℕ} {op : OnlineInstruction}
    (h : child[pc]? = some op) (hj : j < childBlockWidth hooks op) :
    let entry := childEntry init.length hooks child
    (compileChildProgram init hooks child)[entry pc+j]? =
      (compileChildOp hooks entry (entry pc) op)[j]? := by
  have hi : pc < child.length := by
    by_contra! he
    rw [List.getElem?_eq_none he] at h
    contradiction
  have hop := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)
  let entry := childEntry init.length hooks child
  let front := init ++ emitChildBlocks hooks entry 0 (child.take pc)
  let block := compileChildOp hooks entry (entry pc) op
  let tail := emitChildBlocks hooks entry (pc+1) (child.drop (pc+1))
  have hlen : front.length = entry pc := by simp [front, entry, childEntry, emitChildBlocks_length]
  have hprog : compileChildProgram init hooks child = front ++ block ++ tail := by
    unfold compileChildProgram
    change init ++ emitChildBlocks hooks entry 0 child = _
    have hdiv : child = child.take pc ++ op :: child.drop (pc+1) := by
      rw [← hop, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    rw [show emitChildBlocks hooks entry 0 child =
        emitChildBlocks hooks entry 0 (child.take pc ++ op :: child.drop (pc+1)) from congrArg _ hdiv]
    simp [front, block, tail, emitChildBlocks_append, emitChildBlocks, Nat.min_eq_left hi.le,
      List.append_assoc]
  change (compileChildProgram init hooks child)[entry pc+j]? = block[j]?
  rw [hprog, List.append_assoc, ← hlen, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left]
  simpa only [block, compileChildOp_length] using hj

/-- The update block follows the public yield instruction immediately and
starts at the saved successor address used by the online environment. -/
theorem compileChildProgram_yieldAdapter (init : OnlineProgram) (hooks : WrapperHooks)
    (child : OnlineProgram) {pc : ℕ} (h : child[pc]? = some .yield) :
    ∃ leading trailing : OnlineProgram,
      leading.length = childEntry init.length hooks child pc+1 ∧
      compileChildProgram init hooks child =
        leading ++ hooks.afterYield.map (relocateOnline leading.length) ++ trailing := by
  have hi : pc < child.length := by
    by_contra! he
    rw [List.getElem?_eq_none he] at h
    contradiction
  have hop := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)
  let before := child.take pc
  let after := child.drop (pc+1)
  have hsplit : before ++ OnlineInstruction.yield :: after = child := by
    dsimp only [before,after]
    rw [← hop, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hbefore : before.length = pc := by simp [before, Nat.min_eq_left hi.le]
  obtain ⟨head, trailing, hhead, hprog⟩ := compileChildProgram_block init hooks before after .yield
  simp only [hsplit, hbefore] at hhead hprog
  refine ⟨head ++ [.yield], trailing, by simp [hhead], ?_⟩
  simpa [compileChildOp, List.append_assoc, rebase_eq_relocate, hhead] using hprog

/-- Recover the emitted read block at a child input or update instruction. -/
theorem compileChildProgram_readBlock (init : OnlineProgram) (hooks : WrapperHooks)
    (child : OnlineProgram) {pc : ℕ} {op : OnlineInstruction} (hf : child[pc]? = some op)
    (field : Bool) (base len dst address : ℕ)
    (hcode : ∀ entry start, compileChildOp hooks entry start op =
      (virtualReadCode field start base len dst address).map .core) :
    ∃ leading trailing : OnlineProgram,
      leading.length = childEntry init.length hooks child pc ∧
      childEntry init.length hooks child (pc+1) = leading.length+5 ∧
      compileChildProgram init hooks child =
        leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing := by
  have hi : pc < child.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hf
    contradiction
  have hop := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hf)
  let before := child.take pc
  let after := child.drop (pc+1)
  have hsplit : before ++ op :: after = child := by
    dsimp only [before,after]
    rw [← hop, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hbefore : before.length = pc := by simp [before,Nat.min_eq_left hi.le]
  obtain ⟨leading,trailing,hlen,hprog⟩ := compileChildProgram_block init hooks before after op
  simp only [hsplit,hbefore] at hlen hprog
  refine ⟨leading,trailing,hlen,?_,?_⟩
  · rw [childEntry_succ _ _ _ hf, ← hlen]
    have hw : childBlockWidth hooks op = 5 := by
      unfold childBlockWidth
      rw [hcode, List.length_map]
      all_goals rfl
    rw [hw]
  · rw [hcode, ← hlen] at hprog
    exact hprog

theorem compiledVirtualRead_step (init : OnlineProgram) (hooks : WrapperHooks)
    (child : OnlineProgram) {pc : ℕ} {op : OnlineInstruction} (hf : child[pc]? = some op)
    (field : Bool) (base len dst address : ℕ)
    (hcode : ∀ entry start, compileChildOp hooks entry start op =
      (virtualReadCode field start base len dst address).map .core)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hp : s.machine.pc = childEntry init.length hooks child pc)
    (hh : s.machine.halted = false) (hd : s.done = false) :
    let i := s.machine.nr (childReg address)
    let inside := i < s.machine.nr len
    let cost := if inside then 4 else 2
    let u := (onlineStep (compileChildProgram init hooks child) n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = childEntry init.length hooks child (pc+1) ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then
        {q with
          rr := Function.update q.rr dst (if inside then s.machine.rm (s.machine.nr base+i) else 0)}
      else
        {q with
          nr := Function.update q.nr dst (if inside then s.machine.nm (s.machine.nr base+i) else 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j) := by
  obtain ⟨leading,trailing,hentry,hnext,hprog⟩ :=
    compileChildProgram_readBlock init hooks child hf field base len dst address hcode
  dsimp only
  rw [hprog,hnext]
  exact embeddedVirtualRead_simulates leading trailing field base len dst address pc
    n m b T ε G dec S ω s (hp.trans hentry.symm) hh hd

/-- Fetch all fields from virtual memory after the child store. Register 0
contains the row index and register 4 contains the projected-vertex table base. -/
def reloadChildRow : List ArithmeticInstruction :=
  [.natConst 5 1, .natAdd 13 0 0, .natAdd 13 13 0, .natAdd 13 13 5,
   .natAdd 13 16 13, .natLoad 1 13, .natAdd 13 13 5, .natLoad 2 13,
   .natAdd 13 13 5, .natLoad 3 13, .natAdd 14 16 0, .realLoad 0 14]

def refreshTranslatedRow : List ArithmeticInstruction := reloadChildRow ++ translateRowCode

/-- Registers 25 and 26 hold m and 3m. Register 27 holds the base of a
table mapping the three natural addresses of each packed row to its index.
All jumps are local to this hook and are rebased by the compiler. -/
def mirrorStoreCore (realField : Bool) (address : ℕ) : List ArithmeticInstruction :=
  let a := childReg address
  if realField then
    [.natBranch 25 a (3 + refreshTranslatedRow.length) 1,
     .natConst 14 0, .natAdd 0 a 14] ++ refreshTranslatedRow
  else
    [.natConst 14 0, .natBranch a 14 2 5, .natLoad 13 16, .natStore 14 13,
     .jump (8 + refreshTranslatedRow.length), .natBranch a 26 6 (8 + refreshTranslatedRow.length),
     .natAdd 13 27 a, .natLoad 0 13] ++ refreshTranslatedRow

def mirrorAfterStore (realField : Bool) (address : ℕ) : OnlineProgram :=
  (mirrorStoreCore realField address).map .core

theorem mirrorStore_length_write (s : ArithmeticState) (address : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hZero : s.nr (childReg address) = 0) :
    let f := (arithmeticStep (mirrorStoreCore false address))^[5] s
    f.pc = 36 ∧ f.halted = false ∧ f.nm = Function.update s.nm 0 (s.nm (s.nr 16)) ∧ f.rm = s.rm := by
  have hScratch : childReg address ≠ 14 := by unfold childReg; omega
  simp [mirrorStoreCore,refreshTranslatedRow,reloadChildRow,translateRowCode,
    Function.iterate_succ_apply',arithmeticStep,hpc,hh,hScratch,hZero]

theorem mirrorStore_outside (s : ArithmeticState) (field : Bool) (address : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hOutside : if field then s.nr 25 ≤ s.nr (childReg address) else s.nr 26 < s.nr (childReg address)) :
    let f := (arithmeticStep (mirrorStoreCore field address))^[if field then 1 else 3] s
    f.pc = (mirrorStoreCore field address).length ∧ f.halted = false ∧ f.nm = s.nm ∧ f.rm = s.rm := by
  have hScratch : childReg address ≠ 14 := by unfold childReg; omega
  cases field
  · change s.nr 26 < s.nr (childReg address) at hOutside
    have hn := not_le.mpr hOutside
    have hz : s.nr (childReg address) ≠ 0 := by omega
    simp [mirrorStoreCore,refreshTranslatedRow,reloadChildRow,translateRowCode,
      Function.iterate_succ_apply',arithmeticStep,hpc,hh,hScratch,hn,hz]
  · change s.nr 25 ≤ s.nr (childReg address) at hOutside
    simp [mirrorStoreCore,refreshTranslatedRow,reloadChildRow,translateRowCode,
      Function.iterate_succ_apply',arithmeticStep,hpc,hh,hOutside]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem mirrorStore_inside (s : ArithmeticState) (field : Bool) (address : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hInside : if field then s.nr (childReg address) < s.nr 25 else
      0 < s.nr (childReg address) ∧ s.nr (childReg address) ≤ s.nr 26) :
    let a := s.nr (childReg address)
    let i := if field then a else s.nm (s.nr 27 + a)
    let head := i+i+i+1
    let raw := s.nr 16 + head
    let left := s.nr 4 + s.nm (raw+1)
    let right := s.nr 4 + s.nm (raw+1+1)
    let f := (arithmeticStep (mirrorStoreCore field address))^[if field then 31 else 33] s
    f.pc = (mirrorStoreCore field address).length ∧ f.halted = false ∧
      f.nm = Function.update (Function.update (Function.update s.nm head (s.nm raw)) (head+1)
        (s.nm left)) (head+1+1) (s.nm right) ∧
      f.rm = Function.update s.rm i (s.rm left * s.rm (s.nr 16+i)) := by
  have hScratch : childReg address ≠ 14 := by unfold childReg; omega
  cases field
  · change 0 < s.nr (childReg address) ∧ _ at hInside
    obtain ⟨hPos,hBound⟩ := hInside
    have hz := Nat.ne_of_gt hPos
    simp [mirrorStoreCore,refreshTranslatedRow,reloadChildRow,translateRowCode,
      Function.iterate_succ_apply',arithmeticStep,hpc,hh,hScratch,hz,hBound]
  · change s.nr (childReg address) < s.nr 25 at hInside
    have hn := not_le.mpr hInside
    simp [mirrorStoreCore,refreshTranslatedRow,reloadChildRow,translateRowCode,
      Function.iterate_succ_apply',arithmeticStep,hpc,hh,hScratch,hn]

private def writtenRegister : ArithmeticInstruction → Option (Bool × ℕ)
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => some (false,d)
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ |
    .realDiv d _ _ | .realLoad d _ => some (true,d)
  | _ => none

private theorem arithmeticRegister_frame (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ) :
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg := by
  have hStep (a : ArithmeticState) :
      if field then (arithmeticStep program a).rr reg = a.rr reg
      else (arithmeticStep program a).nr reg = a.nr reg := by
    by_cases hh : a.halted = true
    · cases field <;> simp [arithmeticStep,hh]
    have hh' : a.halted = false := Bool.eq_false_iff.mpr hh
    cases hp : program[a.pc]? with
    | none => cases field <;> simp [arithmeticStep,hh',hp]
    | some op =>
      have hOp := h op (List.mem_of_getElem? hp)
      cases field <;> cases op <;>
        simp [writtenRegister,arithmeticStep,hh',hp,Function.update_apply] at hOp ⊢ <;>
        intro he <;> exact (hOp he.symm).elim
  induction ticks with
  | zero => cases field <;> rfl
  | succ ticks ih =>
    have hNext := hStep ((arithmeticStep program)^[ticks] s)
    cases field <;>
      simp only [Bool.false_eq_true,if_false,if_true,Function.iterate_succ_apply'] at hNext ih ⊢ <;>
      exact hNext.trans ih

theorem mirrorStore_registers (s : ArithmeticState) (field : Bool) (address ticks : ℕ) :
    let u := (arithmeticStep (mirrorStoreCore field address))^[ticks] s
    (∀ j, j = 4 ∨ 15 ≤ j → u.nr j = s.nr j) ∧
    (∀ j, 2 < j → u.rr j = s.rr j) := by
  have safe (bank : Bool) (j : ℕ)
      (hj : if bank then 2 < j else j = 4 ∨ 15 ≤ j) :
      ∀ op ∈ mirrorStoreCore field address, writtenRegister op ≠ some (bank,j) := by
    intro op hop hw
    have hm := List.mem_map_of_mem (f := writtenRegister) hop
    rw [hw] at hm
    cases field <;> cases bank <;>
      simp [mirrorStoreCore,refreshTranslatedRow,reloadChildRow,translateRowCode,writtenRegister] at hm hj <;>
      omega
  exact ⟨fun j hj => arithmeticRegister_frame _ false j (safe false j hj) s ticks,
    fun j hj => arithmeticRegister_frame _ true j (safe true j hj) s ticks⟩

def mirrorStoreTicks (s : ArithmeticState) (field : Bool) (address : ℕ) : ℕ :=
  let a := s.nr (childReg address)
  if field then
    if a < s.nr 25 then 31 else 1
  else if a = 0 then 5 else if a ≤ s.nr 26 then 33 else 3

theorem mirrorStoreTicks_le (s : ArithmeticState) (field : Bool) (address : ℕ) :
    mirrorStoreTicks s field address ≤ 33 := by
  cases field <;> simp only [mirrorStoreTicks,Bool.false_eq_true,if_true,if_false] <;>
    split_ifs <;> omega

theorem mirrorStore_run (s : ArithmeticState) (field : Bool) (address : ℕ)
    (hp : s.pc = 0) (hh : s.halted = false) :
    let a := s.nr (childReg address)
    let u := (arithmeticStep (mirrorStoreCore field address))^[mirrorStoreTicks s field address] s
    u.pc = (mirrorStoreCore field address).length ∧ u.halted = false ∧
      (if field = false ∧ a = 0 then
        u.nm = Function.update s.nm 0 (s.nm (s.nr 16)) ∧ u.rm = s.rm
      else if (if field then a < s.nr 25 else a ≤ s.nr 26) then
        let row := if field then a else s.nm (s.nr 27+a)
        let head := row+row+row+1
        let raw := s.nr 16+head
        let left := s.nr 4+s.nm (raw+1)
        let right := s.nr 4+s.nm (raw+1+1)
        u.nm = Function.update (Function.update (Function.update s.nm head (s.nm raw))
          (head+1) (s.nm left)) (head+1+1) (s.nm right) ∧
          u.rm = Function.update s.rm row (s.rm left*s.rm (s.nr 16+row))
      else u.nm = s.nm ∧ u.rm = s.rm) := by
  cases field
  · by_cases hz : s.nr (childReg address) = 0
    · simpa [mirrorStoreTicks,hz,mirrorStoreCore,refreshTranslatedRow,reloadChildRow,translateRowCode]
        using mirrorStore_length_write s address hp hh hz
    · by_cases ha : s.nr (childReg address) ≤ s.nr 26
      · have hi : 0 < s.nr (childReg address) := Nat.pos_of_ne_zero hz
        simpa [mirrorStoreTicks,hz,ha] using mirrorStore_inside s false address hp hh ⟨hi,ha⟩
      · simpa [mirrorStoreTicks,hz,ha] using mirrorStore_outside s false address hp hh (Nat.lt_of_not_ge ha)
  · by_cases ha : s.nr (childReg address) < s.nr 25
    · simpa [mirrorStoreTicks,ha] using mirrorStore_inside s true address hp hh ha
    · simpa [mirrorStoreTicks,ha] using mirrorStore_outside s true address hp hh (Nat.le_of_not_gt ha)

theorem onlineStep_uniform_fetch (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (dst : ℕ)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h : P[s.machine.pc]? = some (.uniform dst)) :
    let x := ω s.history.2.2.length
    onlineStep P n m b T ε G d S ω s = {s with
      machine := {s.machine with
        pc := s.machine.pc+1
        rr := Function.update s.machine.rr dst x}
      work := s.work+1
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])} := by
  simp [onlineStep, hd, hh, h]

theorem virtualState_uniform_register (s : ArithmeticState) (pc dst : ℕ) (x : ℝ) :
    virtualState {s with rr := Function.update s.rr (childReg dst) x} pc =
      {virtualState s pc with rr := Function.update (virtualState s pc).rr dst x} := by
  simp only [virtualState, ArithmeticState.mk.injEq, true_and, and_true]
  funext j
  simp [childReg, Function.update_apply]

theorem compiled_uniform_step (init : OnlineProgram) (hooks : WrapperHooks) (child : OnlineProgram)
    {pc dst : ℕ} (hf : child[pc]? = some (.uniform dst))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hp : s.machine.pc = childEntry init.length hooks child pc)
    (hd : s.done = false) (hh : s.machine.halted = false) :
    let x := ω s.history.2.2.length
    onlineStep (compileChildProgram init hooks child) n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with
          pc := childEntry init.length hooks child (pc+1)
          rr := Function.update s.machine.rr (childReg dst) x}
        work := s.work+1
        history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])} := by
  have hf' : (compileChildProgram init hooks child)[s.machine.pc]? = some (.uniform (childReg dst)) := by
    have h := compileChildProgram_fetch init hooks child (j := 0) hf
      (show 0 < childBlockWidth hooks (.uniform dst) from by change 0 < 1; decide)
    simpa only [Nat.add_zero, ← hp, compileChildOp, List.getElem?_cons_zero] using h
  have hn : childEntry init.length hooks child (pc+1) = s.machine.pc+1 := by
    rw [childEntry_succ _ _ _ hf,← hp]
    rfl
  rw [hn]
  exact onlineStep_uniform_fetch _ n m b T ε G dec S ω s _ hd hh hf'

def onlineCoreCode (P : OnlineProgram) : List ArithmeticInstruction :=
  P.map fun op => match op with
    | .core instruction => instruction
    | _ => .halt

theorem onlineStep_core_fetch (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)) :
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1} := by
  simp [onlineStep, onlineCoreCode, hd, hh, hf]
  congr 1

theorem compiled_core_step (init : OnlineProgram) (hooks : WrapperHooks) (child : OnlineProgram)
    {pc : ℕ} {op physicalOp : ArithmeticInstruction} (s : ArithmeticState)
    (hh : s.halted = false) (hfetch : child[pc]? = some (.core op))
    (hp : s.pc = childEntry init.length hooks child pc)
    (hblock : compileChildOp hooks (childEntry init.length hooks child) s.pc (.core op) =
      [.core physicalOp]) :
    let c := arithmeticStep (onlineCoreCode child) (virtualState s pc)
    let p := arithmeticStep (onlineCoreCode (compileChildProgram init hooks child)) s
    p.pc = childEntry init.length hooks child c.pc ∧ virtualState p c.pc = c := by
  let entry := childEntry init.length hooks child
  have hwidth : childBlockWidth hooks (.core op) = 1 := by
    rw [← compileChildOp_length hooks entry s.pc, hblock]
    rfl
  have hf : (compileChildProgram init hooks child)[s.pc]? = some (.core physicalOp) := by
    have h := compileChildProgram_fetch init hooks child (pc := pc) (j := 0)
      hfetch (by rw [hwidth]; decide)
    dsimp only at h
    rwa [Nat.add_zero, ← hp, hblock] at h
  have hs : (onlineCoreCode child)[pc]? = some op := by simp [onlineCoreCode,hfetch]
  have hd : (onlineCoreCode (compileChildProgram init hooks child))[s.pc]? = some physicalOp := by
    simp [onlineCoreCode,hf]
  exact compiled_single_core hooks entry _ _ op physicalOp s pc hp hh hs hd hblock
    ((childEntry_succ _ _ _ hfetch).trans (by rw [hwidth, ← hp]))

theorem compiled_core_online_step (init : OnlineProgram) (hooks : WrapperHooks) (child : OnlineProgram)
    {pc : ℕ} {op physicalOp : ArithmeticInstruction}
    (hf : child[pc]? = some (.core op))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hp : s.machine.pc = childEntry init.length hooks child pc)
    (hh : s.machine.halted = false) (hd : s.done = false)
    (hblock : compileChildOp hooks (childEntry init.length hooks child) s.machine.pc (.core op) =
      [.core physicalOp]) :
    let c := arithmeticStep (onlineCoreCode child) (virtualState s.machine pc)
    let u := onlineStep (compileChildProgram init hooks child) n m b T ε G dec S ω s
    u.machine.pc = childEntry init.length hooks child c.pc ∧ u.work = s.work+1 ∧ u.done = false ∧
    virtualState u.machine c.pc = c ∧ u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    (∀ j < 64, u.machine.nr j = s.machine.nr j ∧ u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.history = s.history ∧ u.outputs = s.outputs ∧ u.message = s.message := by
  let P := compileChildProgram init hooks child
  let entry := childEntry init.length hooks child
  have hwidth : childBlockWidth hooks (.core op) = 1 := by
    rw [← compileChildOp_length hooks entry s.machine.pc,hblock]
    rfl
  have hPhysical : P[s.machine.pc]? = some (.core physicalOp) := by
    have h := compileChildProgram_fetch init hooks child (pc := pc) (j := 0) hf
      (by rw [hwidth]; decide)
    dsimp only at h
    rwa [Nat.add_zero,← hp,hblock] at h
  obtain ⟨hsPC,hsVirtual⟩ := compiled_core_step init hooks child s.machine hh hf hp hblock
  let q := arithmeticStep (onlineCoreCode P) s.machine
  have hPhysCore : (onlineCoreCode P)[s.machine.pc]? = some physicalOp := by
    simp [onlineCoreCode,hPhysical]
  have hFrame : q.nm = s.machine.nm ∧ q.rm = s.machine.rm ∧
      (∀ j < 64, q.nr j = s.machine.nr j ∧ q.rr j = s.machine.rr j) := by
    dsimp only [q]
    simp only [arithmeticStep,hh,Bool.false_eq_true,if_false,hPhysCore]
    cases op <;>
      simp [compileChildOp,childMemoryCode] at hblock <;>
      subst physicalOp <;>
      simp [Function.update_apply,childReg]
    all_goals omega
  dsimp only
  rw [onlineStep_core_fetch P n m b T ε G dec S ω s physicalOp hd hh hPhysical]
  exact ⟨hsPC,rfl,hd,hsVirtual,hFrame.1,hFrame.2.1,hFrame.2.2,rfl,rfl,rfl,rfl⟩

/-- Both loads and stores start with the same two translated memory
instructions. At the end of a store prefix the wrapper hook can refresh
the printed output without touching the virtual child memory. -/
theorem compiled_memory_prefix (init : OnlineProgram) (hooks : WrapperHooks) (child : OnlineProgram)
    (realField store : Bool) (address value : ℕ) {pc : ℕ}
    (hf : child[pc]? = some (.core (childMemoryOp realField store address value)))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hp : s.machine.pc = childEntry init.length hooks child pc)
    (hh : s.machine.halted = false) (hd : s.done = false) :
    let result := (arithmeticStep (childMemoryCode realField store address value))^[2]
      {s.machine with pc := 0}
    (onlineStep (compileChildProgram init hooks child) n m b T ε G dec S ω)^[2] s =
      {s with machine := {result with pc := s.machine.pc+2}, work := s.work+2} := by
  let op : OnlineInstruction := .core (childMemoryOp realField store address value)
  let P := compileChildProgram init hooks child
  let entry := childEntry init.length hooks child
  let block := childMemoryCode realField store address value
  have hPrefix : ∀ j < 2, (compileChildOp hooks entry (entry pc) op)[j]? = (block.map .core)[j]? := by
    intro j hj
    cases realField <;> cases store <;>
      simp only [op,block,childMemoryOp,compileChildOp]
    all_goals first | rfl | exact List.getElem?_append_left (by simpa [childMemoryCode] using hj)
  have hWidth : 2 ≤ childBlockWidth hooks op := by
    cases realField <;> cases store <;>
      simp [childBlockWidth,op,childMemoryOp,compileChildOp,childMemoryCode] <;> omega
  have hFetch (j : ℕ) (hj : j < 2) : P[s.machine.pc+j]? = (block.map .core)[j]? := by
    rw [hp]
    exact (compileChildProgram_fetch init hooks child hf (hj.trans_le hWidth)).trans (hPrefix j hj)
  have h0 : P[s.machine.pc]? = some (.core (.natAdd 31 16 (childReg address))) := by
    have hFirst : (block.map OnlineInstruction.core)[0]? =
        some (.core (.natAdd 31 16 (childReg address))) := rfl
    rw [← hFirst, ← hFetch 0 (by decide),Nat.add_zero]
  have h1 := hFetch 1 (by decide)
  change (onlineStep P n m b T ε G dec S ω)^[2] s = _
  cases realField <;> cases store <;>
    simp [Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
      childMemoryCode,block,h0,h1,hd,hh,Nat.add_assoc]

theorem compiled_load_step (init : OnlineProgram) (hooks : WrapperHooks) (child : OnlineProgram)
    (field : Bool) (address dst : ℕ) {pc : ℕ}
    (hf : child[pc]? = some (.core (childMemoryOp field false address dst)))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hp : s.machine.pc = childEntry init.length hooks child pc)
    (hh : s.machine.halted = false) (hd : s.done = false) :
    let u := (onlineStep (compileChildProgram init hooks child) n m b T ε G dec S ω)^[2] s
    u.machine.pc = childEntry init.length hooks child (pc+1) ∧ u.work = s.work+2 ∧
    u.machine.halted = false ∧ u.done = false ∧
    virtualState u.machine (pc+1) = arithmeticStep (onlineCoreCode child) (virtualState s.machine pc) ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.history = s.history ∧ u.outputs = s.outputs ∧ u.message = s.message := by
  let a := {s.machine with pc := 0}
  let result := (arithmeticStep (childMemoryCode field false address dst))^[2] a
  have hn : childEntry init.length hooks child (pc+1) = s.machine.pc+2 := by
    rw [childEntry_succ _ _ _ hf,← hp]
    cases field <;> rfl
  have hRun := compiled_memory_prefix init hooks child field false address dst hf
    n m b T ε G dec S ω s hp hh hd
  have hFetch : (onlineCoreCode child)[pc]? = some (childMemoryOp field false address dst) := by
    simp [onlineCoreCode,hf]
  have hResult := (childMemoryCode_simulates field false address dst a rfl hh).2
  have hSim : virtualState {result with pc := s.machine.pc+2} (pc+1) =
      arithmeticStep (onlineCoreCode child) (virtualState s.machine pc) := by
    change {virtualState result 1 with pc := pc+1} = _
    rw [show virtualState result 1 = _ from hResult]
    cases field <;> simp [a,arithmeticStep,virtualState,childMemoryOp,hh,hFetch]
  have hMem : result.nm = s.machine.nm ∧ result.rm = s.machine.rm ∧ result.halted = false := by
    cases field <;> simp [result,a,childMemoryCode,Function.iterate_succ_apply',arithmeticStep,hh]
  have hNat : ∀ j < 64, j ≠ 31 → result.nr j = s.machine.nr j := by
    intro j hj h31
    have hj' : j ≠ childReg dst := by unfold childReg; omega
    cases field <;> simp [result,a,childMemoryCode,Function.iterate_succ_apply',arithmeticStep,hh,
      Function.update_of_ne h31,Function.update_of_ne hj']
  have hReal : ∀ j < 64, result.rr j = s.machine.rr j := by
    intro j hj
    have hj' : j ≠ childReg dst := by unfold childReg; omega
    cases field <;> simp [result,a,childMemoryCode,Function.iterate_succ_apply',arithmeticStep,hh,
      Function.update_of_ne hj']
  dsimp only at hRun ⊢
  rw [hRun]
  exact ⟨hn.symm,rfl,hMem.2.2,hd,hSim,hMem.1,hMem.2.1,hNat,hReal,rfl,rfl,rfl,rfl⟩

/-- Locate the mirror hook between the physical store and the next child
instruction, with branch targets measured from the actual hook address. -/
theorem compileChildProgram_storeMirror (init yieldAdapter child : OnlineProgram)
    (field : Bool) (address value : ℕ) {pc : ℕ}
    (hf : child[pc]? = some (.core (childMemoryOp field true address value))) :
    let hooks : WrapperHooks := ⟨mirrorAfterStore,yieldAdapter⟩
    let entry := childEntry init.length hooks child
    ∃ leading trailing : OnlineProgram,
      leading.length = entry pc+2 ∧
      entry (pc+1) = leading.length+(mirrorStoreCore field address).length ∧
      embedCoreBlock leading (mirrorStoreCore field address) trailing = compileChildProgram init hooks child := by
  let hooks : WrapperHooks := ⟨mirrorAfterStore,yieldAdapter⟩
  let entry := childEntry init.length hooks child
  let op : OnlineInstruction := .core (childMemoryOp field true address value)
  let before := child.take pc
  let after := child.drop (pc+1)
  obtain ⟨hi,hop⟩ := List.getElem?_eq_some_iff.mp hf
  have hop' : child[pc] = op := hop
  have hbefore : before.length = pc := by simp [before, Nat.min_eq_left hi.le]
  have hsplit : before ++ op :: after = child := by
    dsimp only [before,after]
    rw [← hop',← List.drop_eq_getElem_cons hi,List.take_append_drop]
  obtain ⟨head,tail,hhead,hprog⟩ := compileChildProgram_block init hooks before after op
  simp only [hsplit,hbefore] at hhead hprog
  let prefixCode := (childMemoryCode field true address value).map OnlineInstruction.core
  let leading := head ++ prefixCode
  have hprefix : prefixCode.length = 2 := by simp [prefixCode,childMemoryCode]
  have hLead : leading.length = entry pc+2 := by
    change (head ++ prefixCode).length = _
    rw [List.length_append,hprefix,hhead]
  have hStore (cur : ℕ) :
      compileChildOp hooks entry cur op = prefixCode ++
        ((mirrorStoreCore field address).map OnlineInstruction.core).map (relocateOnline (cur+2)) := by
    cases field <;> simp only [op,prefixCode,hooks,childMemoryOp,compileChildOp,mirrorAfterStore,rebase_eq_relocate]
  have hWidth : childBlockWidth hooks op = 2+(mirrorStoreCore field address).length := by
    rw [← compileChildOp_length hooks entry (entry pc),hStore,List.length_append,hprefix]
    simp
  refine ⟨leading,tail,hLead,?_,?_⟩
  · rw [childEntry_succ _ _ _ hf,hWidth,hLead,Nat.add_assoc]
  · unfold embedCoreBlock
    rw [hLead,hprog,hStore]
    simp only [leading,List.map_map,List.append_assoc] <;> rfl

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-ram.lean -/
section
set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Registers r0, r1, r2 start with the input weight, bucket ratio, and
lowest threshold. The program advances while the next threshold is at
most the weight. Natural register 0 receives the bucket index. -/
def findWeightBucketKernel : List ArithmeticInstruction :=
  [.natConst 0 0, .natConst 1 1, .realConst 3 0,
   .realMul 4 2 1, .realBranch 4 0 5 8, .realAdd 2 4 3,
   .natAdd 0 0 1, .jump 3]

private theorem bucketKernel_advance (s : ArithmeticState) (hpc : s.pc = 3)
    (hh : s.halted = false) (hunit : s.nr 1 = 1) (hzero : s.rr 3 = 0)
    (hNext : s.rr 2 * s.rr 1 ≤ s.rr 0) :
    (arithmeticStep findWeightBucketKernel)^[5] s =
      {s with
        nr := Function.update s.nr 0 (s.nr 0 + 1)
        rr := Function.update (Function.update s.rr 4 (s.rr 2 * s.rr 1)) 2 (s.rr 2 * s.rr 1)} := by
  simp [Function.iterate_succ_apply', arithmeticStep, findWeightBucketKernel,
    hpc, hh, hunit, hzero, hNext]

private theorem bucketKernel_exit (s : ArithmeticState) (hpc : s.pc = 3)
    (hh : s.halted = false) (hExit : s.rr 0 < s.rr 2 * s.rr 1) :
    (arithmeticStep findWeightBucketKernel)^[2] s =
      {s with
        pc := 8
        rr := Function.update s.rr 4 (s.rr 2 * s.rr 1)} := by
  have noNext : ¬s.rr 2 * s.rr 1 ≤ s.rr 0 := by linarith
  simp [Function.iterate_succ_apply', arithmeticStep, findWeightBucketKernel, hpc, hh, noNext]

private theorem bucketKernel_loop (s : ArithmeticState) (k remaining : ℕ)
    (lower a weight : ℝ) (hlo : 0 < lower) (ha : 1 < a)
    (hlower : lower * a ^ k ≤ weight) (hupper : weight < lower * a ^ (k + 1))
    (hpc : s.pc = 3) (hh : s.halted = false) (hunit : s.nr 1 = 1) (hzero : s.rr 3 = 0)
    (hw : s.rr 0 = weight) (hratio : s.rr 1 = a)
    (hcurrent : s.rr 2 = lower * a ^ s.nr 0) (hcount : s.nr 0 + remaining = k) :
    let done := (arithmeticStep findWeightBucketKernel)^[5 * remaining + 2] s
    done.pc = 8 ∧ done.nr 0 = k ∧ done.rr 2 = lower * a ^ k ∧
      done.nm = s.nm ∧ done.rm = s.rm ∧ done.halted = false ∧
      (∀ j, j ≠ 0 → done.nr j = s.nr j) ∧
      (∀ j, j ≠ 2 → j ≠ 4 → done.rr j = s.rr j) := by
  induction remaining generalizing s with
  | zero =>
    have hIndex : s.nr 0 = k := by omega
    have hExit : s.rr 0 < s.rr 2 * s.rr 1 := by
      rw [hw, hcurrent, hIndex, hratio]
      rwa [pow_succ, ← mul_assoc] at hupper
    have hz := bucketKernel_exit s hpc hh hExit
    simp [hz, hIndex, hcurrent, hh]
    intro j _ h4
    exact Function.update_of_ne h4 _ _
  | succ remaining ih =>
    have hidx : s.nr 0 + 1 ≤ k := by omega
    have hNext : s.rr 2 * s.rr 1 ≤ s.rr 0 := by
      calc
        _ = lower * a ^ (s.nr 0 + 1) := by rw [hcurrent, hratio, pow_succ]; ring
        _ ≤ lower * a ^ k :=
          mul_le_mul_of_nonneg_left ((pow_right_strictMono₀ ha).monotone hidx) hlo.le
        _ ≤ _ := by rwa [hw]
    let next : ArithmeticState := {s with
      nr := Function.update s.nr 0 (s.nr 0 + 1)
      rr := Function.update (Function.update s.rr 4 (s.rr 2 * s.rr 1)) 2 (s.rr 2 * s.rr 1)}
    have hAdvance : (arithmeticStep findWeightBucketKernel)^[5] s = next :=
      bucketKernel_advance s hpc hh hunit hzero hNext
    have hSteps : 5 * (remaining + 1) + 2 = 5 * remaining + 2 + 5 := by omega
    dsimp only
    rw [hSteps, Function.iterate_add_apply, hAdvance]
    have hCurrent' : next.rr 2 = lower * a ^ next.nr 0 := by
      simp [next, hcurrent, hratio, pow_succ, mul_assoc]
    have hCount' : next.nr 0 + remaining = k := by simp [next]; omega
    obtain ⟨hp', hk', hs', hn', hm', hl', hnr, hrr⟩ :=
      ih next hpc hh (by simp [next, hunit]) (by simp [next, hzero])
      (by simp [next, hw]) (by simp [next, hratio]) hCurrent' hCount'
    exact ⟨hp', hk', hs', hn', hm', hl',
      fun j h0 => (hnr j h0).trans (by simp [next,h0]),
      fun j h2 h4 => (hrr j h2 h4).trans (by simp [next,h2,h4])⟩

/-- The concrete bucket selection computes both the index and its scale
without an uncharged real logarithm or exponentiation operation. -/
theorem findWeightBucketKernel_correct (s : ArithmeticState) (k : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hlo : 0 < s.rr 2) (ha : 1 < s.rr 1)
    (hLower : s.rr 2 * s.rr 1 ^ k ≤ s.rr 0)
    (hUpper : s.rr 0 < s.rr 2 * s.rr 1 ^ (k + 1)) :
    let done := (arithmeticStep findWeightBucketKernel)^[5 * k + 5] s
    done.pc = 8 ∧ done.nr 0 = k ∧ done.nr 1 = 1 ∧ done.rr 2 = s.rr 2 * s.rr 1 ^ k ∧
      done.nm = s.nm ∧ done.rm = s.rm ∧ done.halted = false ∧
      (∀ j, j ≠ 0 → j ≠ 1 → done.nr j = s.nr j) ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → done.rr j = s.rr j) := by
  let init : ArithmeticState := {s with
    pc := 3
    nr := Function.update (Function.update s.nr 0 0) 1 1
    rr := Function.update s.rr 3 0}
  have hInit : (arithmeticStep findWeightBucketKernel)^[3] s = init := by
    simp [Function.iterate_succ_apply', arithmeticStep, findWeightBucketKernel, hpc, hh, init]
  dsimp only
  rw [show 5 * k + 5 = 5 * k + 2 + 3 by omega, Function.iterate_add_apply, hInit]
  obtain ⟨hp', hk', hs', hn', hm', hl', hnr, hrr⟩ :=
    bucketKernel_loop init k k (s.rr 2) (s.rr 1) (s.rr 0) hlo ha hLower hUpper
      rfl hh (by simp [init]) (by simp [init]) (by simp [init]) (by simp [init])
      (by simp [init]) (by simp [init])
  refine ⟨hp', hk', (hnr 1 (by decide)).trans (by simp [init]), hs', hn', hm', hl',
    fun j h0 h1 => (hnr j h0).trans (by simp [init,h0,h1]),
    fun j h2 h3 h4 => (hrr j h2 h4).trans (by simp [init,h3])⟩

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-input-ram.lean -/
section
set_option autoImplicit false
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.Reduction

/-- Encode an already classified insertion in the child update buffers.
Register 0 is the class, 34 the directory, and 37,38,39 the raw id,u,v. -/
def encodeLiftInsert : List ArithmeticInstruction :=
  [.natConst 1 1, .natConst 6 0, .natAdd 3 34 0, .natLoad 3 3,
   .natAdd 7 3 38, .natAdd 8 3 39, .natStore 19 6,
   .natAdd 9 19 1, .natStore 9 37, .natAdd 9 9 1, .natStore 9 7,
   .natAdd 9 9 1, .natStore 9 8, .realConst 6 1, .realStore 20 6,
   .natConst 23 4, .natConst 24 1]

theorem encodeLiftInsert_correct (s : ArithmeticState) (hp : s.pc = 0)
    (hh : s.halted = false) :
    let u := (arithmeticStep encodeLiftInsert)^[17] s
    let a := s.nr 19
    let off := s.nm (s.nr 34 + s.nr 0)
    u.pc = 17 ∧ u.halted = false ∧ u.nr 23 = 4 ∧ u.nr 24 = 1 ∧
    u.nm = Function.update (Function.update (Function.update (Function.update s.nm a 0)
      (a+1) (s.nr 37)) (a+2) (off+s.nr 38)) (a+3) (off+s.nr 39) ∧
    u.rm = Function.update s.rm (s.nr 20) 1 ∧
    (∀ j, (j = 4 ∨ 9 < j) → j ≠ 23 → j ≠ 24 → u.nr j = s.nr j) ∧
    (∀ j, j ≠ 6 → u.rr j = s.rr j) := by
  simp [encodeLiftInsert, Function.iterate_succ_apply', arithmeticStep, hp, hh, Nat.add_assoc]
  constructor
  · intro j hj h23 h24
    simp only [Function.update_of_ne h23, Function.update_of_ne h24,
      Function.update_of_ne (by omega : j ≠ 1), Function.update_of_ne (by omega : j ≠ 3),
      Function.update_of_ne (by omega : j ≠ 6), Function.update_of_ne (by omega : j ≠ 7),
      Function.update_of_ne (by omega : j ≠ 8), Function.update_of_ne (by omega : j ≠ 9)]
  · intro j hj
    exact Function.update_of_ne hj _ _

/-- Deletion retains the original identifier and has no real fields. -/
def encodeLiftDelete : List ArithmeticInstruction :=
  [.natConst 1 1, .natStore 19 1, .natAdd 9 19 1, .natStore 9 37,
   .natConst 23 2, .natConst 24 0]

theorem encodeLiftDelete_correct (s : ArithmeticState) (hp : s.pc = 0)
    (hh : s.halted = false) :
    let u := (arithmeticStep encodeLiftDelete)^[6] s
    u.pc = 6 ∧ u.halted = false ∧ u.nr 23 = 2 ∧ u.nr 24 = 0 ∧
    u.nm = Function.update (Function.update s.nm (s.nr 19) 1) (s.nr 19+1) (s.nr 37) ∧
    u.rm = s.rm ∧ (∀ j, (j = 4 ∨ 9 < j) → j ≠ 23 → j ≠ 24 → u.nr j = s.nr j) ∧ u.rr = s.rr := by
  simp [encodeLiftDelete, Function.iterate_succ_apply', arithmeticStep, hp, hh]
  intro j hj h23 h24
  simp only [Function.update_of_ne h23, Function.update_of_ne h24,
    Function.update_of_ne (by omega : j ≠ 1), Function.update_of_ne (by omega : j ≠ 9)]

/-- The child sees the encoded update through its two bounded input buffers. -/
def VirtualUpdateBuffer (s : ArithmeticState) (msg : EncodedUpdate) : Prop :=
  s.nr 23 = msg.1.length ∧ s.nr 24 = msg.2.length ∧
    (∀ i < msg.1.length, s.nm (s.nr 19+i) = msg.1[i]?.getD 0) ∧
    (∀ i < msg.2.length, s.rm (s.nr 20+i) = msg.2[i]?.getD 0)

theorem updateBuffer_insert (s u : ArithmeticState) (id uLabel vLabel : ℕ)
    (h19 : u.nr 19 = s.nr 19) (h20 : u.nr 20 = s.nr 20)
    (h23 : u.nr 23 = 4) (h24 : u.nr 24 = 1)
    (hn : u.nm = Function.update (Function.update (Function.update (Function.update s.nm (s.nr 19) 0)
      (s.nr 19+1) id) (s.nr 19+2) uLabel) (s.nr 19+3) vLabel)
    (hr : u.rm = Function.update s.rm (s.nr 20) 1) :
    VirtualUpdateBuffer u ([0,id,uLabel,vLabel],[1]) := by
  refine ⟨h23,h24,?_,?_⟩
  · intro i hi
    have hi' : i < 4 := hi
    rw [hn,h19]
    interval_cases i <;> simp [Function.update_apply]
  · intro i hi
    have hi' : i < 1 := hi
    interval_cases i
    simp [hr,h20]

theorem updateBuffer_delete (s u : ArithmeticState) (id : ℕ)
    (h19 : u.nr 19 = s.nr 19) (h23 : u.nr 23 = 2) (h24 : u.nr 24 = 0)
    (hn : u.nm = Function.update (Function.update s.nm (s.nr 19) 1) (s.nr 19+1) id) :
    VirtualUpdateBuffer u ([1,id],[]) := by
  refine ⟨h23,h24,?_,?_⟩
  · intro i hi
    have hi' : i < 2 := hi
    rw [hn,h19]
    interval_cases i <;> simp [Function.update_apply]
  · simp

theorem updateBuffer_readNat {s : ArithmeticState} {msg : EncodedUpdate}
    (h : VirtualUpdateBuffer s msg) (i : ℕ) :
    (if i < s.nr 23 then s.nm (s.nr 19+i) else 0) = msg.1[i]?.getD 0 := by
  rw [h.1]
  by_cases hi : i < msg.1.length
  · rw [if_pos hi]
    exact h.2.2.1 i hi
  · simp [hi, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem updateBuffer_readReal {s : ArithmeticState} {msg : EncodedUpdate}
    (h : VirtualUpdateBuffer s msg) (i : ℕ) :
    (if i < s.nr 24 then s.rm (s.nr 20+i) else 0) = msg.2[i]?.getD 0 := by
  rw [h.2.1]
  by_cases hi : i < msg.2.length
  · rw [if_pos hi]
    exact h.2.2.2 i hi
  · simp [hi, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-tables.lean -/
section
set_option autoImplicit false
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.Reduction

/-- Build both lookup tables used at updates: the vertex label and scale
for each lifted vertex, and the first lifted label for each class.
Registers 32 and 33 hold n and K, registers 4 and 34 the two table bases,
and real registers 35 and 36 the initial bucket scale and geometric ratio. -/
def classTableCode : List ArithmeticInstruction :=
  [.natConst 0 0, .natConst 1 1, .natConst 2 0,
   .natBranch 33 0 17 4, .natAdd 3 34 0, .natStore 3 2, .natConst 6 0,
   .natBranch 32 6 14 8, .natAdd 3 4 2, .natStore 3 6, .realStore 3 35,
   .natAdd 2 2 1, .natAdd 6 6 1, .jump 7,
   .realMul 35 35 36, .natAdd 0 0 1, .jump 3]

theorem classTable_initialize (s : ArithmeticState) (hp : s.pc = 0)
    (hh : s.halted = false) :
    (arithmeticStep classTableCode)^[3] s =
      {s with
        pc := 3
        nr := Function.update (Function.update (Function.update s.nr 0 0) 1 1) 2 0} := by
  simp [Function.iterate_succ_apply', arithmeticStep, classTableCode, hp, hh]

theorem classTable_exit (s : ArithmeticState) (hp : s.pc = 3)
    (hh : s.halted = false) (hk : s.nr 33 ≤ s.nr 0) :
    arithmeticStep classTableCode s = {s with pc := 17} := by
  simp [arithmeticStep, classTableCode, hp, hh, hk]

theorem classTable_vertexStep (s : ArithmeticState) (hp : s.pc = 7)
    (hh : s.halted = false) (hone : s.nr 1 = 1) (hj : s.nr 6 < s.nr 32) :
    (arithmeticStep classTableCode)^[7] s =
      {s with
        nr := Function.update (Function.update (Function.update s.nr 3 (s.nr 4 + s.nr 2))
          2 (s.nr 2+1)) 6 (s.nr 6+1)
        nm := Function.update s.nm (s.nr 4+s.nr 2) (s.nr 6)
        rm := Function.update s.rm (s.nr 4+s.nr 2) (s.rr 35)} := by
  simp [Function.iterate_succ_apply',arithmeticStep,classTableCode,hp,hh,hone,not_le.mpr hj]

theorem classTable_startClass (s : ArithmeticState) (hp : s.pc = 3)
    (hh : s.halted = false) (hk : s.nr 0 < s.nr 33) :
    (arithmeticStep classTableCode)^[4] s =
      {s with
        pc := 7
        nr := Function.update (Function.update s.nr 3 (s.nr 34+s.nr 0)) 6 0
        nm := Function.update s.nm (s.nr 34+s.nr 0) (s.nr 2)} := by
  simp [Function.iterate_succ_apply',arithmeticStep,classTableCode,hp,hh,not_le.mpr hk]

theorem classTable_finishClass (s : ArithmeticState) (hp : s.pc = 7)
    (hh : s.halted = false) (hone : s.nr 1 = 1) (hj : s.nr 32 ≤ s.nr 6) :
    (arithmeticStep classTableCode)^[4] s =
      {s with
        pc := 3
        nr := Function.update s.nr 0 (s.nr 0+1)
        rr := Function.update s.rr 35 (s.rr 35*s.rr 36)} := by
  simp [Function.iterate_succ_apply',arithmeticStep,classTableCode,hp,hh,hone,hj]

/-- Running the inner loop writes exactly the next t entries in both memory banks. -/
theorem classTable_vertices (s : ArithmeticState) (hp : s.pc = 7)
    (hh : s.halted = false) (hone : s.nr 1 = 1) (hz : s.nr 6 = 0)
    (t : ℕ) (ht : t ≤ s.nr 32) :
    let u := (arithmeticStep classTableCode)^[7*t] s
    let base := s.nr 4 + s.nr 2
    u.pc = 7 ∧ u.halted = false ∧ u.nr 2 = s.nr 2 + t ∧ u.nr 6 = t ∧
    (∀ i, i ≠ 2 → i ≠ 3 → i ≠ 6 → u.nr i = s.nr i) ∧ u.rr = s.rr ∧
    (∀ a, u.nm a = if base ≤ a ∧ a < base+t then a-base else s.nm a) ∧
    (∀ a, u.rm a = if base ≤ a ∧ a < base+t then s.rr 35 else s.rm a) := by
  induction t with
  | zero => simp [hp, hh, hz]
  | succ t ih =>
    obtain ⟨hpc, hhalt, htwo, hsix, hreg, hreal, hnatMem, hrealMem⟩ := ih (by omega)
    have hstep := classTable_vertexStep _ hpc hhalt ((hreg 1 (by decide) (by decide)
      (by decide)).trans hone) (by rw [hsix, hreg 32 (by decide) (by decide) (by decide)]; omega)
    dsimp only
    rw [Nat.mul_succ, Nat.add_comm (7*t) 7, Function.iterate_add_apply, hstep]
    have hfour := hreg 4 (by decide) (by decide) (by decide)
    refine ⟨hpc, hhalt, ?_, ?_, ?_, hreal, ?_, ?_⟩
    · simp [htwo, Nat.add_assoc]
    · simp [hsix]
    · intro i hi2 hi3 hi6
      simpa [Function.update_of_ne, hi2, hi3, hi6] using hreg i hi2 hi3 hi6
    · intro a
      simp only [hfour, htwo, ← Nat.add_assoc, hsix]
      split_ifs <;> simp_all [Function.update_apply] <;> split_ifs <;> omega
    · intro a
      simp only [hfour, htwo, ← Nat.add_assoc, hreal]
      simp only [Function.update_apply, hrealMem]
      split_ifs <;> first | rfl | omega

/-- One entire class, including the separate directory entry for its offset. -/
theorem classTable_class (s : ArithmeticState) (hp : s.pc = 3)
    (hh : s.halted = false) (hone : s.nr 1 = 1) (hk : s.nr 0 < s.nr 33) :
    let n := s.nr 32
    let u := (arithmeticStep classTableCode)^[4 + 7*n + 4] s
    let base := s.nr 4 + s.nr 2
    u.pc = 3 ∧ u.halted = false ∧ u.nr 0 = s.nr 0+1 ∧ u.nr 2 = s.nr 2+n ∧
    (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 6 → u.nr i = s.nr i) ∧
    u.rr = Function.update s.rr 35 (s.rr 35*s.rr 36) ∧
    (∀ a, u.nm a = if base ≤ a ∧ a < base+n then a-base
        else Function.update s.nm (s.nr 34+s.nr 0) (s.nr 2) a) ∧
    (∀ a, u.rm a = if base ≤ a ∧ a < base+n then s.rr 35 else s.rm a) := by
  let f := arithmeticStep classTableCode
  let q := f^[4] s
  have hq : q = _ := classTable_startClass s hp hh hk
  have hq32 : q.nr 32 = s.nr 32 := by simp [hq]
  obtain ⟨hpc, hhalt, htwo, hsix, hreg, hreal, hn, hr⟩ :=
    classTable_vertices q (by simp [hq]) (by simp [hq, hh]) (by simp [hq, hone])
      (by simp [hq]) (s.nr 32) (by omega)
  have hlast := classTable_finishClass _ hpc hhalt
    ((hreg 1 (by decide) (by decide) (by decide)).trans (by simp [hq, hone]))
    (by rw [hsix, hreg 32 (by decide) (by decide) (by decide), hq32])
  dsimp only
  rw [Nat.add_comm (4+7*s.nr 32) 4, Function.iterate_add_apply,
    Nat.add_comm 4 (7*s.nr 32), Function.iterate_add_apply]
  change _root_.id (f^[4] (f^[7*s.nr 32] q)).pc = 3 ∧ _
  rw [show f^[4] (f^[7*s.nr 32] q) = _ from hlast]
  refine ⟨rfl, hhalt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_self, hreg 0 (by decide) (by decide) (by decide)]
    simp [hq]
  · simpa [hq] using htwo
  · intro i hi0 hi2 hi3 hi6
    simpa [Function.update_of_ne, hi0, hi3, hi6, hq] using hreg i hi2 hi3 hi6
  · rw [hreal]
    simp [hq]
  · simpa [hq] using hn
  · simpa [hq] using hr

/-- At each outer-loop header all completed classes can be queried, including
the directory offsets for classes with no vertices. -/
theorem classTable_classes (s : ArithmeticState) (hp : s.pc = 3)
    (hh : s.halted = false) (hone : s.nr 1 = 1) (hk0 : s.nr 0 = 0)
    (hlabel : s.nr 2 = 0) (hsep : s.nr 4 + s.nr 33 * s.nr 32 ≤ s.nr 34)
    (k : ℕ) (hk : k ≤ s.nr 33) :
    let n := s.nr 32
    let u := (arithmeticStep classTableCode)^[(4+7*n+4)*k] s
    u.pc = 3 ∧ u.halted = false ∧ u.nr 0 = k ∧ u.nr 2 = k*n ∧
    (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 6 → u.nr i = s.nr i) ∧
    u.rr 35 = s.rr 35 * s.rr 36 ^ k ∧ u.rr 36 = s.rr 36 ∧
    (∀ b < k, u.nm (s.nr 34+b) = b*n) ∧
    (∀ b < k, ∀ j < n, u.nm (s.nr 4+b*n+j) = j ∧
      u.rm (s.nr 4+b*n+j) = s.rr 35 * s.rr 36 ^ b) ∧
    (∀ i, i ≠ 35 → u.rr i = s.rr i) ∧
    (∀ a, (a < s.nr 4 ∨ s.nr 4+s.nr 33*n ≤ a) →
      (a < s.nr 34 ∨ s.nr 34+s.nr 33 ≤ a) → u.nm a = s.nm a) ∧
    (∀ a, (a < s.nr 4 ∨ s.nr 4+s.nr 33*n ≤ a) → u.rm a = s.rm a) := by
  induction k with
  | zero => simp [hp, hh, hk0, hlabel]
  | succ k ih =>
    obtain ⟨hpc, hhalt, hindex, hcount, hregs, hscale, hratio, hdir, hvertices,
      hrrFrame, hnFrame, hrFrame⟩ :=
      ih (by omega)
    have h1 := hregs 1 (by decide) (by decide) (by decide) (by decide)
    have h4 := hregs 4 (by decide) (by decide) (by decide) (by decide)
    have h32 := hregs 32 (by decide) (by decide) (by decide) (by decide)
    have h33 := hregs 33 (by decide) (by decide) (by decide) (by decide)
    have h34 := hregs 34 (by decide) (by decide) (by decide) (by decide)
    have step := classTable_class _ hpc hhalt (h1.trans hone) (by rw [hindex, h33]; omega)
    dsimp only at step ⊢
    rw [h32] at step
    rw [Nat.mul_succ, Nat.add_comm ((4+7*s.nr 32+4)*k), Function.iterate_add_apply]
    obtain ⟨hpc', hh', hk', hlen', hregs', hrr', hnm', hrm'⟩ := step
    refine ⟨hpc', hh', hk'.trans (by rw [hindex]), hlen'.trans (by rw [hcount, Nat.succ_mul]),
      fun i a b c d => (hregs' i a b c d).trans (hregs i a b c d), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrr', Function.update_self, hscale, hratio, pow_succ, mul_assoc]
    · rw [hrr', Function.update_of_ne (by decide : (36 : ℕ) ≠ 35), hratio]
    · intro b hb
      have hroom := Nat.mul_le_mul_right (s.nr 32) hk
      rw [hnm', h4, hcount, h34, hindex, if_neg (by rw [Nat.succ_mul] at hroom; omega)]
      by_cases he : b = k
      · simp [he]
      · rw [Function.update_of_ne (by omega), hdir b (by omega)]
    · intro b hb j hj
      rw [hnm', hrm', h4, hcount, h34, hindex, hscale]
      by_cases he : b = k
      · subst b
        simp [hj, Nat.add_assoc] <;> omega
      · have hb' : b < k := by omega
        have hless := Nat.mul_le_mul_right (s.nr 32) (Nat.succ_le_of_lt hb')
        rw [Nat.succ_mul] at hless
        have hroom := Nat.mul_le_mul_right (s.nr 32) (show k ≤ s.nr 33 by omega)
        split_ifs <;> first | omega | (rw [Function.update_of_ne (by omega)]; exact hvertices b hb' j hj)
    · intro i hi
      rw [hrr', Function.update_of_ne hi]
      exact hrrFrame i hi
    · intro a hv hd
      have hroom := Nat.mul_le_mul_right (s.nr 32) hk
      rw [Nat.succ_mul] at hroom
      rw [hnm', h4, hcount, h34, hindex, if_neg (by omega), Function.update_of_ne (by omega)]
      exact hnFrame a hv hd
    · intro a hv
      have hroom := Nat.mul_le_mul_right (s.nr 32) hk
      rw [Nat.succ_mul] at hroom
      rw [hrm',h4,hcount,if_neg (by omega)]
      exact hrFrame a hv

/-- Complete table construction from program entry, with the charged running time. -/
theorem classTable_run (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hsep : s.nr 4 + s.nr 33 * s.nr 32 ≤ s.nr 34) :
    let n := s.nr 32
    let K := s.nr 33
    let u := (arithmeticStep classTableCode)^[3+(4+7*n+4)*K+1] s
    u.pc = 17 ∧ u.halted = false ∧ u.nr 2 = K*n ∧
    (∀ b < K, u.nm (s.nr 34+b) = b*n) ∧
    (∀ b < K, ∀ j < n, u.nm (s.nr 4+b*n+j) = j ∧
      u.rm (s.nr 4+b*n+j) = s.rr 35 * s.rr 36 ^ b) ∧
    (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 6 → u.nr i = s.nr i) ∧
    (∀ i, i ≠ 35 → u.rr i = s.rr i) ∧
    (∀ a, (a < s.nr 4 ∨ s.nr 4+K*n ≤ a) →
      (a < s.nr 34 ∨ s.nr 34+K ≤ a) → u.nm a = s.nm a) ∧
    (∀ a, (a < s.nr 4 ∨ s.nr 4+K*n ≤ a) → u.rm a = s.rm a) := by
  let f := arithmeticStep classTableCode
  let q := f^[3] s
  have hq : q = _ := classTable_initialize s hp hh
  have h32 : q.nr 32 = s.nr 32 := by simp [hq]
  have h33 : q.nr 33 = s.nr 33 := by simp [hq]
  have hclasses := classTable_classes q (by simp [hq]) (by simp [hq, hh]) (by simp [hq])
    (by simp [hq]) (by simp [hq]) (by simpa [hq] using hsep) (s.nr 33) (by omega)
  dsimp only at hclasses ⊢
  rw [h32] at hclasses
  obtain ⟨hpc, hlive, hk, hcount, hregs, _, _, hdir, hv, hrr, hnm, hrm⟩ := hclasses
  have he := classTable_exit _ hpc hlive (by rw [hk, hregs 33 (by decide) (by decide)
    (by decide) (by decide), h33])
  rw [Function.iterate_succ_apply', Nat.add_comm 3, Function.iterate_add_apply]
  rw [he]
  refine ⟨rfl, hlive, hcount, by simpa [hq] using hdir, by simpa [hq] using hv, ?_, ?_, ?_, ?_⟩
  · intro i h0 h1 h2 h3 h6
    exact (hregs i h0 h2 h3 h6).trans (by simp [hq,h0,h1,h2])
  · intro i hi
    exact (hrr i hi).trans (by rw [hq])
  · intro a hv hd
    refine (hnm a ?_ ?_).trans ?_
    · simpa [hq] using hv
    · simpa [hq] using hd
    · rw [hq]
  · intro a hv
    exact (hrm a (by simpa [hq] using hv)).trans (by rw [hq])

/-- Build the reverse index used by the store hook. Register 27 is the
table base, and register 25 is the output capacity. -/
def rowIndexCode : List ArithmeticInstruction :=
  [.natConst 0 0, .natConst 1 1, .natAdd 2 27 1,
   .natBranch 25 0 12 4, .natStore 2 0, .natAdd 2 2 1, .natStore 2 0,
   .natAdd 2 2 1, .natStore 2 0, .natAdd 2 2 1, .natAdd 0 0 1, .jump 3]

theorem rowIndex_step (s : ArithmeticState) (hp : s.pc = 3) (hh : s.halted = false)
    (h1 : s.nr 1 = 1) (hlt : s.nr 0 < s.nr 25) :
    (arithmeticStep rowIndexCode)^[9] s =
      {s with
        nr := Function.update (Function.update s.nr 2 (s.nr 2+3)) 0 (s.nr 0+1)
        nm := Function.update (Function.update (Function.update s.nm (s.nr 2) (s.nr 0))
          (s.nr 2+1) (s.nr 0)) (s.nr 2+2) (s.nr 0)} := by
  simp [Function.iterate_succ_apply', rowIndexCode, arithmeticStep, hp, hh, h1,
    not_le.mpr hlt, Nat.add_assoc]

theorem rowIndex_loop (s : ArithmeticState) (hp : s.pc = 3) (hh : s.halted = false)
    (h1 : s.nr 1 = 1) (hz : s.nr 0 = 0) (k : ℕ) (hk : k ≤ s.nr 25) :
    let u := (arithmeticStep rowIndexCode)^[9*k] s
    u.pc = 3 ∧ u.halted = false ∧ u.nr 0 = k ∧ u.nr 2 = s.nr 2+3*k ∧
    (∀ i, i ≠ 0 → i ≠ 2 → u.nr i = s.nr i) ∧ u.rm = s.rm ∧ u.rr = s.rr ∧
    (∀ i < k, ∀ j < 3, u.nm (s.nr 2+3*i+j) = i) ∧
    (∀ a, a < s.nr 2 ∨ s.nr 2+3*k ≤ a → u.nm a = s.nm a) := by
  induction k with
  | zero => simp [hp, hh, hz]
  | succ k ih =>
    obtain ⟨hpc, hl, h0, h2, hreg, hrm, hrr, hrows, hframe⟩ := ih (by omega)
    have step := rowIndex_step _ hpc hl ((hreg 1 (by decide) (by decide)).trans h1)
      (by rw [h0, hreg 25 (by decide) (by decide)]; omega)
    dsimp only
    rw [Nat.mul_succ, Nat.add_comm (9*k) 9, Function.iterate_add_apply, step]
    refine ⟨hpc, hl, ?_, ?_, ?_, hrm, hrr, ?_, ?_⟩
    · simp [h0]
    · simp [h2, Nat.mul_succ, Nat.add_assoc]
    · intro i hi0 hi2
      simpa [Function.update_of_ne, hi0, hi2] using hreg i hi0 hi2
    · intro i hi j hj
      simp only [h2, h0, Function.update_apply]
      by_cases heq : i = k
      · subst i
        interval_cases j <;> simp
      · have h := hrows i (by omega) j hj
        split_ifs <;> first | omega | exact h
    · intro a ha
      simp only [h2, h0, Function.update_apply]
      split_ifs <;> first | omega | exact hframe a (by omega)

/-- Build the packed row reverse index from entry to exit and preserve the
rest of the two memory banks. -/
theorem rowIndex_run (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false) :
    let m := s.nr 25
    let base := s.nr 27+1
    let u := (arithmeticStep rowIndexCode)^[4+9*m] s
    u.pc = 12 ∧ u.halted = false ∧ u.nr 0 = m ∧ u.nr 2 = base+3*m ∧
    (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → u.nr i = s.nr i) ∧ u.rm = s.rm ∧ u.rr = s.rr ∧
    (∀ i < m, ∀ j < 3, u.nm (base+3*i+j) = i) ∧
    (∀ a, a < base ∨ base+3*m ≤ a → u.nm a = s.nm a) := by
  let f := arithmeticStep rowIndexCode
  let p := f^[3] s
  have hs : p = {s with
      pc := 3
      nr := Function.update (Function.update (Function.update s.nr 0 0) 1 1) 2 (s.nr 27+1)} := by
    simp [p,f,rowIndexCode,arithmeticStep,Function.iterate_succ_apply',hp,hh]
  let q := f^[9*s.nr 25] p
  obtain ⟨hqPc,hqLive,hq0,hq2,hqNR,hqRM,hqRR,hqRows,hqFrame⟩ :=
    rowIndex_loop p (by rw [hs]) (by simp [hs,hh]) (by simp [hs]) (by simp [hs])
      (s.nr 25) (by simp [hs])
  have hq25 : q.nr 25 = s.nr 25 := (hqNR 25 (by decide) (by decide)).trans (by simp [hs])
  have hexit : f q = {q with pc := 12} := by
    have hpc' : q.pc = 3 := hqPc
    have hl' : q.halted = false := hqLive
    have hdone : q.nr 25 ≤ q.nr 0 := by rw [hq25,show q.nr 0 = _ from hq0]
    simp [f,rowIndexCode,arithmeticStep,hpc',hl',hdone]
  have hsplit : f^[4+9*s.nr 25] s = f q := by
    rw [show 4+9*s.nr 25 = 1+(9*s.nr 25+3) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply]
    rfl
  dsimp only
  rw [hsplit,hexit]
  refine ⟨rfl,hqLive,hq0,?_,?_,hqRM.trans (by rw [hs]),hqRR.trans (by rw [hs]),?_,?_⟩
  · exact hq2.trans (by simp [hs])
  · intro i h0 h1 h2
    exact (hqNR i h0 h2).trans (by simp [hs,h0,h1,h2])
  · have hp2 : p.nr 2 = s.nr 27+1 := by simp [hs]
    intro i hi j hj
    have h : q.nm (p.nr 2+3*i+j) = i := hqRows i hi j hj
    rwa [hp2] at h
  · have hp2 : p.nr 2 = s.nr 27+1 := by simp [hs]
    have hpMem : p.nm = s.nm := by rw [hs]
    intro a ha
    have h : q.nm a = p.nm a := hqFrame a (by rwa [hp2])
    rwa [hpMem] at h

end AdaptiveRefresh.Main.Reduction
end

/- ExactDeletionRAM.lean -/
section
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

/-- Registers 0 and 1 hold 0 and 1. Register 2 holds the dictionary base
and register 3 holds the legal deletion's edge identity. The dictionary
stores 1-based output positions. Read the entire last record before stores. -/
def exactDeleteKernel : List ArithmeticInstruction :=
  [ .natLoad 4 0,
    .natSub 5 4 1,
    .natAdd 6 2 3,
    .natLoad 7 6,
    .natSub 8 7 1,
    .natAdd 9 5 5,
    .natAdd 9 9 5,
    .natAdd 9 9 1,
    .natAdd 10 8 8,
    .natAdd 10 10 8,
    .natAdd 10 10 1,
    .natAdd 11 9 1,
    .natAdd 12 11 1,
    .natAdd 13 10 1,
    .natAdd 14 13 1,
    .natLoad 15 9,
    .natLoad 16 11,
    .natLoad 17 12,
    .natAdd 18 2 15,
    .natStore 10 15,
    .natStore 13 16,
    .natStore 14 17,
    .natStore 18 7,
    .natStore 0 5 ]

def exactOutputHead (i : ℕ) : ℕ := i + i + i + 1

theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

def exactDeleteRegisters (base id : ℕ) : ℕ → ℕ
  | 1 => 1
  | 2 => base
  | 3 => id
  | _ => 0

def exactDeleteMemory (nm : ℕ → ℕ) (base id : ℕ) : ℕ → ℕ :=
  let count := nm 0
  let pos := nm (base + id)
  let tail := exactOutputHead (count - 1)
  let hole := exactOutputHead (pos - 1)
  let movedId := nm tail
  Function.update
    (Function.update
      (Function.update
        (Function.update (Function.update nm hole movedId) (hole + 1) (nm (tail + 1)))
        (hole + 1 + 1) (nm (tail + 1 + 1)))
      (base + movedId) pos)
    0 (count - 1)

end AdaptiveRefresh.Main
end

/- ExactDeletionReadOutput.lean -/
section
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

theorem exactDeleteMemory_count (nm : ℕ → ℕ) (base id : ℕ) :
    exactDeleteMemory nm base id 0 = nm 0 - 1 := by
  simp [exactDeleteMemory]

theorem exactDeleteMemory_output_cells (nm : ℕ → ℕ) (base id j k field : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1)
    (hj : j < nm 0) (hk : k < nm 0 - 1) (hf : field < 3) :
    exactDeleteMemory nm base id (3*k + 1 + field) =
      nm (3 * (if k = j then nm 0 - 1 else k) + 1 + field) := by
  have hz : 3*k + 1 + field ≠ 0 := by omega
  have hsep (moved : ℕ) : 3*k + 1 + field ≠ base + moved := by omega
  have hd (moved : ℕ) : base + moved ≠ 3*k + 1 + field := (hsep moved).symm
  simp only [exactDeleteMemory, hpos, Nat.add_sub_cancel, exactOutputHead_eq,
    Function.update_apply, Ne.symm hz, if_false, hd]
  by_cases hkj : k = j
  · subst k
    have hfield : field = 0 ∨ field = 1 ∨ field = 2 := by omega
    rcases hfield with rfl | rfl | rfl <;> simp <;> omega
  · have h0 : 3*j + 1 ≠ 3*k + 1 + field := by omega
    have h1 : 3*j + 1 + 1 ≠ 3*k + 1 + field := by omega
    have h2 : 3*j + 1 + 1 + 1 ≠ 3*k + 1 + field := by omega
    simp [hkj, h0.symm, h1.symm, h2.symm, hsep]

theorem exactDeleteMemory_dictionary (nm : ℕ → ℕ) (base id j query : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1)
    (hj : j < nm 0) :
    exactDeleteMemory nm base id (base + query) =
      if query = nm (3 * (nm 0 - 1) + 1) then j + 1 else nm (base + query) := by
  have h0 : 3*j + 1 ≠ base + query := by omega
  have h1 : 3*j + 1 + 1 ≠ base + query := by omega
  have h2 : 3*j + 1 + 1 + 1 ≠ base + query := by omega
  have hz : 0 ≠ base + query := by omega
  have hb : base ≠ 0 := by omega
  simp [exactDeleteMemory, hpos, exactOutputHead_eq, Function.update_apply, h0.symm, h1.symm,
    h2.symm, hz.symm, hb]

end AdaptiveRefresh.Main
end

/- ExactDeletionPermutation.lean -/
section
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

private def swapDeleteIndex (len slot i : ℕ) : ℕ :=
  if i = slot then len - 1 else i

private theorem swapDeleteIndex_in_range {len slot i : ℕ} (h : slot < len) (hi : i < len - 1) :
    swapDeleteIndex len slot i < len ∧ swapDeleteIndex len slot i ≠ slot := by
  unfold swapDeleteIndex
  split <;> omega

private theorem swapDeleteIndex_injective {len slot i j : ℕ}
    (hi : i < len - 1) (hj : j < len - 1)
    (h : swapDeleteIndex len slot i = swapDeleteIndex len slot j) : i = j := by
  unfold swapDeleteIndex at h
  split at h <;> split at h <;> omega

private theorem swapDeleteIndex_surjective {len slot j : ℕ}
    (hslot : slot < len) (hj : j < len) (hne : j ≠ slot) :
    ∃ i < len - 1, swapDeleteIndex len slot i = j := by
  by_cases hj' : j = len - 1
  · exact ⟨slot, by omega, by simp [swapDeleteIndex, hj']⟩
  · exact ⟨j, by omega, by simp [swapDeleteIndex, hne]⟩

theorem swapDelete_perm_filter (pre post : Graph) (slot id : ℕ)
    (hslot : slot < pre.length) (hId : (pre[slot]?).map Edge.id = some id)
    (hnd : (pre.map Edge.id).Nodup)
    (hlen : post.length = pre.length - 1)
    (hslots : ∀ i < post.length, post[i]? = pre[swapDeleteIndex pre.length slot i]?) :
    post.Perm (pre.filter (fun e => e.id ≠ id)) := by
  classical
  have hpre := List.Nodup.of_map Edge.id hnd
  have hmatch (j : ℕ) (hj : j < pre.length) : pre[j].id = id ↔ j = slot := by
    have hh : pre[slot].id = id := by simpa [List.getElem?_eq_getElem hslot] using hId
    rw [← hh]
    have hj' : j < (pre.map Edge.id).length := by simpa using hj
    have hs' : slot < (pre.map Edge.id).length := by simpa using hslot
    have he := hnd.getElem_inj_iff (i := j) (j := slot) (hi := hj') (hj := hs')
    simpa only [List.getElem_map] using he
  have hpost : post.Nodup := by
    apply List.nodup_iff_getElem?_ne_getElem?.mpr
    intro a b hab hb h
    have ha : a < post.length := hab.trans hb
    rw [hlen] at ha hb
    have ha' := (swapDeleteIndex_in_range hslot ha).1
    have hb' := (swapDeleteIndex_in_range hslot hb).1
    rw [hslots a (by rwa [hlen]), hslots b (by rwa [hlen]),
        List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb', Option.some.injEq] at h
    exact (Nat.ne_of_lt hab) (swapDeleteIndex_injective ha hb (hpre.getElem_inj_iff.mp h))
  apply (List.perm_ext_iff_of_nodup hpost (hpre.filter _)).mpr
  intro e
  constructor
  · intro he
    obtain ⟨i, he'⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp he'
    rw [hslots i hi] at he'
    have hk := swapDeleteIndex_in_range hslot (by rwa [← hlen] : i < pre.length - 1)
    rw [List.getElem?_eq_getElem hk.1, Option.some.injEq] at he'
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · rw [← he']
      exact List.getElem_mem hk.1
    · exact decide_eq_true (fun h => hk.2 ((hmatch _ hk.1).mp (he' ▸ h)))
  · intro he
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨hj', hval⟩ := List.getElem?_eq_some_iff.mp hj
    have hne' : j ≠ slot := by
      intro heq
      have hh : e.id ≠ id := of_decide_eq_true hne
      apply hh
      rw [← hval]
      exact (hmatch j hj').mpr heq
    obtain ⟨i, hi, hsource⟩ := swapDeleteIndex_surjective hslot hj' hne'
    exact List.mem_iff_getElem?.mpr ⟨i, by rw [hslots i (by rwa [hlen]), hsource, hj]⟩

end AdaptiveRefresh.Main
end

/- weighted-reduction-packed.lean -/
section
set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Weighted deletion moves the last edge into the hole, copies its real
weight, and clears the deleted edge's dictionary entry. The dictionary uses
one-based indices and has a zero entry for each inactive identity. -/
def packedWeightedDelete : List ArithmeticInstruction :=
  exactDeleteKernel ++ [.realLoad 0 5, .realStore 8 0, .natConst 19 0, .natStore 6 19]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem packedWeightedDelete_correct (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id : ℕ) :
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    final.nm = Function.update (exactDeleteMemory nm base id) (base + id) 0 ∧
      final.rm = Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) ∧
      final.pc = 28 ∧ final.halted = false := by
  simp [Function.iterate_succ_apply', arithmeticStep, packedWeightedDelete, exactDeleteKernel,
    exactDeleteRegisters, exactDeleteMemory, exactOutputHead]

theorem packedWeightedDelete_readOutput (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id slot : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = slot + 1) (hslot : slot < nm 0) :
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).length = nm 0 - 1 ∧
      ∀ i < nm 0 - 1, (readOutput final)[i]? =
        (readOutput initial)[if i = slot then nm 0 - 1 else i]? := by
  let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
  let final := (arithmeticStep packedWeightedDelete)^[28] initial
  change (readOutput final).length = nm 0 - 1 ∧
    ∀ i < nm 0 - 1, (readOutput final)[i]? =
      (readOutput initial)[if i = slot then nm 0 - 1 else i]?
  have hn : final.nm = Function.update (exactDeleteMemory nm base id) (base + id) 0 :=
    (packedWeightedDelete_correct nm rm base id).1
  have hr : final.rm = Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) :=
    (packedWeightedDelete_correct nm rm base id).2.1
  have hLen : (Function.update (exactDeleteMemory nm base id) (base + id) 0) 0 =
      nm 0 - 1 := by
    rw [Function.update_of_ne (by omega), exactDeleteMemory_count]
  refine ⟨by simp [readOutput, hn, hLen], ?_⟩
  intro i hi
  let q := if i = slot then nm 0 - 1 else i
  have hq : q < nm 0 := by unfold q; split <;> omega
  change (readOutput final)[i]? = (readOutput initial)[q]?
  simp only [readOutput, hn, hr, hLen, initial, List.getElem?_map, List.getElem?_range,
    hi, hq, Option.map_some, Option.some.injEq]
  have hField (j : ℕ) (hj : j < 3) :
      Function.update (exactDeleteMemory nm base id) (base + id) 0 (3 * i + 1 + j) =
        nm (3 * q + 1 + j) := by
    rw [Function.update_of_ne (by omega)]
    exact exactDeleteMemory_output_cells nm base id slot i j hbase hpos hslot hi hj
  have h0 := hField 0 (by decide)
  have h1 := hField 1 (by decide)
  have h2 := hField 2 (by decide)
  simp only [Nat.add_zero] at h0
  rw [show 3*i+1+1 = 3*i+2 by omega, show 3*q+1+1 = 3*q+2 by omega] at h1
  rw [show 3*i+1+2 = 3*i+3 by omega, show 3*q+1+2 = 3*q+3 by omega] at h2
  have hw : Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) i = rm q := by
    by_cases heq : i = slot <;> simp [hpos, Function.update_apply, q, heq]
  rw [h0, h1, h2, hw]

set_option maxHeartbeats 700000 in
/-- Deleting a live edge consumes 28 charged steps and produces exactly the
remaining weighted edges, with their original weights. -/
theorem packedWeightedDelete_perm (s : ArithmeticState) (base id slot : ℕ)
    (hbase : 3 * s.nm 0 < base) (hpos : s.nm (base + id) = slot + 1)
    (hslot : slot < s.nm 0) (hId : ((readOutput s)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s).map Edge.id).Nodup) :
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).Perm ((readOutput s).filter fun e => e.id ≠ id) := by
  let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
  let final := (arithmeticStep packedWeightedDelete)^[28] initial
  change (readOutput final).Perm ((readOutput s).filter fun e => e.id ≠ id)
  have h : (readOutput final).length = s.nm 0 - 1 ∧
      ∀ i < s.nm 0 - 1, (readOutput final)[i]? =
        (readOutput s)[if i = slot then s.nm 0 - 1 else i]? :=
    packedWeightedDelete_readOutput s.nm s.rm base id slot hbase hpos hslot
  have hLen : (readOutput s).length = s.nm 0 := by simp [readOutput]
  refine swapDelete_perm_filter (readOutput s) (readOutput final) slot id
    (hLen.symm ▸ hslot) hId hnd (h.1.trans (congrArg (fun len => len - 1) hLen).symm) ?_
  intro i hi
  have hi' : i < s.nm 0 - 1 := h.1 ▸ hi
  change (readOutput final)[i]? =
    (readOutput s)[if i = slot then (readOutput s).length - 1 else i]?
  rw [hLen]
  exact h.2 i hi'

/-- Append one weighted edge and register its new position in the dictionary.
The caller has already fetched its fields and applied the bucket scale. -/
def packedWeightedInsert : List ArithmeticInstruction :=
  [.natLoad 4 0, .natAdd 5 4 4, .natAdd 5 5 4, .natAdd 5 5 1,
   .natAdd 6 2 3, .natAdd 7 4 1, .natAdd 10 5 1, .natAdd 11 10 1,
   .natStore 5 3, .natStore 10 8, .natStore 11 9, .realStore 4 0,
   .natStore 6 7, .natStore 0 7]

private def packedInsertState (s : ArithmeticState) (base : ℕ) (e : Edge) : ArithmeticState :=
  {nr := fun r => match r with
      | 1 => 1
      | 2 => base
      | 3 => e.id
      | 8 => e.u
      | 9 => e.v
      | _ => 0
   rr := fun _ => e.weight
   nm := s.nm
   rm := s.rm}

private def packedInsertNatural (nm : ℕ → ℕ) (base : ℕ) (e : Edge) : ℕ → ℕ :=
  let head := exactOutputHead (nm 0)
  let len := nm 0 + 1
  Function.update (Function.update
    (Function.update (Function.update (Function.update nm head e.id) (head + 1) e.u)
      (head + 1 + 1) e.v) (base + e.id) len) 0 len

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem packedWeightedInsert_correct (s : ArithmeticState) (base : ℕ) (e : Edge) :
    let final := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    final.nm = packedInsertNatural s.nm base e ∧
      final.rm = Function.update s.rm (s.nm 0) e.weight ∧
      final.pc = 14 ∧ final.halted = false := by
  simp [Function.iterate_succ_apply', arithmeticStep, packedWeightedInsert,
    packedInsertState, packedInsertNatural, exactOutputHead]

/-- Insertion takes 14 charged steps and leaves every previously live row
unchanged. The new edge, including its weight, occupies the next row. -/
theorem packedWeightedInsert_readOutput (s : ArithmeticState) (base : ℕ) (e : Edge)
    (hBase : 3 * (s.nm 0 + 1) < base) :
    let final := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    readOutput final = readOutput s ++ [e] := by
  let f := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
  change readOutput f = readOutput s ++ [e]
  have hn : f.nm = packedInsertNatural s.nm base e := (packedWeightedInsert_correct s base e).1
  have hr : f.rm = Function.update s.rm (s.nm 0) e.weight :=
    (packedWeightedInsert_correct s base e).2.1
  have hLen : f.nm 0 = s.nm 0 + 1 := by simp [hn, packedInsertNatural]
  have hPrev (i : ℕ) (hi : i < s.nm 0) (j : ℕ) (hj : j < 3) :
      f.nm (3 * i + 1 + j) = s.nm (3 * i + 1 + j) := by
    rw [hn]
    unfold packedInsertNatural
    rw [exactOutputHead_eq]
    repeat rw [Function.update_of_ne (by omega)]
  have hNew :
      f.nm (3 * s.nm 0 + 1) = e.id ∧ f.nm (3 * s.nm 0 + 2) = e.u ∧
        f.nm (3 * s.nm 0 + 3) = e.v := by
    have hDict (j : ℕ) (hj : j < 3) : 3 * s.nm 0 + 1 + j ≠ base + e.id := by omega
    simp only [hn, packedInsertNatural, exactOutputHead_eq,
      show 3 * s.nm 0 + 2 = 3 * s.nm 0 + 1 + 1 by omega,
      show 3 * s.nm 0 + 3 = 3 * s.nm 0 + 1 + 1 + 1 by omega]
    have h0 := hDict 0 (by decide)
    have h1 := hDict 1 (by decide)
    have h2 := hDict 2 (by decide)
    simp only [Nat.add_zero] at h0
    rw [show 3 * s.nm 0 + 1 + 2 = 3 * s.nm 0 + 1 + 1 + 1 by omega] at h2
    simp [h0, h1, h2]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < s.nm 0
  · rw [List.getElem?_append_left (by simpa [readOutput] using hi)]
    have hSmaller : i < s.nm 0 + 1 := by omega
    simp only [readOutput, hLen, List.getElem?_map, List.getElem?_range, hSmaller, hi,
      Option.map_some, Option.some.injEq]
    have hW : f.rm i = s.rm i := by rw [hr, Function.update_of_ne (by omega)]
    have h0 := hPrev i hi 0 (by decide)
    have h1 := hPrev i hi 1 (by decide)
    have h2 := hPrev i hi 2 (by decide)
    simp only [Nat.add_zero] at h0
    rw [show 3 * i + 1 + 1 = 3 * i + 2 by omega] at h1
    rw [show 3 * i + 1 + 2 = 3 * i + 3 by omega] at h2
    rw [h0, h1, h2, hW]
  · have hGe : (readOutput s).length ≤ i := by simp [readOutput]; omega
    rw [List.getElem?_append_right hGe]
    by_cases heq : i = s.nm 0
    · subst i
      obtain ⟨h0, h1, h2⟩ := hNew
      cases e
      simp [readOutput, hLen, h0, h1, h2, hr]
    · have hNone : ¬ i < s.nm 0 + 1 := by omega
      have hTail : i - s.nm 0 ≠ 0 := by omega
      simp [readOutput, hLen, hNone, hTail]

/-- The online wrapper may leave arbitrary values in scratch registers
between insertions. Only the argument registers enter the transition. -/
theorem packedInsert_liveState (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base : ℕ) (hb : s.nr 2 = base) (e : Edge)
    (hid : s.nr 3 = e.id) (hu : s.nr 8 = e.u) (hv : s.nr 9 = e.v) (hw : s.rr 0 = e.weight)
    (hcap : 3*(s.nm 0+1) < base) :
    let f := (arithmeticStep packedWeightedInsert)^[14] s
    f.pc = 14 ∧ f.halted = false ∧ readOutput f = readOutput s ++ [e] ∧
    (∀ id, f.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)) ∧
    (∀ i, i ≤ 3 ∨ 11 < i → f.nr i = s.nr i) ∧ f.rr = s.rr := by
  let f := (arithmeticStep packedWeightedInsert)^[14] s
  have hc : f.pc = 14 ∧ f.halted = false ∧ f.nm = packedInsertNatural s.nm base e ∧
      f.rm = Function.update s.rm (s.nm 0) e.weight ∧
      (∀ i, i ≤ 3 ∨ 11 < i → f.nr i = s.nr i) ∧ f.rr = s.rr := by
    simp [f, packedWeightedInsert, Function.iterate_succ_apply', arithmeticStep, hp, hh,
      hz, h1, hb, hid, hu, hv, hw, packedInsertNatural, exactOutputHead]
    intro i hi
    simp [Function.update_apply]
    split_ifs <;> omega
  obtain ⟨hpc, hlive, hn, hr, hregs, hreal⟩ := hc
  refine ⟨hpc, hlive, ?_, ?_, hregs, hreal⟩
  · let g := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    have hg := packedWeightedInsert_correct s base e
    change readOutput f = _
    calc
      readOutput f = readOutput g := by
        unfold readOutput
        rw [hn, hr, show g.nm = _ from hg.1, show g.rm = _ from hg.2.1]
      _ = _ := packedWeightedInsert_readOutput s base e hcap
  · intro id
    change f.nm _ = _
    rw [hn]
    simp only [packedInsertNatural, exactOutputHead_eq, Function.update_apply]
    split_ifs <;> first | rfl | omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The deletion kernel accepts the live register file used by the wrapper.
It resets the deleted ID and leaves the saved input cursors untouched. -/
theorem packedDelete_liveState (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base id : ℕ) (hb : s.nr 2 = base)
    (hid : s.nr 3 = id) :
    let f := (arithmeticStep packedWeightedDelete)^[28] s
    f.pc = 28 ∧ f.halted = false ∧
      f.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0 ∧
      f.rm = Function.update s.rm (s.nm (base+id)-1) (s.rm (s.nm 0-1)) ∧
      (∀ i, i ≤ 3 ∨ 19 < i → f.nr i = s.nr i) := by
  simp [packedWeightedDelete, exactDeleteKernel, Function.iterate_succ_apply',
    arithmeticStep, exactDeleteMemory, exactOutputHead, hp, hh, hz, h1, hb, hid]
  intro i hi
  simp only [
    Function.update_of_ne (show i ≠ 4 by omega),
    Function.update_of_ne (show i ≠ 5 by omega),
    Function.update_of_ne (show i ≠ 6 by omega),
    Function.update_of_ne (show i ≠ 7 by omega),
    Function.update_of_ne (show i ≠ 8 by omega),
    Function.update_of_ne (show i ≠ 9 by omega),
    Function.update_of_ne (show i ≠ 10 by omega),
    Function.update_of_ne (show i ≠ 11 by omega),
    Function.update_of_ne (show i ≠ 12 by omega),
    Function.update_of_ne (show i ≠ 13 by omega),
    Function.update_of_ne (show i ≠ 14 by omega),
    Function.update_of_ne (show i ≠ 15 by omega),
    Function.update_of_ne (show i ≠ 16 by omega),
    Function.update_of_ne (show i ≠ 17 by omega),
    Function.update_of_ne (show i ≠ 18 by omega),
    Function.update_of_ne (show i ≠ 19 by omega)]

end AdaptiveRefresh.Main.Reduction
end

/- ExactStorageOnlineProgram.lean -/
section
open VehicleRoutingSurvey.Routing MeasureTheory

namespace AdaptiveRefresh.Main

end AdaptiveRefresh.Main
end

/- ExactStorageInitBlocks.lean -/
section
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

def inputEdgeField (n m : ℕ) (G : Graph) (i field : ℕ) : ℕ :=
  ((initialNatInput n m G)[exactOutputHead i + 2 + field]?).getD 0

private theorem edge_field_cells (G : Graph) (i : ℕ) :
    let cells := G.flatMap (fun e => [e.id, e.u, e.v])
    cells[3*i]? = G[i]?.map Edge.id ∧
      cells[3*i+1]? = G[i]?.map Edge.u ∧
      cells[3*i+2]? = G[i]?.map Edge.v := by
  induction G generalizing i with
  | nil => simp
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h0 : 3*(i+1) = (3*i).succ.succ.succ := by omega
      have h1 : 3*(i+1)+1 = (3*i+1).succ.succ.succ := by omega
      have h2 : 3*(i+1)+2 = (3*i+2).succ.succ.succ := by omega
      simpa [h0,h1,h2] using ih i

theorem exactInputEdgeFields (n m : ℕ) (G : Graph) (i : Fin G.length) :
    inputEdgeField n m G i.val 0 = G[i].id ∧
    inputEdgeField n m G i.val 1 = G[i].u ∧
    inputEdgeField n m G i.val 2 = G[i].v := by
  obtain ⟨h0,h1,h2⟩ := edge_field_cells G i.val
  have ha₀ : exactOutputHead i.val + 2 + 0 = (3*i.val).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₁ : exactOutputHead i.val + 2 + 1 = (3*i.val+1).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₂ : exactOutputHead i.val + 2 + 2 = (3*i.val+2).succ.succ.succ := by simp [exactOutputHead_eq]
  simp [inputEdgeField, initialNatInput, ha₀, ha₁, ha₂, h0,h1,h2,
    List.getElem?_eq_getElem i.isLt]

end AdaptiveRefresh.Main
end

/- weighted-reduction-wrapper.lean -/
section
set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open scoped BigOperators
namespace AdaptiveRefresh.Main.Reduction

private def wrapperCoreAt (base : ℕ) (ops : List ArithmeticInstruction) : OnlineProgram :=
  ops.map fun op => .core (relocateBranch base op)

private def readUpdateFields : OnlineProgram :=
    [.core (.natConst 6 0), .updateNat 10 6, .core (.natConst 1 1), .updateNat 37 1,
     .core (.natBranch 10 6 5 39), .core (.natConst 7 2), .updateNat 38 7,
     .core (.natConst 7 3), .updateNat 39 7, .updateReal 0 6,
     .core (.realConst 3 0), .core (.realAdd 1 36 3), .core (.realAdd 2 40 3)]

/-- The environment has already validated the delivered update. All
insertions run the classifier before constructing the normalized message. -/
def weightUpdateAdapter : OnlineProgram :=
  readUpdateFields ++ wrapperCoreAt 13 findWeightBucketKernel ++ wrapperCoreAt 21 encodeLiftInsert ++
    [.core (.jump 45)] ++ wrapperCoreAt 39 encodeLiftDelete

def weightWrapperHooks : WrapperHooks :=
  ⟨mirrorAfterStore, weightUpdateAdapter⟩

/-- Convert the vertex count to a real for the polynomial interval. -/
def vertexBoundCode : List ArithmeticInstruction :=
  [.natConst 0 0, .natConst 1 1, .realConst 42 0, .realConst 43 1,
   .natBranch 32 0 8 5, .realAdd 42 42 43, .natAdd 0 0 1, .jump 4,
   .realConst 44 2, .realBranch 42 44 10 11, .realConst 42 2]

/-- Form nK using repeated addition; the RAM has no natural multiplication. -/
def liftedOrderCode : List ArithmeticInstruction :=
  [.natConst 42 0, .natConst 0 0, .natConst 1 1, .natBranch 33 0 7 4,
   .natAdd 42 42 32, .natAdd 0 0 1, .jump 3]

/-- Assign disjoint packed storage, reverse index, lookup tables, and all
four virtual I/O arrays before the unbounded child memory. -/
def wrapperLayoutCode : List ArithmeticInstruction :=
  [.natConst 1 1, .natConst 6 0, .natAdd 26 25 25, .natAdd 26 26 25,
   .natAdd 27 26 1, .natAdd 4 27 26, .natAdd 4 4 1, .natAdd 34 4 42,
   .natAdd 17 34 33, .natAdd 21 41 41, .natAdd 21 21 41, .natConst 7 3,
   .natAdd 21 21 7, .natAdd 18 17 21, .natAdd 22 41 1, .natAdd 19 18 22,
   .natConst 7 4, .natAdd 20 19 7, .natAdd 16 20 1,
   .natConst 23 0, .natConst 24 0]

private def inputHeader : OnlineProgram :=
  [.core (.natConst 6 0), .inputNat 32 6, .inputReal 41 6, .core (.natConst 1 1),
   .inputNat 25 1, .core (.natConst 7 2), .inputNat 41 7]

private def intervalFinishCode : List ArithmeticInstruction :=
  [.realConst 3 0, .realAdd 0 40 3, .realConst 43 1, .realDiv 40 43 40,
   .realConst 44 2, .realDiv 45 41 44, .realAdd 36 43 45, .realAdd 1 36 3,
   .realAdd 2 40 3, .realAdd 35 40 3]

private def intervalParameters (r : ℕ) : List ArithmeticInstruction :=
  [.realConst 40 1] ++ List.replicate r (.realMul 40 40 42) ++ intervalFinishCode

private def appendWrapperCore (leading : OnlineProgram) (ops : List ArithmeticInstruction) :
    OnlineProgram := leading ++ wrapperCoreAt leading.length ops

private def weightLayoutStages (r : ℕ) : List (List ArithmeticInstruction) :=
  [vertexBoundCode, intervalParameters r, findWeightBucketKernel, [.natAdd 33 0 1],
    liftedOrderCode, wrapperLayoutCode, rowIndexCode, classTableCode]

/-- Initialize the translated machine layout using only the mission's
charged instructions and the fixed exponent r, which is known at compile time. -/
def weightLayoutInit (r : ℕ) : OnlineProgram :=
  (weightLayoutStages r).foldl appendWrapperCore inputHeader

private def writeInputHeader : List ArithmeticInstruction :=
  [.natConst 1 1, .natConst 6 0, .natStore 17 42, .natAdd 46 17 1,
   .natStore 46 25, .natAdd 46 46 1, .natStore 46 41, .realStore 18 45,
   .natAdd 46 46 1, .natAdd 47 18 1, .natConst 48 3, .natConst 49 1, .natConst 50 0]

private def readInitialEdge : OnlineProgram :=
  [.inputNat 37 48, .core (.natAdd 48 48 1), .inputNat 38 48, .core (.natAdd 48 48 1),
   .inputNat 39 48, .core (.natAdd 48 48 1), .inputReal 0 49, .core (.natAdd 49 49 1),
   .core (.realConst 3 0), .core (.realAdd 1 36 3), .core (.realAdd 2 40 3)]

private def emitInitialEdge : List ArithmeticInstruction :=
  [.natAdd 3 34 0, .natLoad 3 3, .natAdd 7 3 38, .natAdd 8 3 39,
   .natStore 46 37, .natAdd 46 46 1, .natStore 46 7, .natAdd 46 46 1,
   .natStore 46 8, .natAdd 46 46 1, .realConst 6 1, .realStore 47 6,
   .natAdd 47 47 1, .natAdd 50 50 1]

/-- Scan each original edge once. The child receives its original ID,
two lifted endpoints, and weight one. Registers 46..50 hold scan cursors. -/
private def scanInitialEdges (start : ℕ) : OnlineProgram :=
  let endPC := start+1+readInitialEdge.length+findWeightBucketKernel.length+emitInitialEdge.length+1
  [.core (.natBranch 41 50 endPC (start+1))] ++ readInitialEdge ++
    wrapperCoreAt (start+1+readInitialEdge.length) findWeightBucketKernel ++ emitInitialEdge.map .core ++
    [.core (.jump start)]

def weightLiftInit (r : ℕ) : OnlineProgram :=
  let p := appendWrapperCore (weightLayoutInit r) writeInputHeader
  p ++ scanInitialEdges p.length

/-- Executable lifted-graph branch for the regime 0 < n ≤ m. -/
def weightLiftProgram (r : ℕ) (child : OnlineProgram) : OnlineProgram :=
  compileChildProgram (weightLiftInit r) weightWrapperHooks child

/-- Keep the entire weighted graph when it already fits the output budget.
Each update uses the ID-to-position dictionary and the packed weighted kernels. -/
def weightedExactProgram : OnlineProgram :=
  let setup : OnlineProgram :=
    [.core (.natConst 0 0), .core (.natConst 1 1), .inputNat 25 1, .core (.natConst 7 2),
     .inputNat 41 7, .core (.natAdd 2 25 25), .core (.natAdd 2 2 25), .core (.natAdd 2 2 1),
     .core (.natConst 48 3), .core (.natConst 49 1), .core (.natConst 50 0)]
  let copyEdge : OnlineProgram :=
    [.inputNat 3 48, .core (.natAdd 48 48 1), .inputNat 8 48, .core (.natAdd 48 48 1),
     .inputNat 9 48, .core (.natAdd 48 48 1), .inputReal 0 49, .core (.natAdd 49 49 1)] ++
    packedWeightedInsert.map .core ++ [.core (.natAdd 50 50 1), .core (.jump setup.length)]
  let yieldPC := setup.length+1+copyEdge.length
  let insertPC := yieldPC+4
  let insertFields : OnlineProgram :=
    [.core (.natConst 7 2), .updateNat 8 7, .core (.natConst 7 3), .updateNat 9 7, .updateReal 0 0]
  let insert := insertFields ++ packedWeightedInsert.map .core ++ [.core (.jump yieldPC)]
  setup ++ [.core (.natBranch 41 50 yieldPC (setup.length+1))] ++ copyEdge ++
    [.yield, .updateNat 10 0, .updateNat 3 1, .core (.natBranch 10 0 insertPC (insertPC+insert.length))] ++
    insert ++ packedWeightedDelete.map .core ++ [.core (.jump yieldPC)]

private def moveOnlineProgram (base : ℕ) (p : OnlineProgram) : OnlineProgram :=
  p.map fun op => match op with
    | .core (.natBranch x y a b) => .core (.natBranch x y (base+a) (base+b))
    | .core (.realBranch x y a b) => .core (.realBranch x y (base+a) (base+b))
    | .core (.jump t) => .core (.jump (base+t))
    | other => other

private def chooseWeightBranch : OnlineProgram :=
    [.core (.natConst 0 0), .inputNat 32 0, .core (.natConst 1 1), .inputNat 25 1,
     .core (.natBranch 32 0 6 5), .core (.natBranch 25 32 6 (6+weightedExactProgram.length))]

/-- Both regimes are handled by a single program uniform in n,m,ε. -/
def weightedReductionProgram (r : ℕ) (child : OnlineProgram) : OnlineProgram :=
  chooseWeightBranch ++ moveOnlineProgram 6 weightedExactProgram ++
    moveOnlineProgram (6+weightedExactProgram.length) (weightLiftProgram r child)

theorem weightedExactProgram_layout :
    weightedExactProgram.length = 89 ∧
    weightedExactProgram[11]? = some (.core (.natBranch 41 50 36 12)) ∧
    weightedExactProgram[36]? = some .yield ∧
    weightedExactProgram[39]? = some (.core (.natBranch 10 0 40 60)) ∧
    weightedExactProgram[88]? = some (.core (.jump 36)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem weightedReduction_dense_dispatch (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m) :
    let q := interaction (weightedReductionProgram r child) n m r T ε G false S ω 6
    q.machine.pc = 95 ∧ q.work = 6 ∧ q.done = false ∧ q.machine.halted = false ∧
    q.G = G ∧ q.outputs = [] ∧ q.history = ([],[],[]) ∧ q.message = ([],[]) ∧
    q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
    (∀ j, 64 ≤ j → q.machine.nr j = 0 ∧ q.machine.rr j = 0) := by
  have h0 : (weightedReductionProgram r child)[0]? = some (.core (.natConst 0 0)) := rfl
  have h1 : (weightedReductionProgram r child)[1]? = some (.inputNat 32 0) := rfl
  have h2 : (weightedReductionProgram r child)[2]? = some (.core (.natConst 1 1)) := rfl
  have h3 : (weightedReductionProgram r child)[3]? = some (.inputNat 25 1) := rfl
  have h4 : (weightedReductionProgram r child)[4]? = some (.core (.natBranch 32 0 6 5)) := rfl
  have h5 : (weightedReductionProgram r child)[5]? = some (.core (.natBranch 25 32 6 95)) := rfl
  have hn' : ¬n ≤ 0 := Nat.not_le_of_lt hn
  have hm' : ¬m ≤ n := Nat.not_le_of_lt hm
  dsimp only
  simp [interaction, Function.iterate_succ_apply', onlineStep, arithmeticStep,
    List.getElem?_map,initialNatInput,h0,h1,h2,h3,h4,h5,hn',hm']
  intro j hj
  simp only [Function.update_of_ne (by omega : j ≠ 25), Function.update_of_ne (by omega : j ≠ 1),
    Function.update_of_ne (by omega : j ≠ 32), Function.update_of_ne (by omega : j ≠ 0)]

theorem wrapperLayout_correct (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false) :
    let nK := s.nr 42
    let m := s.nr 25
    let K := s.nr 33
    let g := s.nr 41
    let q := (arithmeticStep wrapperLayoutCode)^[21] s
    q.pc = 21 ∧ q.halted = false ∧ q.nr 26 = 3*m ∧ q.nr 27 = 3*m+1 ∧
    q.nr 4 = 6*m+2 ∧ q.nr 34 = q.nr 4+nK ∧ q.nr 17 = q.nr 34+K ∧
    q.nr 21 = 3*g+3 ∧ q.nr 18 = q.nr 17+q.nr 21 ∧ q.nr 22 = g+1 ∧
    q.nr 19 = q.nr 18+q.nr 22 ∧ q.nr 20 = q.nr 19+4 ∧ q.nr 16 = q.nr 20+1 ∧
    q.nr 23 = 0 ∧ q.nr 24 = 0 ∧ q.nm = s.nm ∧ q.rm = s.rm ∧ q.rr = s.rr ∧
    q.nr 25 = m ∧ q.nr 32 = s.nr 32 ∧ q.nr 33 = K ∧ q.nr 41 = g ∧ q.nr 42 = nK ∧
    (∀ j, 64 ≤ j → q.nr j = s.nr j) := by
  simp [wrapperLayoutCode, arithmeticStep, Function.iterate_succ_apply', hp, hh]
  repeat' apply And.intro
  all_goals
    first
    | omega
    | intro j hj
      simp only [Function.update_of_ne (by omega : j ≠ 1), Function.update_of_ne (by omega : j ≠ 6),
        Function.update_of_ne (by omega : j ≠ 26), Function.update_of_ne (by omega : j ≠ 27),
        Function.update_of_ne (by omega : j ≠ 4), Function.update_of_ne (by omega : j ≠ 34),
        Function.update_of_ne (by omega : j ≠ 17), Function.update_of_ne (by omega : j ≠ 21),
        Function.update_of_ne (by omega : j ≠ 7), Function.update_of_ne (by omega : j ≠ 18),
        Function.update_of_ne (by omega : j ≠ 22), Function.update_of_ne (by omega : j ≠ 19),
        Function.update_of_ne (by omega : j ≠ 20), Function.update_of_ne (by omega : j ≠ 16),
        Function.update_of_ne (by omega : j ≠ 23), Function.update_of_ne (by omega : j ≠ 24)]

theorem liftedOrder_loop (s : ArithmeticState) (hp : s.pc = 3) (hh : s.halted = false)
    (hone : s.nr 1 = 1) (hz : s.nr 0 = 0) (h42 : s.nr 42 = 0) (k : ℕ) (hk : k ≤ s.nr 33) :
    let u := (arithmeticStep liftedOrderCode)^[4*k] s
    u.pc = 3 ∧ u.halted = false ∧ u.nr 0 = k ∧ u.nr 42 = k*s.nr 32 ∧
    (∀ i, i ≠ 0 → i ≠ 42 → u.nr i = s.nr i) ∧ u.rr = s.rr ∧ u.nm = s.nm ∧ u.rm = s.rm := by
  induction k with
  | zero => simp [hp, hh, hz, h42]
  | succ k ih =>
    obtain ⟨hpc, hl, h0, htotal, hr, hrr, hn, hm⟩ := ih (by omega)
    dsimp only
    rw [Nat.mul_succ, Nat.add_comm (4*k) 4, Function.iterate_add_apply]
    have hnot : ¬ s.nr 33 ≤ k := by omega
    let u := (arithmeticStep liftedOrderCode)^[4*k] s
    have step : (arithmeticStep liftedOrderCode)^[4] u =
        {u with nr := Function.update (Function.update u.nr 42 (u.nr 42+u.nr 32)) 0 (u.nr 0+1)} := by
      have hu : u.pc = 3 := hpc
      have hl' : u.halted = false := hl
      have hr1 : u.nr 1 = 1 := (hr 1 (by decide) (by decide)).trans hone
      have hc : ¬ u.nr 33 ≤ u.nr 0 := by rw [h0, hr 33 (by decide) (by decide)]; exact hnot
      simp [liftedOrderCode, arithmeticStep, Function.iterate_succ_apply', hu, hl', hr1, hc]
    rw [step]
    refine ⟨hpc, hl, ?_, ?_, ?_, hrr, hn, hm⟩
    · simp [u, h0]
    · simp only [Function.update_of_ne (by decide : (42 : ℕ) ≠ 0), Function.update_self]
      rw [htotal, hr 32 (by decide) (by decide), Nat.succ_mul]
    · intro i hi0 hi42
      simpa [Function.update_of_ne, hi0, hi42, u] using hr i hi0 hi42

theorem liftedOrder_correct (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false) :
    let u := (arithmeticStep liftedOrderCode)^[3+4*s.nr 33+1] s
    u.pc = 7 ∧ u.halted = false ∧ u.nr 42 = s.nr 33*s.nr 32 ∧
    (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 42 → u.nr i = s.nr i) ∧
    u.rr = s.rr ∧ u.nm = s.nm ∧ u.rm = s.rm := by
  let q := (arithmeticStep liftedOrderCode)^[3] s
  have hq : q = {s with
      pc := 3
      nr := Function.update (Function.update (Function.update s.nr 42 0) 0 0) 1 1} := by
    simp [q, liftedOrderCode, Function.iterate_succ_apply', arithmeticStep, hp, hh]
  have hq32 : q.nr 32 = s.nr 32 := by simp [hq]
  obtain ⟨hpc, hl, h0, htotal, hr, hrr, hn, hm⟩ := liftedOrder_loop q
    (by simp [hq]) (by simp [hq, hh]) (by simp [hq]) (by simp [hq]) (by simp [hq])
    (s.nr 33) (by simp [hq])
  let u := (arithmeticStep liftedOrderCode)^[4*s.nr 33] q
  have he : arithmeticStep liftedOrderCode u = {u with pc := 7} := by
    have hc : u.nr 33 ≤ u.nr 0 := by rw [h0, hr 33 (by decide) (by decide)]; simp [hq]
    have hu : u.pc = 3 := hpc
    have hv : u.halted = false := hl
    simp [arithmeticStep, liftedOrderCode, hu, hv, hc]
  dsimp only
  rw [Function.iterate_succ_apply', Nat.add_comm 3, Function.iterate_add_apply, he]
  refine ⟨rfl, hl, htotal.trans (by rw [hq32]), ?_, hrr.trans (by rw [hq]),
    hn.trans (by rw [hq]), hm.trans (by rw [hq])⟩
  intro i hi0 hi1 hi42
  exact (hr i hi0 hi42).trans (by simp [hq, Function.update_of_ne, hi0, hi1, hi42])

theorem vertexBound_loop (s : ArithmeticState) (hp : s.pc = 4) (hh : s.halted = false)
    (hone : s.nr 1 = 1) (hrealOne : s.rr 43 = 1) (k : ℕ)
    (hk : s.nr 0+k ≤ s.nr 32) :
    (arithmeticStep vertexBoundCode)^[4*k] s =
      {s with
        nr := Function.update s.nr 0 (s.nr 0+k)
        rr := Function.update s.rr 42 (s.rr 42+(k : ℝ))} := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Function.iterate_zero, id_eq, Nat.add_zero, Nat.cast_zero, add_zero]
    simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (4*k) 4, Function.iterate_add_apply, ih (by omega)]
    have hlt : ¬s.nr 32 ≤ s.nr 0+k := by omega
    simp [vertexBoundCode, arithmeticStep, Function.iterate_succ_apply', hp, hh,
      hone, hrealOne, hlt, Nat.cast_succ, add_assoc]

theorem vertexBound_correct (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false) :
    let n := s.nr 32
    let u := (arithmeticStep vertexBoundCode)^[4+4*n+(if (n : ℝ) ≤ 2 then 4 else 3)] s
    u.pc = 11 ∧ u.halted = false ∧ u.rr 42 = max 2 (n : ℝ) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → u.nr i = s.nr i) ∧
      (∀ i, i ≠ 42 → i ≠ 43 → i ≠ 44 → u.rr i = s.rr i) ∧ u.nm = s.nm ∧ u.rm = s.rm := by
  let f := arithmeticStep vertexBoundCode
  let a := f^[4] s
  have ha : a = {s with
      pc := 4
      nr := Function.update (Function.update s.nr 0 0) 1 1
      rr := Function.update (Function.update s.rr 42 0) 43 1} := by
    simp [a, f, vertexBoundCode, arithmeticStep, Function.iterate_succ_apply', hp, hh]
  have hb := vertexBound_loop a (by simp [ha]) (by simp [ha, hh]) (by simp [ha])
    (by simp [ha]) (s.nr 32) (by simp [ha])
  dsimp only
  rw [Nat.add_comm (4+4*s.nr 32) (if (s.nr 32 : ℝ) ≤ 2 then 4 else 3),
    Function.iterate_add_apply, Nat.add_comm 4 (4*s.nr 32),
    Function.iterate_add_apply (arithmeticStep vertexBoundCode) (4*s.nr 32) 4]
  change (f^[if (s.nr 32 : ℝ) ≤ 2 then 4 else 3] (f^[4*s.nr 32] a)).pc = 11 ∧ _
  rw [hb, ha]
  by_cases htwo : (s.nr 32 : ℝ) ≤ 2
  · simp [f, vertexBoundCode, arithmeticStep, Function.iterate_succ_apply', hh, htwo,
      Function.update_of_ne]
    constructor <;> intros <;> simp [Function.update_apply, *]
  · simp [f, vertexBoundCode, arithmeticStep, Function.iterate_succ_apply', hh, htwo,
      max_eq_right (le_of_not_ge htwo), Function.update_of_ne]
    constructor <;> intros <;> simp [Function.update_apply, *]

private theorem intervalPower_fetch (r k : ℕ) (hk : k < r) :
    (intervalParameters r)[1+k]? = some (.realMul 40 40 42) := by
  simp only [intervalParameters, List.cons_append, List.nil_append, Nat.add_comm 1 k,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using hk)]
  exact List.getElem?_replicate_of_lt hk

/-- The fixed exponent is implemented by r multiplication instructions in
the compiled initializer. -/
theorem intervalPower_correct (r k : ℕ) (hk : k ≤ r) (s : ArithmeticState)
    (hp : s.pc = 1) (hh : s.halted = false) (hone : s.rr 40 = 1) :
    (arithmeticStep (intervalParameters r))^[k] s =
      {s with
        pc := 1+k
        rr := Function.update s.rr 40 (s.rr 42^k)} := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, pow_zero]
    rw [← hp, ← hone]
    cases s
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hmul := intervalPower_fetch r k (by omega)
    simp [arithmeticStep, hh, hmul, pow_succ, Nat.add_assoc]

private theorem intervalFinish_correct (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false) :
    let u := (arithmeticStep intervalFinishCode)^[10] s
    u.pc = 10 ∧ u.halted = false ∧ u.nr = s.nr ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
    u.rr 0 = s.rr 40 ∧ u.rr 1 = 1+s.rr 41/2 ∧ u.rr 2 = (s.rr 40)⁻¹ ∧
    u.rr 35 = (s.rr 40)⁻¹ ∧ u.rr 36 = 1+s.rr 41/2 ∧ u.rr 40 = (s.rr 40)⁻¹ ∧
    u.rr 41 = s.rr 41 ∧ u.rr 45 = s.rr 41/2 ∧
    (∀ j, 64 ≤ j → u.rr j = s.rr j) := by
  simp [intervalFinishCode, arithmeticStep, Function.iterate_succ_apply', hp, hh, one_div]
  intro j hj
  simp only [Function.update_of_ne (by omega : j ≠ 3), Function.update_of_ne (by omega : j ≠ 0),
    Function.update_of_ne (by omega : j ≠ 43), Function.update_of_ne (by omega : j ≠ 40),
    Function.update_of_ne (by omega : j ≠ 44), Function.update_of_ne (by omega : j ≠ 45),
    Function.update_of_ne (by omega : j ≠ 36), Function.update_of_ne (by omega : j ≠ 1),
    Function.update_of_ne (by omega : j ≠ 2), Function.update_of_ne (by omega : j ≠ 35)]

theorem intervalParameters_correct (r : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false) :
    let u := (arithmeticStep (intervalParameters r))^[r+11] s
    let upper := s.rr 42^r
    u.pc = r+11 ∧ u.halted = false ∧ u.nr = s.nr ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
    u.rr 0 = upper ∧ u.rr 1 = 1+s.rr 41/2 ∧ u.rr 2 = upper⁻¹ ∧
    u.rr 35 = upper⁻¹ ∧ u.rr 36 = 1+s.rr 41/2 ∧ u.rr 40 = upper⁻¹ ∧
    u.rr 41 = s.rr 41 ∧ u.rr 45 = s.rr 41/2 ∧
    (∀ j, 64 ≤ j → u.rr j = s.rr j) := by
  let f := arithmeticStep (intervalParameters r)
  let a := f s
  have ha : a = {s with pc := 1, rr := Function.update s.rr 40 1} := by
    simp [a, f, intervalParameters, arithmeticStep, hp, hh]
  have hb := intervalPower_correct r r le_rfl a (by simp [ha]) (by simp [ha,hh]) (by simp [ha])
  let b := f^[r] a
  change b = {a with pc := 1+r, rr := Function.update a.rr 40 (a.rr 42^r)} at hb
  have hpc : b.pc = 1+r := congrArg ArithmeticState.pc hb
  have hhalt : b.halted = false := by simp [b, f, hb, ha, hh]
  let leading : List ArithmeticInstruction := [.realConst 40 1] ++ List.replicate r (.realMul 40 40 42)
  have hlen : leading.length = 1+r := by simp [leading, Nat.add_comm]
  have hprogram : leading ++ intervalFinishCode.map (relocateBranch leading.length) ++ [] =
      intervalParameters r := by
    simp [leading, intervalParameters, intervalFinishCode, relocateBranch, List.append_assoc]
  let localState := {b with pc := 0}
  let localResult := (arithmeticStep intervalFinishCode)^[10] localState
  obtain ⟨hcPc,hcHalt,hcNR,hcNM,hcRM,hcUpper,hcOne,hcTwo,hc35,hc36,hc40,hc41,hc45,hcFrame⟩ :=
    intervalFinish_correct localState rfl hhalt
  have hrun := relocateBranch_liveRun leading intervalFinishCode [] localState 10 hcHalt
  rw [hprogram] at hrun
  change f^[10] {b with pc := leading.length+0} = {localResult with pc := leading.length+localResult.pc} at hrun
  have hreset : {b with pc := leading.length+0} = b := by
    rw [Nat.add_zero, hlen, ← hpc]
  rw [hreset] at hrun
  have hsplit : f^[r+11] s = f^[10] b := by
    rw [show r+11 = 10+(r+1) by omega, Function.iterate_add_apply, Function.iterate_add_apply]
    rfl
  dsimp only
  change (f^[r+11] s).pc = _ ∧ _
  rw [hsplit, hrun]
  have hb40 : b.rr 40 = s.rr 42^r := by simp [b, f, hb, ha]
  have hb41 : b.rr 41 = s.rr 41 := by simp [b, f, hb, ha]
  refine ⟨?_,hcHalt,?_,?_,?_,hcUpper.trans hb40,?_, ?_, ?_, ?_, ?_,
    hc41.trans hb41,?_,?_⟩
  · change leading.length+localResult.pc = r+11
    rw [hlen, hcPc]
    omega
  · exact hcNR.trans (show b.nr = s.nr by rw [hb,ha])
  · exact hcNM.trans (show b.nm = s.nm by rw [hb,ha])
  · exact hcRM.trans (show b.rm = s.rm by rw [hb,ha])
  · exact hcOne.trans (by rw [show localState.rr 41 = _ from hb41])
  · exact hcTwo.trans (congrArg Inv.inv hb40)
  · exact hc35.trans (congrArg Inv.inv hb40)
  · exact hc36.trans (by rw [show localState.rr 41 = _ from hb41])
  · exact hc40.trans (congrArg Inv.inv hb40)
  · exact hc45.trans (congrArg (· / 2) hb41)
  · intro j hj
    refine (hcFrame j hj).trans ?_
    change b.rr j = s.rr j
    rw [hb,ha]
    simp only [Function.update_of_ne (by omega : j ≠ 40)]

theorem weightedReduction_dense_fetch (r : ℕ) (child : OnlineProgram) (i : ℕ) :
    (weightedReductionProgram r child)[95+i]? = (moveOnlineProgram 95 (weightLiftProgram r child))[i]? := by
  let front := chooseWeightBranch ++ moveOnlineProgram 6 weightedExactProgram
  have hlen : front.length = 95 := rfl
  have hfull : weightedReductionProgram r child = front ++ moveOnlineProgram 95 (weightLiftProgram r child) := by
    simp [weightedReductionProgram, front, List.append_assoc, weightedExactProgram_layout.1]
  rw [hfull, ← hlen, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Read the delivered insertion and prepare the classifier's arguments. -/
theorem weightUpdateAdapter_readInsert (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (e : Edge)
    (hp : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (hmsg : s.message = ([0,e.id,e.u,e.v],[e.weight])) :
    let u := (onlineStep weightUpdateAdapter n m b T ε G false S ω)^[13] s
    u.machine.pc = 13 ∧ u.work = s.work+13 ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 37 = e.id ∧ u.machine.nr 38 = e.u ∧ u.machine.nr 39 = e.v ∧
    u.machine.rr 0 = e.weight ∧ u.machine.rr 1 = s.machine.rr 36 ∧
    u.machine.rr 2 = s.machine.rr 40 ∧
    (∀ j, (j = 4 ∨ 10 < j) → j ≠ 37 → j ≠ 38 → j ≠ 39 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, 3 < j → u.machine.rr j = s.machine.rr j) ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  simp [weightUpdateAdapter, readUpdateFields, onlineStep, arithmeticStep, List.getElem?_map,
    Function.iterate_succ_apply', hp, hh, hd, hmsg]
  constructor
  · intro j hj h37 h38 h39
    simp only [Function.update_of_ne (by omega : j ≠ 7), Function.update_of_ne h37,
      Function.update_of_ne h38, Function.update_of_ne h39,
      Function.update_of_ne (by omega : j ≠ 6), Function.update_of_ne (by omega : j ≠ 10),
      Function.update_of_ne (by omega : j ≠ 1)]
  · intro j hj
    simp only [Function.update_of_ne (by omega : j ≠ 0), Function.update_of_ne (by omega : j ≠ 1),
      Function.update_of_ne (by omega : j ≠ 2), Function.update_of_ne (by omega : j ≠ 3)]

/-- The deletion tag jumps past classification and carries the original ID. -/
theorem weightUpdateAdapter_readDelete (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (id : ℕ)
    (hp : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (hmsg : s.message = ([1,id],[])) :
    let u := (onlineStep weightUpdateAdapter n m b T ε G false S ω)^[5] s
    u.machine.pc = 39 ∧ u.work = s.work+5 ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 37 = id ∧
    (∀ j, (j = 4 ∨ 10 < j) → j ≠ 37 → u.machine.nr j = s.machine.nr j) ∧ u.machine.rr = s.machine.rr ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  simp [weightUpdateAdapter, readUpdateFields, onlineStep, arithmeticStep, List.getElem?_map,
    Function.iterate_succ_apply', hp, hh, hd, hmsg]
  intro j hj h37
  simp only [Function.update_of_ne h37, Function.update_of_ne (by omega : j ≠ 6),
    Function.update_of_ne (by omega : j ≠ 10), Function.update_of_ne (by omega : j ≠ 1)]

theorem weightUpdateAdapter_delete (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (id : ℕ)
    (hp : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (hmsg : s.message = ([1,id],[])) :
    let u := (onlineStep weightUpdateAdapter n m b T ε G false S ω)^[11] s
    u.machine.pc = 45 ∧ u.work = s.work+11 ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 23 = 2 ∧ u.machine.nr 24 = 0 ∧
    u.machine.nm = Function.update (Function.update s.machine.nm (s.machine.nr 19) 1)
      (s.machine.nr 19+1) id ∧ u.machine.rm = s.machine.rm ∧
    (∀ j, (j = 4 ∨ 10 < j) → j ≠ 23 → j ≠ 24 → j ≠ 37 → u.machine.nr j = s.machine.nr j) ∧
    u.machine.rr = s.machine.rr ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
    u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep weightUpdateAdapter n m b T ε G false S ω
  let a := f^[5] s
  obtain ⟨haPc, haWork, haDone, haHalt, haID, haNR, haRR, haNM, haRM, haG, haOut, haHist, haMsg⟩ :=
    weightUpdateAdapter_readDelete n m b T ε G S ω s id hp hh hd hmsg
  let leading := weightUpdateAdapter.take 39
  have hlen : leading.length = 39 := rfl
  have hprog : embedCoreBlock leading encodeLiftDelete [] = weightUpdateAdapter := rfl
  let localState := {a with machine := {a.machine with pc := 0}}
  let localResult := (arithmeticStep encodeLiftDelete)^[6] localState.machine
  obtain ⟨hrPc, hrHalt, hr23, hr24, hrNM, hrRM, hrNR, hrRR⟩ :=
    encodeLiftDelete_correct localState.machine rfl haHalt
  have hrun := embedCoreBlock_liveRun leading encodeLiftDelete [] n m b T ε G false S ω
    localState 6 haDone hrHalt
  rw [hprog] at hrun
  change f^[6] {a with machine := {a.machine with pc := leading.length+0}} =
    {a with machine := {localResult with pc := leading.length+localResult.pc}, work := a.work+6} at hrun
  have heq : {a with machine := {a.machine with pc := leading.length+0}} = a := by
    rw [hlen, Nat.add_zero, ← show a.machine.pc = 39 from haPc]
  rw [heq] at hrun
  dsimp only
  rw [show 11 = 6+5 by decide, Function.iterate_add_apply]
  change (f^[6] a).machine.pc = _ ∧ _
  rw [hrun]
  refine ⟨?_,?_,haDone,hrHalt,hr23,hr24,?_,hrRM.trans haRM,?_,hrRR.trans haRR,
    haG,haOut,haHist,haMsg⟩
  · change leading.length+localResult.pc = 45
    rw [hlen, hrPc]
  · change a.work+6 = s.work+11
    have h : a.work = s.work+5 := haWork
    omega
  · have h19 : a.machine.nr 19 = s.machine.nr 19 := haNR 19 (by decide) (by decide)
    change localResult.nm = _
    exact hrNM.trans (by rw [show localState.machine.nm = _ from haNM,
      show localState.machine.nr 19 = _ from h19, show localState.machine.nr 37 = _ from haID])
  · intro j hj h23 h24 h37
    exact (hrNR j (by omega) h23 h24).trans (haNR j hj h37)

theorem weightUpdateAdapter_classify (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (k : ℕ)
    (hp : s.machine.pc = 13) (hh : s.machine.halted = false) (hd : s.done = false)
    (hlo : 0 < s.machine.rr 2) (ha : 1 < s.machine.rr 1)
    (hLower : s.machine.rr 2 * s.machine.rr 1^k ≤ s.machine.rr 0)
    (hUpper : s.machine.rr 0 < s.machine.rr 2 * s.machine.rr 1^(k+1)) :
    let u := (onlineStep weightUpdateAdapter n m b T ε G false S ω)^[5*k+5] s
    u.machine.pc = 21 ∧ u.work = s.work+(5*k+5) ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 0 = k ∧ u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 0 → j ≠ 1 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep weightUpdateAdapter n m b T ε G false S ω
  let leading := weightUpdateAdapter.take 13
  let trailing := weightUpdateAdapter.drop 21
  have hlen : leading.length = 13 := rfl
  have hprog : embedCoreBlock leading findWeightBucketKernel trailing = weightUpdateAdapter := rfl
  let localState := {s with machine := {s.machine with pc := 0}}
  let localResult := (arithmeticStep findWeightBucketKernel)^[5*k+5] localState.machine
  obtain ⟨hrPc, hrK, _, _, hrNM, hrRM, hrHalt, hrNR, hrRR⟩ :=
    findWeightBucketKernel_correct localState.machine k rfl hh hlo ha hLower hUpper
  have hrun := embedCoreBlock_liveRun leading findWeightBucketKernel trailing n m b T ε G false S ω
    localState (5*k+5) hd hrHalt
  rw [hprog] at hrun
  change f^[5*k+5] {s with machine := {s.machine with pc := leading.length+0}} =
    {s with
      machine := {localResult with pc := leading.length+localResult.pc}
      work := s.work+(5*k+5)} at hrun
  have heq : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    cases s
    congr 1
    rw [hlen, Nat.add_zero, ← hp]
  rw [heq] at hrun
  dsimp only
  rw [hrun]
  refine ⟨?_,rfl,hd,hrHalt,hrK,hrNM,hrRM,hrNR,hrRR,rfl,rfl,rfl,rfl⟩
  change leading.length+localResult.pc = 21
  rw [hlen,hrPc]

theorem weightUpdateAdapter_encode (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 21) (hh : s.machine.halted = false) (hd : s.done = false) :
    let base := s.machine.nr 19
    let off := s.machine.nm (s.machine.nr 34+s.machine.nr 0)
    let f := onlineStep weightUpdateAdapter n m b T ε G false S ω
    let u := f^[18] s
    u.machine.pc = 45 ∧ u.work = s.work+18 ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 23 = 4 ∧ u.machine.nr 24 = 1 ∧
    u.machine.nm = Function.update (Function.update (Function.update (Function.update s.machine.nm base 0)
      (base+1) (s.machine.nr 37)) (base+2) (off+s.machine.nr 38)) (base+3) (off+s.machine.nr 39) ∧
    u.machine.rm = Function.update s.machine.rm (s.machine.nr 20) 1 ∧
    (∀ j, (j = 4 ∨ 9 < j) → j ≠ 23 → j ≠ 24 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 6 → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep weightUpdateAdapter n m b T ε G false S ω
  let leading := weightUpdateAdapter.take 21
  let trailing := weightUpdateAdapter.drop 38
  have hlen : leading.length = 21 := rfl
  have hprog : embedCoreBlock leading encodeLiftInsert trailing = weightUpdateAdapter := rfl
  let localState := {s with machine := {s.machine with pc := 0}}
  let localResult := (arithmeticStep encodeLiftInsert)^[17] localState.machine
  obtain ⟨hrPc, hrHalt, hr23, hr24, hrNM, hrRM, hrNR, hrRR⟩ :=
    encodeLiftInsert_correct localState.machine rfl hh
  have hrun := embedCoreBlock_liveRun leading encodeLiftInsert trailing n m b T ε G false S ω
    localState 17 hd hrHalt
  rw [hprog] at hrun
  change f^[17] {s with machine := {s.machine with pc := leading.length+0}} =
    {s with machine := {localResult with pc := leading.length+localResult.pc}, work := s.work+17} at hrun
  have heq : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    cases s
    congr 1
    rw [hlen,Nat.add_zero,← hp]
  rw [heq] at hrun
  let q := {s with machine := {localResult with pc := leading.length+localResult.pc}, work := s.work+17}
  have hqPc : q.machine.pc = 38 := by
    change leading.length+localResult.pc = 38
    rw [hlen,hrPc]
  have hjump : weightUpdateAdapter[38]? = some (.core (.jump 45)) := rfl
  have hfinish : f q = {q with machine := {q.machine with pc := 45}, work := q.work+1} := by
    have hqHalt : q.machine.halted = false := hrHalt
    have hqDone : q.done = false := hd
    simp [f, onlineStep, arithmeticStep, List.getElem?_map, hqPc, hqHalt, hqDone, hjump]
  change let u := f^[18] s; u.machine.pc = _ ∧ _
  have hsplit : f^[18] s = f q :=
    (Function.iterate_add_apply f 1 17 s).trans (congrArg f hrun)
  rw [hsplit,hfinish]
  exact ⟨rfl,rfl,hd,hrHalt,hr23,hr24,hrNM,hrRM,hrNR,hrRR,rfl,rfl,rfl,rfl⟩

theorem weightUpdateAdapter_insert (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (e : Edge) (k : ℕ)
    (hp : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (hmsg : s.message = ([0,e.id,e.u,e.v],[e.weight]))
    (hlo : 0 < s.machine.rr 40) (ha : 1 < s.machine.rr 36)
    (hLower : s.machine.rr 40 * s.machine.rr 36^k ≤ e.weight)
    (hUpper : e.weight < s.machine.rr 40 * s.machine.rr 36^(k+1)) :
    let base := s.machine.nr 19
    let first := s.machine.nm (s.machine.nr 34+k)
    let f := onlineStep weightUpdateAdapter n m b T ε G false S ω
    let u := f^[36+5*k] s
    u.machine.pc = 45 ∧ u.work = s.work+(36+5*k) ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 23 = 4 ∧ u.machine.nr 24 = 1 ∧
    u.machine.nm = Function.update (Function.update (Function.update (Function.update s.machine.nm base 0)
      (base+1) e.id) (base+2) (first+e.u)) (base+3) (first+e.v) ∧
    u.machine.rm = Function.update s.machine.rm (s.machine.nr 20) 1 ∧
    (∀ j, (j = 4 ∨ 10 < j) → j ≠ 23 → j ≠ 24 → j ≠ 37 → j ≠ 38 → j ≠ 39 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, 6 < j → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep weightUpdateAdapter n m b T ε G false S ω
  let a := f^[13] s
  obtain ⟨haPc,haWork,haDone,haHalt,haID,haU,haV,haW,haRatio,haLower,haNR,haRR,
    haNM,haRM,haG,haOut,haHist,haMsg⟩ :=
    weightUpdateAdapter_readInsert n m b T ε G S ω s e hp hh hd hmsg
  have w0 : a.machine.rr 0 = e.weight := haW
  have w1 : a.machine.rr 1 = s.machine.rr 36 := haRatio
  have w2 : a.machine.rr 2 = s.machine.rr 40 := haLower
  let t := f^[5*k+5] a
  obtain ⟨htPc,htWork,htDone,htHalt,htK,htNM,htRM,htNR,htRR,htG,htOut,htHist,htMsg⟩ :=
    weightUpdateAdapter_classify n m b T ε G S ω a k haPc haHalt haDone
      (by rw [w2]; exact hlo) (by rw [w1]; exact ha)
      (by rw [w0,w1,w2]; exact hLower) (by rw [w0,w1,w2]; exact hUpper)
  have htSame j (hj : j = 4 ∨ 10 < j) (h37 : j ≠ 37) (h38 : j ≠ 38) (h39 : j ≠ 39) :
      t.machine.nr j = s.machine.nr j :=
    (htNR j (by omega) (by omega)).trans (haNR j hj h37 h38 h39)
  obtain ⟨huPc,huWork,huDone,huHalt,hu23,hu24,huNM,huRM,huNR,huRR,huG,huOut,huHist,huMsg⟩ :=
    weightUpdateAdapter_encode n m b T ε G S ω t htPc htHalt htDone
  have hsplit : f^[36+5*k] s = f^[18] t := by
    rw [show 36+5*k = 18+(5*k+5+13) by omega, Function.iterate_add_apply, Function.iterate_add_apply]
  dsimp only
  rw [hsplit]
  refine ⟨huPc,?_,huDone,huHalt,hu23,hu24,?_,?_,?_,?_,huG.trans (htG.trans haG),
    huOut.trans (htOut.trans haOut),huHist.trans (htHist.trans haHist),huMsg.trans (htMsg.trans haMsg)⟩
  · have hA : a.work = s.work+13 := haWork
    have hT : t.work = a.work+(5*k+5) := htWork
    exact huWork.trans (by omega)
  · have hm : t.machine.nm = s.machine.nm := htNM.trans haNM
    have h19 : t.machine.nr 19 = s.machine.nr 19 := htSame 19 (by decide) (by decide) (by decide) (by decide)
    have h34 : t.machine.nr 34 = s.machine.nr 34 := htSame 34 (by decide) (by decide) (by decide) (by decide)
    have h37 : t.machine.nr 37 = e.id := (htNR 37 (by decide) (by decide)).trans haID
    have h38 : t.machine.nr 38 = e.u := (htNR 38 (by decide) (by decide)).trans haU
    have h39 : t.machine.nr 39 = e.v := (htNR 39 (by decide) (by decide)).trans haV
    have h0 : t.machine.nr 0 = k := htK
    exact huNM.trans (by rw [hm,h19,h34,h37,h38,h39,h0])
  · have hm : t.machine.rm = s.machine.rm := htRM.trans haRM
    have h20 : t.machine.nr 20 = s.machine.nr 20 := htSame 20 (by decide) (by decide) (by decide) (by decide)
    exact huRM.trans (by rw [hm,h20])
  · intro j hj h23 h24 h37 h38 h39
    exact (huNR j (by omega) h23 h24).trans (htSame j hj h37 h38 h39)
  · intro j hj
    exact (huRR j (by omega)).trans ((htRR j (by omega) (by omega) (by omega)).trans (haRR j (by omega)))

private theorem moveOnlineProgram_eq (base : ℕ) (p : OnlineProgram) :
    moveOnlineProgram base p = p.map (relocateOnline base) := by
  unfold moveOnlineProgram
  apply List.map_congr_left
  intro op _
  cases op with
  | core ins => cases ins <;> rfl
  | _ => rfl

theorem weightedReduction_yield_fetch (r : ℕ) (child : OnlineProgram) {pc : ℕ}
    (h : child[pc]? = some .yield) :
    (weightedReductionProgram r child)[95+childEntry (weightLiftInit r).length weightWrapperHooks child pc]? =
      some .yield := by
  have hIn : 0 < childBlockWidth weightWrapperHooks .yield := by
    change 0 < (OnlineInstruction.yield :: _).length
    simp
  have hf := compileChildProgram_fetch (weightLiftInit r) weightWrapperHooks child (j := 0) h hIn
  have hLocal : (weightLiftProgram r child)[childEntry (weightLiftInit r).length weightWrapperHooks child pc]? =
      some .yield := by
    simpa only [weightLiftProgram,Nat.add_zero,compileChildOp,List.getElem?_cons_zero] using hf
  rw [weightedReduction_dense_fetch,moveOnlineProgram_eq,List.getElem?_map,hLocal]
  rfl

theorem weightedReduction_lifted_run (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (steps : ℕ)
    (hpc : ∀ i < steps, ((onlineStep (weightLiftProgram r child) n m r T ε G false S ω)^[i] s).machine.pc <
      (weightLiftProgram r child).length) :
    (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[steps] (relocateInteraction 95 s) =
      relocateInteraction 95 ((onlineStep (weightLiftProgram r child) n m r T ε G false S ω)^[steps] s) := by
  let preamble := chooseWeightBranch ++ moveOnlineProgram 6 weightedExactProgram
  have hLen : preamble.length = 95 := rfl
  have hBase : 6+weightedExactProgram.length = 95 := rfl
  have hFull : weightedReductionProgram r child =
      preamble ++ (weightLiftProgram r child).map (relocateOnline preamble.length) ++ [] := by
    rw [hLen,List.append_nil]
    simp only [weightedReductionProgram,hBase,preamble,moveOnlineProgram_eq,List.append_assoc]
  rw [hFull]
  simpa only [hLen] using relocateOnline_run preamble (weightLiftProgram r child) []
    n m r T ε G false S ω s steps hpc

private theorem wrapperCoreAt_move (outer inner : ℕ) (block : List ArithmeticInstruction) :
    (wrapperCoreAt inner block).map (relocateOnline outer) = wrapperCoreAt (outer+inner) block := by
  simp only [wrapperCoreAt, List.map_map]
  apply List.map_congr_left
  intro op _
  exact relocateOnline_add outer inner (.core op)

private theorem scanInitialEdges_move (outer inner : ℕ) :
    (scanInitialEdges inner).map (relocateOnline outer) = scanInitialEdges (outer+inner) := by
  have hRead : readInitialEdge.map (relocateOnline outer) = readInitialEdge := rfl
  have hEmit : (emitInitialEdge.map .core).map (relocateOnline outer) = emitInitialEdge.map .core := rfl
  simp only [scanInitialEdges, List.map_append, List.map_cons, List.map_nil, wrapperCoreAt_move,
    hRead, hEmit, relocateOnline, relocateBranch, Nat.add_assoc]

private theorem weightedReduction_scan_block (r : ℕ) (child : OnlineProgram) :
    ∃ leading trailing, leading.length = 95+(weightLayoutInit r).length+13 ∧
      leading ++ (scanInitialEdges 0).map (relocateOnline leading.length) ++ trailing =
        weightedReductionProgram r child := by
  let preamble := chooseWeightBranch ++ moveOnlineProgram 6 weightedExactProgram
  let layout := appendWrapperCore (weightLayoutInit r) writeInputHeader
  let leading := preamble ++ layout.map (relocateOnline 95)
  let trailing := (emitChildBlocks weightWrapperHooks
    (childEntry (weightLiftInit r).length weightWrapperHooks child) 0 child).map (relocateOnline 95)
  have hpLen : preamble.length = 95 := rfl
  have hlLen : layout.length = (weightLayoutInit r).length+13 := by
    simp only [layout, appendWrapperCore, List.length_append, wrapperCoreAt, List.length_map]
    rfl
  have hLead : leading.length = 95+layout.length := by
    simp only [leading, List.length_append, List.length_map, hpLen]
  refine ⟨leading, trailing, by rw [hLead, hlLen, Nat.add_assoc], ?_⟩
  have hFull : weightedReductionProgram r child =
      preamble ++ moveOnlineProgram 95 (weightLiftProgram r child) := by
    simp [weightedReductionProgram, preamble, List.append_assoc, weightedExactProgram_layout.1]
  rw [hFull, moveOnlineProgram_eq, hLead, scanInitialEdges_move, Nat.add_zero]
  simp only [weightLiftProgram, compileChildProgram, weightLiftInit, show
    appendWrapperCore (weightLayoutInit r) writeInputHeader = layout from rfl,
    List.map_append, scanInitialEdges_move, leading, trailing, List.append_assoc]

private theorem foldl_appendWrapperCore_prefix (stages : List (List ArithmeticInstruction))
    (prefixCode : OnlineProgram) :
    ∃ suffixCode, stages.foldl appendWrapperCore prefixCode = prefixCode ++ suffixCode := by
  induction stages generalizing prefixCode with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons block stages ih =>
    obtain ⟨suffixCode, hs⟩ := ih (appendWrapperCore prefixCode block)
    exact ⟨wrapperCoreAt prefixCode.length block ++ suffixCode,
      hs.trans (List.append_assoc _ _ _)⟩

private theorem weightedReduction_init_core_block (r : ℕ) (child : OnlineProgram)
    (prefixCode suffixCode : OnlineProgram) (block : List ArithmeticInstruction)
    (hinit : weightLiftInit r = appendWrapperCore prefixCode block ++ suffixCode) :
    ∃ leading trailing, leading.length = 95 + prefixCode.length ∧
      embedCoreBlock leading block trailing = weightedReductionProgram r child := by
  let preamble := chooseWeightBranch ++ moveOnlineProgram 6 weightedExactProgram
  let childCode := emitChildBlocks weightWrapperHooks
    (childEntry (weightLiftInit r).length weightWrapperHooks child) 0 child
  let leading := preamble ++ prefixCode.map (relocateOnline 95)
  let trailing := (suffixCode ++ childCode).map (relocateOnline 95)
  have hpLen : preamble.length = 95 := rfl
  have hLead : leading.length = 95 + prefixCode.length := by
    simp only [leading, List.length_append, List.length_map, hpLen]
  have hLift : weightLiftProgram r child =
      prefixCode ++ wrapperCoreAt prefixCode.length block ++ (suffixCode ++ childCode) := by
    change weightLiftInit r ++ childCode = _
    rw [hinit]
    simp only [appendWrapperCore, List.append_assoc]
  have hFull : weightedReductionProgram r child =
      preamble ++ moveOnlineProgram 95 (weightLiftProgram r child) := by
    simp [weightedReductionProgram, preamble, List.append_assoc, weightedExactProgram_layout.1]
  refine ⟨leading, trailing, hLead, ?_⟩
  have hBlock : (wrapperCoreAt prefixCode.length block).map (relocateOnline 95) =
      wrapperCoreAt leading.length block := by
    rw [wrapperCoreAt_move, hLead]
  rw [hFull, moveOnlineProgram_eq, hLift, List.map_append, List.map_append, hBlock]
  change leading ++ wrapperCoreAt leading.length block ++ trailing = _
  simp only [leading, trailing, List.append_assoc]

private theorem weightedReduction_layout_core_block (r : ℕ) (child : OnlineProgram)
    (earlier later : List (List ArithmeticInstruction)) (block : List ArithmeticInstruction)
    (hstages : weightLayoutStages r = earlier ++ block :: later) :
    ∃ leading trailing, leading.length = 95 + (earlier.foldl appendWrapperCore inputHeader).length ∧
      embedCoreBlock leading block trailing = weightedReductionProgram r child := by
  let prefixCode := earlier.foldl appendWrapperCore inputHeader
  obtain ⟨extra, hExtra⟩ := foldl_appendWrapperCore_prefix later (appendWrapperCore prefixCode block)
  have hLayout : weightLayoutInit r = appendWrapperCore prefixCode block ++ extra := by
    unfold weightLayoutInit
    rw [hstages, List.foldl_append]
    exact hExtra
  let endOfLayout := appendWrapperCore (weightLayoutInit r) writeInputHeader
  let suffixCode := extra ++ wrapperCoreAt (weightLayoutInit r).length writeInputHeader ++
    scanInitialEdges endOfLayout.length
  refine weightedReduction_init_core_block r child prefixCode suffixCode block ?_
  change endOfLayout ++ scanInitialEdges endOfLayout.length = _
  change (weightLayoutInit r ++ wrapperCoreAt (weightLayoutInit r).length writeInputHeader) ++
      scanInitialEdges endOfLayout.length = _
  rw [show ∀ (tail : OnlineProgram), (weightLayoutInit r ++ tail) =
      (appendWrapperCore prefixCode block ++ extra) ++ tail by intro tail; rw [hLayout]]
  simp only [suffixCode, List.append_assoc]

private theorem onlineCore_run (b n m T : ℕ) (program : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (leading trailing : OnlineProgram) (block : List ArithmeticInstruction)
    (hprog : embedCoreBlock leading block trailing = program)
    (s : InteractionState) (ticks : ℕ) (hp : s.machine.pc = leading.length)
    (hd : s.done = false)
    (hlive : ((arithmeticStep block)^[ticks] {s.machine with pc := 0}).halted = false) :
    let result := (arithmeticStep block)^[ticks] {s.machine with pc := 0}
    (onlineStep program n m b T ε G false S ω)^[ticks] s =
      {s with machine := {result with pc := leading.length + result.pc}, work := s.work + ticks} := by
  let localState := {s with machine := {s.machine with pc := 0}}
  have run := embedCoreBlock_liveRun leading block trailing n m b T ε G false S ω
    localState ticks hd hlive
  rw [hprog] at run
  change (onlineStep program n m b T ε G false S ω)^[ticks]
      (relocateInteraction leading.length localState) = _ at run
  have hstart : relocateInteraction leading.length localState = s := by
    change {s with machine := {s.machine with pc := leading.length + 0}} = s
    rw [Nat.add_zero, ← hp]
  rw [hstart] at run
  exact run

private def layoutStagePC (r index : ℕ) : ℕ :=
  95 + (((weightLayoutStages r).take index).foldl appendWrapperCore inputHeader).length

private theorem layoutStagePC_succ (r index : ℕ) (hindex : index < (weightLayoutStages r).length) :
    layoutStagePC r (index+1) = layoutStagePC r index + (weightLayoutStages r)[index].length := by
  unfold layoutStagePC
  rw [List.take_succ_eq_append_getElem hindex, List.foldl_append]
  simp [appendWrapperCore, wrapperCoreAt, Nat.add_assoc]

private theorem layoutStagePC_end (r : ℕ) :
    layoutStagePC r (weightLayoutStages r).length = 95+(weightLayoutInit r).length := by
  simp [layoutStagePC, weightLayoutInit]

private theorem layoutStagePC_two (r : ℕ) : layoutStagePC r 2 = 113+(r+11) := by
  have hindex : 1 < (weightLayoutStages r).length := by change 1 < 8; decide
  rw [layoutStagePC_succ r 1 hindex]
  change 113+(intervalParameters r).length = _
  simp [intervalParameters, intervalFinishCode, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem weightedReduction_layout_stage_run
    (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (index : ℕ) (hindex : index < (weightLayoutStages r).length)
    (s : InteractionState) (ticks : ℕ) (hp : s.machine.pc = layoutStagePC r index)
    (hd : s.done = false)
    (hlive :
      ((arithmeticStep (weightLayoutStages r)[index])^[ticks] {s.machine with pc := 0}).halted = false) :
    let result := (arithmeticStep (weightLayoutStages r)[index])^[ticks] {s.machine with pc := 0}
    (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[ticks] s =
      {s with
        machine := {result with pc := layoutStagePC r index + result.pc}
        work := s.work + ticks} := by
  let stages := weightLayoutStages r
  have hStages : stages = stages.take index ++ stages[index] :: stages.drop (index+1) := by
    conv_lhs => rw [← List.take_append_drop index stages]
    rw [List.drop_eq_getElem_cons hindex]
  obtain ⟨leading,trailing,hlen,hprog⟩ :=
    weightedReduction_layout_core_block r child (stages.take index) (stages.drop (index+1))
      stages[index] hStages
  change leading.length = layoutStagePC r index at hlen
  have run := onlineCore_run r n m T (weightedReductionProgram r child) ε G S ω leading trailing
    stages[index] hprog s ticks (hp.trans hlen.symm) hd hlive
  rw [hlen] at run
  exact run

/-- The compiled weighted program places every update adapter at the
successor of its corresponding translated child yield. -/
theorem weightedReduction_adapter_block (r : ℕ) (child : OnlineProgram)
    {pc : ℕ} (hy : child[pc]? = some .yield) :
    ∃ leading trailing : OnlineProgram,
      leading.length = 95 + childEntry (weightLiftInit r).length weightWrapperHooks child pc + 1 ∧
      weightedReductionProgram r child =
        leading ++ weightUpdateAdapter.map (relocateOnline leading.length) ++ trailing := by
  obtain ⟨head,tail,hlen,hprog⟩ :=
    compileChildProgram_yieldAdapter (weightLiftInit r) weightWrapperHooks child hy
  change weightLiftProgram r child = head ++ weightUpdateAdapter.map (relocateOnline head.length) ++ tail at hprog
  let preamble := chooseWeightBranch ++ moveOnlineProgram 6 weightedExactProgram
  let leading := preamble ++ head.map (relocateOnline 95)
  let trailing := tail.map (relocateOnline 95)
  have hpLen : preamble.length = 95 := rfl
  have hLead : leading.length = 95 + head.length := by
    simp only [leading, List.length_append, List.length_map, hpLen]
  refine ⟨leading,trailing,by rw [hLead,hlen,Nat.add_assoc],?_⟩
  have hfull : weightedReductionProgram r child = preamble ++ moveOnlineProgram 95 (weightLiftProgram r child) := by
    simp [weightedReductionProgram,preamble,List.append_assoc,weightedExactProgram_layout.1]
  rw [hfull, moveOnlineProgram_eq, hprog, hLead]
  simp [leading, trailing, List.append_assoc, List.map_map, Function.comp_def, relocateOnline_add]

theorem weightedReduction_adapter_run (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (steps : ℕ)
    {pc : ℕ} (hy : child[pc]? = some .yield)
    (hp : s.machine.pc = 95 + childEntry (weightLiftInit r).length weightWrapperHooks child pc + 1)
    (hd : ((onlineStep weightUpdateAdapter n m r T ε G false S ω)^[steps]
      {s with machine := {s.machine with pc := 0}}).done = false)
    (hh : ((onlineStep weightUpdateAdapter n m r T ε G false S ω)^[steps]
      {s with machine := {s.machine with pc := 0}}).machine.halted = false) :
    (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[steps] s =
      relocateInteraction s.machine.pc ((onlineStep weightUpdateAdapter n m r T ε G false S ω)^[steps]
        {s with machine := {s.machine with pc := 0}}) := by
  obtain ⟨leading,trailing,hlen,hprog⟩ := weightedReduction_adapter_block r child hy
  let localState := {s with machine := {s.machine with pc := 0}}
  have run := relocateOnline_activeRun leading weightUpdateAdapter trailing n m r T ε G false S ω
    localState steps hd hh
  rw [← hprog] at run
  have hsLen : leading.length = s.machine.pc := hlen.trans hp.symm
  rw [hsLen] at run
  have hstart : relocateInteraction s.machine.pc localState = s := by
    cases s
    rfl
  rwa [hstart] at run

private theorem weightYield_entry_next (r : ℕ) (child : OnlineProgram) {pc : ℕ}
    (hy : child[pc]? = some .yield) :
    95 + childEntry (weightLiftInit r).length weightWrapperHooks child pc+1+45 =
      95 + childEntry (weightLiftInit r).length weightWrapperHooks child (pc+1) := by
  rw [childEntry_succ _ _ _ hy]
  change 95 + childEntry (weightLiftInit r).length weightWrapperHooks child pc+1+45 =
      95 + (childEntry (weightLiftInit r).length weightWrapperHooks child pc+46)
  omega

/-- The full compiled deletion reaches the child's next instruction with
the translated message and exactly 11 wrapper instructions charged. -/
theorem weightedReduction_adapter_delete (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    {pc : ℕ} (hy : child[pc]? = some .yield)
    (hp : s.machine.pc = 95 + childEntry (weightLiftInit r).length weightWrapperHooks child pc+1)
    (hh : s.machine.halted = false) (hd : s.done = false)
    (id : ℕ) (hmsg : s.message = ([1,id],[])) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[11] s
    u.machine.pc = 95 + childEntry (weightLiftInit r).length weightWrapperHooks child (pc+1) ∧
    u.work = s.work+11 ∧ u.done = false ∧ u.machine.halted = false ∧
    VirtualUpdateBuffer u.machine ([1,id],[]) ∧
    u.machine.nm = Function.update (Function.update s.machine.nm (s.machine.nr 19) 1)
      (s.machine.nr 19+1) id ∧ u.machine.rm = s.machine.rm ∧
    (∀ j, (j = 4 ∨ 10 < j) → j ≠ 23 → j ≠ 24 → j ≠ 37 → u.machine.nr j = s.machine.nr j) ∧
    u.machine.rr = s.machine.rr ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
    u.history = s.history ∧ u.message = s.message ∧
    (s.machine.nr 19+1 < s.machine.nr 16 →
      virtualState u.machine (pc+1) = virtualState s.machine (pc+1)) := by
  let localState := {s with machine := {s.machine with pc := 0}}
  obtain ⟨hpc,hw,hDone,hHalt,h23,h24,hnm,hrm,hnr,hrr,hG,hOut,hHist,hMsg⟩ :=
    weightUpdateAdapter_delete n m r T ε G S ω localState id rfl hh hd hmsg
  have run := weightedReduction_adapter_run r n m T child ε G S ω s 11 hy hp hDone hHalt
  dsimp only
  rw [run]
  refine ⟨?_,hw,hDone,hHalt,?_,hnm,hrm,hnr,hrr,hG,hOut,hHist,hMsg,?_⟩
  · change s.machine.pc +
      ((onlineStep weightUpdateAdapter n m r T ε G false S ω)^[11] localState).machine.pc = _
    rw [hp,hpc]
    exact weightYield_entry_next r child hy
  · exact updateBuffer_delete s.machine _ id (hnr 19 (by decide) (by decide) (by decide) (by decide)) h23 h24 hnm
  · intro hN
    apply virtualState_deleteBuffer_frame (pc+1) id _ (hHalt.trans hh.symm) _ hrr hN hnm hrm
    · exact hnr 16 (by decide) (by decide) (by decide) (by decide)
    · intro j hj
      exact hnr j (by omega) (by omega) (by omega) (by omega)

theorem weightedReduction_adapter_insert (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    {pc : ℕ} (hy : child[pc]? = some .yield)
    (hp : s.machine.pc = 95 + childEntry (weightLiftInit r).length weightWrapperHooks child pc+1)
    (hh : s.machine.halted = false) (hd : s.done = false)
    (e : Edge) (k : ℕ) (hmsg : s.message = ([0,e.id,e.u,e.v],[e.weight]))
    (hlo : 0 < s.machine.rr 40) (ha : 1 < s.machine.rr 36)
    (hLower : s.machine.rr 40 * s.machine.rr 36^k ≤ e.weight)
    (hUpper : e.weight < s.machine.rr 40 * s.machine.rr 36^(k+1))
    (hdir : s.machine.nm (s.machine.nr 34+k) = n*k) :
    let base := s.machine.nr 19
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[36+5*k] s
    u.machine.pc = 95 + childEntry (weightLiftInit r).length weightWrapperHooks child (pc+1) ∧
    u.work = s.work+(36+5*k) ∧ u.done = false ∧ u.machine.halted = false ∧
    VirtualUpdateBuffer u.machine ([0,e.id,n*k+e.u,n*k+e.v],[1]) ∧
    u.machine.nm = Function.update (Function.update (Function.update (Function.update s.machine.nm base 0)
      (base+1) e.id) (base+2) (n*k+e.u)) (base+3) (n*k+e.v) ∧
    u.machine.rm = Function.update s.machine.rm (s.machine.nr 20) 1 ∧
    (∀ j, (j = 4 ∨ 10 < j) → j ≠ 23 → j ≠ 24 → j ≠ 37 → j ≠ 38 → j ≠ 39 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, 6 < j → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message ∧
    (s.machine.nr 19+3 < s.machine.nr 16 → s.machine.nr 20 < s.machine.nr 16 →
      virtualState u.machine (pc+1) = virtualState s.machine (pc+1)) := by
  let localState := {s with machine := {s.machine with pc := 0}}
  obtain ⟨hpc,hw,hDone,hHalt,h23,h24,hnm,hrm,hnr,hrr,hG,hOut,hHist,hMsg⟩ :=
    weightUpdateAdapter_insert n m r T ε G S ω localState e k rfl hh hd hmsg hlo ha hLower hUpper
  have run := weightedReduction_adapter_run r n m T child ε G S ω s (36+5*k) hy hp hDone hHalt
  have hn : ((onlineStep weightUpdateAdapter n m r T ε G false S ω)^[36+5*k] localState).machine.nm =
      Function.update (Function.update (Function.update (Function.update s.machine.nm (s.machine.nr 19) 0)
        (s.machine.nr 19+1) e.id) (s.machine.nr 19+2) (n*k+e.u)) (s.machine.nr 19+3) (n*k+e.v) := by
    have hdir' : localState.machine.nm (localState.machine.nr 34+k) = n*k := hdir
    rw [hnm,hdir']
  dsimp only
  rw [run]
  refine ⟨?_,hw,hDone,hHalt,?_,hn,hrm,hnr,hrr,hG,hOut,hHist,hMsg,?_⟩
  · change s.machine.pc +
      ((onlineStep weightUpdateAdapter n m r T ε G false S ω)^[36+5*k] localState).machine.pc = _
    rw [hp,hpc]
    exact weightYield_entry_next r child hy
  · exact updateBuffer_insert s.machine _ e.id (n*k+e.u) (n*k+e.v)
      (hnr 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hnr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h23 h24 hn hrm
  · intro hN hR
    apply virtualState_insertBuffer_frame (pc+1) e.id (n*k+e.u) (n*k+e.v)
      _ (hHalt.trans hh.symm) _ _ hN hR hn hrm
    · exact hnr 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · intro j hj
      exact hnr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro j hj
      exact hrr j (by omega)

theorem compiledUpdateRead_step (init : OnlineProgram) (hooks : WrapperHooks)
    (child : OnlineProgram) {pc : ℕ} (field : Bool) (dst address : ℕ)
    (hf : child[pc]? = some (if field then .updateReal dst address else .updateNat dst address))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (msg : EncodedUpdate) (hbuf : VirtualUpdateBuffer s.machine msg)
    (hp : s.machine.pc = childEntry init.length hooks child pc)
    (hh : s.machine.halted = false) (hd : s.done = false) :
    let i := s.machine.nr (childReg address)
    let cost := if i < s.machine.nr (if field then 24 else 23) then 4 else 2
    let u := (onlineStep (compileChildProgram init hooks child) n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = childEntry init.length hooks child (pc+1) ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then {q with rr := Function.update q.rr dst (msg.2[i]?.getD 0)}
      else {q with nr := Function.update q.nr dst (msg.1[i]?.getD 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j) := by
  cases field
  · have h := compiledVirtualRead_step init hooks child hf false 19 23 dst address
      (by intros; rfl) n m b T ε G dec S ω s hp hh hd
    simpa only [Bool.false_eq_true, if_false, updateBuffer_readNat hbuf] using h
  · have h := compiledVirtualRead_step init hooks child hf true 20 24 dst address
      (by intros; rfl) n m b T ε G dec S ω s hp hh hd
    simpa only [if_true, updateBuffer_readReal hbuf] using h

/-- Read the original input header before allocating tables or touching
any memory cells. -/
private theorem inputHeader_run (n m r T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false) :
    let u := (onlineStep inputHeader n m r T ε G false S ω)^[7] s
    u.machine.pc = 7 ∧ u.work = s.work+7 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 32 = n ∧ u.machine.nr 25 = m ∧ u.machine.nr 41 = G.length ∧ u.machine.rr 41 = ε ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    (∀ i, 64 ≤ i → u.machine.nr i = s.machine.nr i ∧ u.machine.rr i = s.machine.rr i) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  simp [inputHeader, onlineStep, arithmeticStep, Function.iterate_succ_apply', hp, hh, hd,
    initialNatInput, initialRealInput]
  intro i hi
  simp only [Function.update_of_ne (by omega : i ≠ 1), Function.update_of_ne (by omega : i ≠ 6),
    Function.update_of_ne (by omega : i ≠ 7), Function.update_of_ne (by omega : i ≠ 25),
    Function.update_of_ne (by omega : i ≠ 32), Function.update_of_ne (by omega : i ≠ 41), and_self]

theorem weightedReduction_denseHeader (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 95) (hh : s.machine.halted = false) (hd : s.done = false) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[7] s
    u.machine.pc = 102 ∧ u.work = s.work+7 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 32 = n ∧ u.machine.nr 25 = m ∧ u.machine.nr 41 = G.length ∧ u.machine.rr 41 = ε ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    (∀ i, 64 ≤ i → u.machine.nr i = s.machine.nr i ∧ u.machine.rr i = s.machine.rr i) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let P := weightedReductionProgram r child
  let leading := P.take 95
  let trailing := P.drop 102
  have hlen : leading.length = 95 := rfl
  have hprog : leading ++ inputHeader.map (relocateOnline leading.length) ++ trailing = P := rfl
  let localState := {s with machine := {s.machine with pc := 0}}
  obtain ⟨hpc,hw,hhalt,hdone,hn,hm,hg,hε,hnm,hrm,hregs,hG,hOut,hHist,hMsg⟩ :=
    inputHeader_run n m r T ε G S ω localState rfl hh hd
  have run := relocateOnline_activeRun leading inputHeader trailing n m r T ε G false S ω
    localState 7 hdone hhalt
  rw [hprog,hlen] at run
  have hstart : relocateInteraction 95 localState = s := by
    rw [← hp]
    cases s
    rfl
  rw [hstart] at run
  dsimp only
  rw [run]
  refine ⟨?_,hw,hhalt,hdone,hn,hm,hg,hε,hnm,hrm,hregs,hG,hOut,hHist,hMsg⟩
  change 95 + ((onlineStep inputHeader n m r T ε G false S ω)^[7] localState).machine.pc = 102
  rw [hpc]

theorem weightedReduction_vertexBound (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 102) (hh : s.machine.halted = false) (hd : s.done = false)
    (hn : s.machine.nr 32 = n) :
    let ticks := 4+4*n+(if (n : ℝ) ≤ 2 then 4 else 3)
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[ticks] s
    u.machine.pc = 113 ∧ u.work = s.work+ticks ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.rr 42 = max 2 (n : ℝ) ∧
    (∀ i, i ≠ 0 → i ≠ 1 → u.machine.nr i = s.machine.nr i) ∧
    (∀ i, i ≠ 42 → i ≠ 43 → i ≠ 44 → u.machine.rr i = s.machine.rr i) ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  obtain ⟨leading,trailing,hlen,hprog⟩ :=
    weightedReduction_layout_core_block r child []
      [intervalParameters r, findWeightBucketKernel, [.natAdd 33 0 1], liftedOrderCode,
        wrapperLayoutCode, rowIndexCode, classTableCode] vertexBoundCode rfl
  change leading.length = 102 at hlen
  let localState := {s with machine := {s.machine with pc := 0}}
  let ticks := 4+4*n+(if (n : ℝ) ≤ 2 then 4 else 3)
  let result := (arithmeticStep vertexBoundCode)^[ticks] localState.machine
  have hbound := vertexBound_correct localState.machine rfl hh
  have hn' : localState.machine.nr 32 = n := hn
  dsimp only at hbound
  rw [hn'] at hbound
  obtain ⟨hpc,hhalt,hvalue,hnr,hrr,hnm,hrm⟩ := hbound
  have run := onlineCore_run r n m T (weightedReductionProgram r child) ε G S ω leading trailing
    vertexBoundCode hprog s ticks (hp.trans hlen.symm) hd hhalt
  dsimp only
  rw [run]
  refine ⟨?_,rfl,hhalt,hd,hvalue,hnr,hrr,hnm,hrm,rfl,rfl,rfl,rfl⟩
  change leading.length+result.pc = 113
  rw [hlen,hpc]

theorem weightedReduction_intervalParameters (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 113) (hh : s.machine.halted = false) (hd : s.done = false) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[r+11] s
    let upper := s.machine.rr 42^r
    u.machine.pc = 113+(r+11) ∧ u.work = s.work+(r+11) ∧
    u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr = s.machine.nr ∧ u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    u.machine.rr 0 = upper ∧ u.machine.rr 1 = 1+s.machine.rr 41/2 ∧
    u.machine.rr 2 = upper⁻¹ ∧ u.machine.rr 35 = upper⁻¹ ∧
    u.machine.rr 36 = 1+s.machine.rr 41/2 ∧ u.machine.rr 40 = upper⁻¹ ∧
    u.machine.rr 41 = s.machine.rr 41 ∧ u.machine.rr 45 = s.machine.rr 41/2 ∧
    (∀ j, 64 ≤ j → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  obtain ⟨leading,trailing,hlen,hprog⟩ :=
    weightedReduction_layout_core_block r child [vertexBoundCode]
      [findWeightBucketKernel, [.natAdd 33 0 1], liftedOrderCode, wrapperLayoutCode,
        rowIndexCode, classTableCode] (intervalParameters r) rfl
  change leading.length = 113 at hlen
  obtain ⟨hpc,hhalt,hnr,hnm,hrm,h0,h1,h2,h35,h36,h40,h41,h45,hFrame⟩ :=
    intervalParameters_correct r {s.machine with pc := 0} rfl hh
  have run := onlineCore_run r n m T (weightedReductionProgram r child) ε G S ω leading trailing
    (intervalParameters r) hprog s (r+11) (hp.trans hlen.symm) hd hhalt
  dsimp only at run ⊢
  rw [run]
  refine ⟨?_,rfl,hhalt,hd,hnr,hnm,hrm,h0,h1,h2,h35,h36,h40,h41,h45,hFrame,rfl,rfl,rfl,rfl⟩
  change leading.length+_ = _
  rw [hlen,hpc]

private theorem weightedReduction_layout_classify (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (k : ℕ)
    (hp : s.machine.pc = layoutStagePC r 2) (hh : s.machine.halted = false) (hd : s.done = false)
    (hlo : 0 < s.machine.rr 2) (ha : 1 < s.machine.rr 1)
    (hLower : s.machine.rr 2 * s.machine.rr 1^k ≤ s.machine.rr 0)
    (hUpper : s.machine.rr 0 < s.machine.rr 2 * s.machine.rr 1^(k+1)) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[5*k+6] s
    u.machine.pc = layoutStagePC r 4 ∧ u.work = s.work+(5*k+6) ∧
    u.machine.halted = false ∧ u.done = false ∧ u.machine.nr 33 = k+1 ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 33 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  let a := f^[5*k+5] s
  let ar := (arithmeticStep findWeightBucketKernel)^[5*k+5] {s.machine with pc := 0}
  have i2 : 2 < (weightLayoutStages r).length := by change 2 < 8; decide
  have i3 : 3 < (weightLayoutStages r).length := by change 3 < 8; decide
  obtain ⟨apc,ak,aone,_,anm,arm,ahalt,anr,arr⟩ :=
    findWeightBucketKernel_correct {s.machine with pc := 0} k rfl hh hlo ha hLower hUpper
  have haRun : a =
      {s with machine := {ar with pc := layoutStagePC r 2+ar.pc}, work := s.work+(5*k+5)} :=
    weightedReduction_layout_stage_run r n m T child ε G S ω 2 i2 s (5*k+5) hp hd ahalt
  have haPC : a.machine.pc = layoutStagePC r 3 := by
    rw [haRun, layoutStagePC_succ r 2 i2]
    change layoutStagePC r 2+ar.pc = layoutStagePC r 2+8
    rw [apc]
  have haDone : a.done = false := by rw [haRun]; exact hd
  have haHalt : a.machine.halted = false := by rw [haRun]; exact ahalt
  let add := [ArithmeticInstruction.natAdd 33 0 1]
  have hadd : (arithmeticStep add) {a.machine with pc := 0} =
      {a.machine with pc := 1, nr := Function.update a.machine.nr 33 (k+1)} := by
    have hak : a.machine.nr 0 = k := by rw [haRun]; exact ak
    have hunit : a.machine.nr 1 = 1 := by rw [haRun]; exact aone
    simp [add, arithmeticStep, haHalt, hak, hunit]
  have hAddHalt :
      ((arithmeticStep (weightLayoutStages r)[3])^[1] {a.machine with pc := 0}).halted = false := by
    change ((arithmeticStep add) {a.machine with pc := 0}).halted = false
    rw [hadd]
    exact haHalt
  have endRun := weightedReduction_layout_stage_run r n m T child ε G S ω 3 i3 a 1
    haPC haDone hAddHalt
  let addResult := (arithmeticStep add) {a.machine with pc := 0}
  change f a =
    {a with
      machine := {addResult with pc := layoutStagePC r 3+addResult.pc}
      work := a.work+1} at endRun
  dsimp only [addResult] at endRun
  rw [hadd] at endRun
  dsimp only
  change (f^[5*k+6] s).machine.pc = _ ∧ _
  rw [show 5*k+6 = 1+(5*k+5) by omega, Function.iterate_add_apply, Function.iterate_one,
    show f^[5*k+5] s = a from rfl, endRun, haRun]
  refine ⟨?_,?_,ahalt,hd,?_,anm,arm,?_,arr,rfl,rfl,rfl,rfl⟩
  · exact (layoutStagePC_succ r 3 i3).symm
  · change s.work+(5*k+5)+1 = s.work+(1+(5*k+5))
    omega
  · change Function.update ar.nr 33 (k+1) 33 = k+1
    exact Function.update_self _ _ _
  · intro j hj0 hj1 hj33
    exact (Function.update_of_ne hj33 _ _).trans (anr j hj0 hj1)

set_option maxHeartbeats 800000 in
private theorem weightedReduction_dense_parameters
    (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (hn : 0 < n) (hm : n < m) (hε : 0 < ε) (k : ℕ)
    (hLower : (((max 2 (n : ℝ))^r)⁻¹) * (1+ε/2)^k ≤ (max 2 (n : ℝ))^r)
    (hUpper : (max 2 (n : ℝ))^r < (((max 2 (n : ℝ))^r)⁻¹) * (1+ε/2)^(k+1)) :
    ∃ ticks ≤ r+38+4*n+5*k,
      let u := interaction (weightedReductionProgram r child) n m r T ε G false S ω ticks
      let lower := (((max 2 (n : ℝ))^r)⁻¹)
      u.machine.pc = layoutStagePC r 4 ∧ u.work = ticks ∧
      u.machine.halted = false ∧ u.done = false ∧
      u.machine.nr 25 = m ∧ u.machine.nr 32 = n ∧ u.machine.nr 33 = k+1 ∧
      u.machine.nr 41 = G.length ∧
      u.machine.rr 35 = lower ∧ u.machine.rr 36 = 1+ε/2 ∧ u.machine.rr 40 = lower ∧
      u.machine.rr 45 = ε/2 ∧
      u.machine.nm = (fun _ => 0) ∧ u.machine.rm = (fun _ => 0) ∧
      (∀ j, 64 ≤ j → u.machine.nr j = 0 ∧ u.machine.rr j = 0) ∧
      u.G = G ∧ u.outputs = [] ∧ u.history = ([],[],[]) ∧ u.message = ([],[]) := by
  let P := weightedReductionProgram r child
  let f := onlineStep P n m r T ε G false S ω
  let initial : InteractionState := {G := G}
  have hA := weightedReduction_dense_dispatch r n m T child ε G S ω hn hm
  dsimp only at hA
  generalize ha : interaction (weightedReductionProgram r child) n m r T ε G false S ω 6 = a at hA
  change f^[6] initial = a at ha
  obtain ⟨apc,aw,ad,ah,aG,ao,ahist,amsg,anm,arm,aFrame⟩ := hA
  have hB := weightedReduction_denseHeader r n m T child ε G S ω a apc ah ad
  dsimp only at hB
  generalize hb : (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[7] a = b at hB
  change f^[7] a = b at hb
  obtain ⟨bpc,bw,bh,bd,b32,b25,b41,bε,bnm,brm,bFrame,bG,bo,bhist,bmsg⟩ := hB
  let vTicks := 4+4*n+(if (n : ℝ) ≤ 2 then 4 else 3)
  have hC := weightedReduction_vertexBound r n m T child ε G S ω b bpc bh bd b32
  dsimp only at hC
  generalize hc : (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[vTicks] b = c at hC
  change f^[vTicks] b = c at hc
  obtain ⟨cpc,cw,ch,cd,c42,cnr,crr,cnm,crm,cG,co,chist,cmsg⟩ := hC
  have hD := weightedReduction_intervalParameters r n m T child ε G S ω c cpc ch cd
  dsimp only at hD
  generalize hd : (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[r+11] c = d at hD
  change f^[r+11] c = d at hd
  obtain ⟨dpc,dw,dh,dd,dnr,dnm,drm,d0,d1,d2,d35,d36,d40,_,d45,dFrame,dG,dOut,dhist,dmsg⟩ := hD
  have cε : c.machine.rr 41 = ε := (crr 41 (by decide) (by decide) (by decide)).trans bε
  have d0' : d.machine.rr 0 = (max 2 (n : ℝ))^r := d0.trans (congrArg (·^r) c42)
  have d1' : d.machine.rr 1 = 1+ε/2 := d1.trans (congrArg (fun x : ℝ => 1+x/2) cε)
  have d2' : d.machine.rr 2 = (((max 2 (n : ℝ))^r)⁻¹) :=
    d2.trans (congrArg (fun x : ℝ => (x^r)⁻¹) c42)
  have dlo : 0 < d.machine.rr 2 := by rw [d2']; positivity
  have dratio : 1 < d.machine.rr 1 := by rw [d1']; linarith
  have hE := weightedReduction_layout_classify r n m T child ε G S ω d k
    (dpc.trans (layoutStagePC_two r).symm) dh dd dlo dratio
    (by rwa [d2',d1',d0']) (by rwa [d2',d1',d0'])
  dsimp only at hE
  generalize he : (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[5*k+6] d = e at hE
  change f^[5*k+6] d = e at he
  obtain ⟨epc,ew,eh,ed,e33,enm,erm,enr,err,eG,eo,ehist,emsg⟩ := hE
  let ticks := (5*k+6)+((r+11)+(vTicks+(7+6)))
  have hTicks : ticks ≤ r+38+4*n+5*k := by
    dsimp [ticks,vTicks]
    split <;> omega
  refine ⟨ticks,hTicks,?_⟩
  dsimp only
  have hRun : interaction (weightedReductionProgram r child) n m r T ε G false S ω ticks = e := by
    change f^[(5*k+6)+((r+11)+(vTicks+(7+6)))] initial = e
    rw [Function.iterate_add_apply f (5*k+6) ((r+11)+(vTicks+(7+6))),
      Function.iterate_add_apply f (r+11) (vTicks+(7+6)),
      Function.iterate_add_apply f vTicks (7+6),Function.iterate_add_apply f 7 6,
      ha,hb,hc,hd,he]
  rw [hRun]
  have natFrame (j : ℕ) (h0 : j ≠ 0) (h1 : j ≠ 1) (h33 : j ≠ 33) :
      e.machine.nr j = b.machine.nr j :=
    (enr j h0 h1 h33).trans ((congrFun dnr j).trans (cnr j h0 h1))
  have realFrame (j : ℕ) (h2 : j ≠ 2) (h3 : j ≠ 3) (h4 : j ≠ 4) :
      e.machine.rr j = d.machine.rr j := err j h2 h3 h4
  refine ⟨epc,?_,eh,ed,
    (natFrame 25 (by decide) (by decide) (by decide)).trans b25,
    (natFrame 32 (by decide) (by decide) (by decide)).trans b32,e33,
    (natFrame 41 (by decide) (by decide) (by decide)).trans b41,
    (realFrame 35 (by decide) (by decide) (by decide)).trans
      (d35.trans (congrArg (fun x : ℝ => (x^r)⁻¹) c42)),
    (realFrame 36 (by decide) (by decide) (by decide)).trans
      (d36.trans (congrArg (fun x : ℝ => 1+x/2) cε)),
    (realFrame 40 (by decide) (by decide) (by decide)).trans
      (d40.trans (congrArg (fun x : ℝ => (x^r)⁻¹) c42)),
    (realFrame 45 (by decide) (by decide) (by decide)).trans
      (d45.trans (congrArg (·/2) cε)),
    enm.trans (dnm.trans (cnm.trans (bnm.trans anm))),
    erm.trans (drm.trans (crm.trans (brm.trans arm))), ?_,
    eG.trans (dG.trans (cG.trans (bG.trans aG))),
    eo.trans (dOut.trans (co.trans (bo.trans ao))),
    ehist.trans (dhist.trans (chist.trans (bhist.trans ahist))),
    emsg.trans (dmsg.trans (cmsg.trans (bmsg.trans amsg)))⟩
  · change e.work = ticks
    rw [show e.work = d.work+(5*k+6) from ew,show d.work = c.work+(r+11) from dw,
      show c.work = b.work+vTicks from cw,show b.work = a.work+7 from bw,
      show a.work = 6 from aw]
    dsimp only [ticks]
    omega
  · intro j hj
    exact ⟨(natFrame j (by omega) (by omega) (by omega)).trans
        ((bFrame j hj).1.trans (aFrame j hj).1),
      (realFrame j (by omega) (by omega) (by omega)).trans
        ((dFrame j hj).trans ((crr j (by omega) (by omega) (by omega)).trans
          ((bFrame j hj).2.trans (aFrame j hj).2)))⟩

private theorem weightedReduction_layout_registers (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = layoutStagePC r 4) (hh : s.machine.halted = false) (hd : s.done = false) :
    let K := s.machine.nr 33
    let M := s.machine.nr 25
    let N := s.machine.nr 32
    let g := s.machine.nr 41
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[25+4*K] s
    u.machine.pc = layoutStagePC r 6 ∧ u.work = s.work+(25+4*K) ∧
    u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 26 = 3*M ∧ u.machine.nr 27 = 3*M+1 ∧
    u.machine.nr 4 = 6*M+2 ∧ u.machine.nr 34 = u.machine.nr 4+K*N ∧
    u.machine.nr 17 = u.machine.nr 34+K ∧
    u.machine.nr 21 = 3*g+3 ∧ u.machine.nr 18 = u.machine.nr 17+u.machine.nr 21 ∧
    u.machine.nr 22 = g+1 ∧ u.machine.nr 19 = u.machine.nr 18+u.machine.nr 22 ∧
    u.machine.nr 20 = u.machine.nr 19+4 ∧ u.machine.nr 16 = u.machine.nr 20+1 ∧
    u.machine.nr 23 = 0 ∧ u.machine.nr 24 = 0 ∧
    u.machine.nr 25 = M ∧ u.machine.nr 32 = N ∧ u.machine.nr 33 = K ∧
    u.machine.nr 41 = g ∧ u.machine.nr 42 = K*N ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.machine.rr = s.machine.rr ∧
    (∀ j, 64 ≤ j → u.machine.nr j = s.machine.nr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  let orderTicks := 3+4*s.machine.nr 33+1
  let a := f^[orderTicks] s
  let ar := (arithmeticStep liftedOrderCode)^[orderTicks] {s.machine with pc := 0}
  have i4 : 4 < (weightLayoutStages r).length := by change 4 < 8; decide
  have i5 : 5 < (weightLayoutStages r).length := by change 5 < 8; decide
  obtain ⟨apc,ahalt,a42,anr,arr,anm,arm⟩ := liftedOrder_correct {s.machine with pc := 0} rfl hh
  have hA : a = {s with machine := {ar with pc := layoutStagePC r 4+ar.pc}, work := s.work+orderTicks} :=
    weightedReduction_layout_stage_run r n m T child ε G S ω 4 i4 s orderTicks hp hd ahalt
  have hAPC : a.machine.pc = layoutStagePC r 5 := by
    rw [hA, layoutStagePC_succ r 4 i4]
    change layoutStagePC r 4+ar.pc = layoutStagePC r 4+7
    rw [apc]
  have hADone : a.done = false := by rw [hA]; exact hd
  have hAHalt : a.machine.halted = false := by rw [hA]; exact ahalt
  let layout := (arithmeticStep wrapperLayoutCode)^[21] {a.machine with pc := 0}
  obtain ⟨lpc,lhalt,l26,l27,l4,l34,l17,l21,l18,l22,l19,l20,l16,l23,l24,lnm,lrm,lrr,
    l25,l32,l33,l41,l42,lnr⟩ := wrapperLayout_correct {a.machine with pc := 0} rfl hAHalt
  have hLayout : f^[21] a =
      {a with machine := {layout with pc := layoutStagePC r 5+layout.pc}, work := a.work+21} :=
    weightedReduction_layout_stage_run r n m T child ε G S ω 5 i5 a 21 hAPC hADone lhalt
  have hTicks : 25+4*s.machine.nr 33 = 21+orderTicks := by dsimp [orderTicks]; omega
  have aWork : a.work = s.work+orderTicks := by rw [hA]
  have aNR : a.machine.nr = ar.nr := by rw [hA]
  have aNM : a.machine.nm = s.machine.nm := by rw [hA]; exact anm
  have aRM : a.machine.rm = s.machine.rm := by rw [hA]; exact arm
  have aRR : a.machine.rr = s.machine.rr := by rw [hA]; exact arr
  have aG : a.G = s.G := by rw [hA]
  have aOut : a.outputs = s.outputs := by rw [hA]
  have aHist : a.history = s.history := by rw [hA]
  have aMsg : a.message = s.message := by rw [hA]
  have aPreserved (j : ℕ) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hj42 : j ≠ 42) :
      a.machine.nr j = s.machine.nr j := (congrFun aNR j).trans (anr j hj0 hj1 hj42)
  have aTotal : a.machine.nr 42 = s.machine.nr 33*s.machine.nr 32 := (congrFun aNR 42).trans a42
  have aM := aPreserved 25 (by decide) (by decide) (by decide)
  have aN := aPreserved 32 (by decide) (by decide) (by decide)
  have aK := aPreserved 33 (by decide) (by decide) (by decide)
  have aLen := aPreserved 41 (by decide) (by decide) (by decide)
  dsimp only
  change (f^[25+4*s.machine.nr 33] s).machine.pc = _ ∧ _
  rw [hTicks, Function.iterate_add_apply, show f^[orderTicks] s = a from rfl, hLayout]
  refine ⟨?_,?_,lhalt,hADone,?_,?_,?_,?_,?_,?_,l18,?_,l19,l20,l16,l23,l24,
    l25.trans aM,l32.trans aN,l33.trans aK,l41.trans aLen,l42.trans aTotal,
    lnm.trans aNM,lrm.trans aRM,lrr.trans aRR,?_,aG,aOut,aHist,aMsg⟩
  · rw [layoutStagePC_succ r 5 i5]
    change layoutStagePC r 5+layout.pc = layoutStagePC r 5+21
    rw [lpc]
  · change a.work+21 = s.work+(21+orderTicks)
    rw [aWork]
    omega
  · exact l26.trans (congrArg (3*·) aM)
  · exact l27.trans (congrArg (fun M => 3*M+1) aM)
  · exact l4.trans (congrArg (fun M => 6*M+2) aM)
  · exact l34.trans (congrArg (layout.nr 4+·) aTotal)
  · exact l17.trans (congrArg (layout.nr 34+·) aK)
  · exact l21.trans (congrArg (fun g => 3*g+3) aLen)
  · exact l22.trans (congrArg (·+1) aLen)
  · intro j hj
    exact (lnr j hj).trans (aPreserved j (by omega) (by omega) (by omega))

private theorem weightedReduction_layout_tables (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = layoutStagePC r 6) (hh : s.machine.halted = false) (hd : s.done = false)
    (hRowEnd : s.machine.nr 27+1+3*s.machine.nr 25 ≤ s.machine.nr 4)
    (hClassEnd : s.machine.nr 4+s.machine.nr 33*s.machine.nr 32 ≤ s.machine.nr 34) :
    let K := s.machine.nr 33
    let M := s.machine.nr 25
    let N := s.machine.nr 32
    let work := (4+9*M)+(3+(4+7*N+4)*K+1)
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[work] s
    u.machine.pc = 95+(weightLayoutInit r).length ∧ u.work = s.work+work ∧
    u.machine.halted = false ∧ u.done = false ∧
    (∀ i < M, ∀ j < 3, u.machine.nm (s.machine.nr 27+1+3*i+j) = i) ∧
    (∀ k < K, u.machine.nm (s.machine.nr 34+k) = k*N) ∧
    (∀ k < K, ∀ j < N, u.machine.nm (s.machine.nr 4+k*N+j) = j ∧
      u.machine.rm (s.machine.nr 4+k*N+j) = s.machine.rr 35 * s.machine.rr 36^k) ∧
    (∀ a, (a < s.machine.nr 27+1 ∨ s.machine.nr 34+K ≤ a) → u.machine.nm a = s.machine.nm a) ∧
    (∀ a, (a < s.machine.nr 4 ∨ s.machine.nr 4+K*N ≤ a) → u.machine.rm a = s.machine.rm a) ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 6 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 35 → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  let rowTicks := 4+9*s.machine.nr 25
  let classTicks := 3+(4+7*s.machine.nr 32+4)*s.machine.nr 33+1
  let a := f^[rowTicks] s
  let ar := (arithmeticStep rowIndexCode)^[rowTicks] {s.machine with pc := 0}
  have i6 : 6 < (weightLayoutStages r).length := by change 6 < 8; decide
  have i7 : 7 < (weightLayoutStages r).length := by change 7 < 8; decide
  obtain ⟨apc,ahalt,_,_,anr,arm,arr,aRows,aNMFrame⟩ :=
    rowIndex_run {s.machine with pc := 0} rfl hh
  have hA : a = {s with machine := {ar with pc := layoutStagePC r 6+ar.pc}, work := s.work+rowTicks} :=
    weightedReduction_layout_stage_run r n m T child ε G S ω 6 i6 s rowTicks hp hd ahalt
  have aWork : a.work = s.work+rowTicks := by rw [hA]
  have aReady : a.machine.halted = false := by rw [hA]; exact ahalt
  have aDone : a.done = false := by rw [hA]; exact hd
  have aPC : a.machine.pc = layoutStagePC r 7 := by
    rw [hA,layoutStagePC_succ r 6 i6]
    change layoutStagePC r 6+ar.pc = layoutStagePC r 6+12
    rw [apc]
  have aNR : a.machine.nr = ar.nr := by rw [hA]
  have aRR : a.machine.rr = s.machine.rr := by rw [hA]; exact arr
  have aRM : a.machine.rm = s.machine.rm := by rw [hA]; exact arm
  have aNM : a.machine.nm = ar.nm := by rw [hA]
  have aPreserved (j : ℕ) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hj2 : j ≠ 2) :
      a.machine.nr j = s.machine.nr j := (congrFun aNR j).trans (anr j hj0 hj1 hj2)
  have a4 := aPreserved 4 (by decide) (by decide) (by decide)
  have a32 := aPreserved 32 (by decide) (by decide) (by decide)
  have a33 := aPreserved 33 (by decide) (by decide) (by decide)
  have a34 := aPreserved 34 (by decide) (by decide) (by decide)
  have aSep : a.machine.nr 4+a.machine.nr 33*a.machine.nr 32 ≤ a.machine.nr 34 := by
    rwa [a4,a32,a33,a34]
  let a0 := {a.machine with pc := 0}
  let cr := (arithmeticStep classTableCode)^[classTicks] a0
  have hClassTicks : 3+(4+7*a0.nr 32+4)*a0.nr 33+1 = classTicks := by
    change 3+(4+7*a.machine.nr 32+4)*a.machine.nr 33+1 = _
    rw [a32,a33]
  have hClass := classTable_run a0 rfl aReady aSep
  dsimp only at hClass
  rw [hClassTicks] at hClass
  obtain ⟨cpc,chalt,_,cDir,cClass,cnr,crr,cnm,crm⟩ := hClass
  have hC : f^[classTicks] a =
      {a with machine := {cr with pc := layoutStagePC r 7+cr.pc}, work := a.work+classTicks} :=
    weightedReduction_layout_stage_run r n m T child ε G S ω 7 i7 a classTicks aPC aDone chalt
  have hEnd : layoutStagePC r 7+17 = 95+(weightLayoutInit r).length :=
    (layoutStagePC_succ r 7 i7).symm.trans (layoutStagePC_end r)
  dsimp only
  change (f^[rowTicks+classTicks] s).machine.pc = _ ∧ _
  rw [Nat.add_comm rowTicks classTicks,Function.iterate_add_apply,show f^[rowTicks] s = a from rfl,hC]
  refine ⟨?_,?_,chalt,aDone,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change layoutStagePC r 7+cr.pc = _
    rw [cpc,hEnd]
  · change a.work+classTicks = s.work+(classTicks+rowTicks)
    rw [aWork]
    omega
  · intro i hi j hj
    let addr := s.machine.nr 27+1+3*i+j
    have hlow : addr < a.machine.nr 4 := by dsimp [addr]; rw [a4]; omega
    have hlow' : addr < a.machine.nr 34 := by
      rw [a4] at hlow
      rw [a34]
      omega
    exact (cnm addr (Or.inl hlow) (Or.inl hlow')).trans
      ((congrFun aNM addr).trans (aRows i hi j hj))
  · intro k hk
    have hk' : k < a.machine.nr 33 := by rwa [a33]
    simpa only [a0,a34,a32] using cDir k hk'
  · intro k hk j hj
    have hk' : k < a.machine.nr 33 := by rwa [a33]
    have hj' : j < a.machine.nr 32 := by rwa [a32]
    have h := cClass k hk' j hj'
    change cr.nm (a.machine.nr 4+k*a.machine.nr 32+j) = j ∧
      cr.rm (a.machine.nr 4+k*a.machine.nr 32+j) = a.machine.rr 35 * a.machine.rr 36^k at h
    simpa only [a4,a32,aRR] using h
  · intro addr haddr
    have haRow : addr < s.machine.nr 27+1 ∨ s.machine.nr 27+1+3*s.machine.nr 25 ≤ addr := by
      omega
    have haClass : addr < a.machine.nr 4 ∨ a.machine.nr 4+a.machine.nr 33*a.machine.nr 32 ≤ addr := by
      rw [a4,a32,a33]
      omega
    have haDir : addr < a.machine.nr 34 ∨ a.machine.nr 34+a.machine.nr 33 ≤ addr := by
      rw [a33,a34]
      omega
    exact (cnm addr haClass haDir).trans ((congrFun aNM addr).trans (aNMFrame addr haRow))
  · intro addr haddr
    have haClass : addr < a.machine.nr 4 ∨ a.machine.nr 4+a.machine.nr 33*a.machine.nr 32 ≤ addr := by
      rwa [a4,a32,a33]
    exact (crm addr haClass).trans (congrFun aRM addr)
  · intro j hj0 hj1 hj2 hj3 hj6
    exact (cnr j hj0 hj1 hj2 hj3 hj6).trans (aPreserved j hj0 hj1 hj2)
  · intro j hj
    exact (crr j hj).trans (congrFun aRR j)
  all_goals rw [hA]

/-- Fill the virtual child's input header and position both scan cursors
at their first edge record. -/
theorem writeInputHeader_correct (s : ArithmeticState) (hp : s.pc = 0)
    (hh : s.halted = false) :
    let u := (arithmeticStep writeInputHeader)^[13] s
    u.pc = 13 ∧ u.halted = false ∧ u.nr 46 = s.nr 17+3 ∧ u.nr 47 = s.nr 18+1 ∧
    u.nr 48 = 3 ∧ u.nr 49 = 1 ∧ u.nr 50 = 0 ∧ u.nr 1 = 1 ∧
    u.nm = Function.update (Function.update (Function.update s.nm (s.nr 17) (s.nr 42))
      (s.nr 17+1) (s.nr 25)) (s.nr 17+2) (s.nr 41) ∧
    u.rm = Function.update s.rm (s.nr 18) (s.rr 45) ∧ u.rr = s.rr ∧
    (∀ i, i ≠ 1 → i ≠ 6 → (i < 46 ∨ 50 < i) → u.nr i = s.nr i) := by
  simp [writeInputHeader, arithmeticStep, Function.iterate_succ_apply', hp, hh, Nat.add_assoc]
  intro i h1 h6 hi
  simp only [Function.update_of_ne h1, Function.update_of_ne h6,
    Function.update_of_ne (by omega : i ≠ 46), Function.update_of_ne (by omega : i ≠ 47),
    Function.update_of_ne (by omega : i ≠ 48), Function.update_of_ne (by omega : i ≠ 49),
    Function.update_of_ne (by omega : i ≠ 50)]

theorem weightedReduction_writeInputHeader (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 95+(weightLayoutInit r).length)
    (hh : s.machine.halted = false) (hd : s.done = false) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[13] s
    u.machine.pc = 95+(weightLayoutInit r).length+13 ∧ u.work = s.work+13 ∧
    u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 46 = s.machine.nr 17+3 ∧ u.machine.nr 47 = s.machine.nr 18+1 ∧
    u.machine.nr 48 = 3 ∧ u.machine.nr 49 = 1 ∧ u.machine.nr 50 = 0 ∧ u.machine.nr 1 = 1 ∧
    u.machine.nm =
      Function.update (Function.update (Function.update s.machine.nm (s.machine.nr 17) (s.machine.nr 42))
        (s.machine.nr 17+1) (s.machine.nr 25)) (s.machine.nr 17+2) (s.machine.nr 41) ∧
    u.machine.rm = Function.update s.machine.rm (s.machine.nr 18) (s.machine.rr 45) ∧
    u.machine.rr = s.machine.rr ∧
    (∀ i, i ≠ 1 → i ≠ 6 → (i < 46 ∨ 50 < i) → u.machine.nr i = s.machine.nr i) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  obtain ⟨leading,trailing,hlen,hprog⟩ := weightedReduction_init_core_block r child
    (weightLayoutInit r) (scanInitialEdges (appendWrapperCore (weightLayoutInit r) writeInputHeader).length)
    writeInputHeader rfl
  obtain ⟨hpc,hhalt,h46,h47,h48,h49,h50,h1,hnm,hrm,hrr,hnr⟩ :=
    writeInputHeader_correct {s.machine with pc := 0} rfl hh
  have run := onlineCore_run r n m T (weightedReductionProgram r child) ε G S ω leading trailing
    writeInputHeader hprog s 13 (hp.trans hlen.symm) hd hhalt
  dsimp only at run ⊢
  rw [run]
  refine ⟨?_,rfl,hhalt,hd,h46,h47,h48,h49,h50,h1,hnm,hrm,hrr,hnr,rfl,rfl,rfl,rfl⟩
  change leading.length+_ = _
  rw [hlen,hpc]

private theorem emitInitialEdge_correct (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false) (hone : s.nr 1 = 1) :
    let u := (arithmeticStep emitInitialEdge)^[14] s
    let shift := s.nm (s.nr 34+s.nr 0)
    u.pc = 14 ∧ u.halted = false ∧
    u.nr 46 = s.nr 46+3 ∧ u.nr 47 = s.nr 47+1 ∧ u.nr 50 = s.nr 50+1 ∧
    u.nm = Function.update (Function.update (Function.update s.nm (s.nr 46) (s.nr 37))
      (s.nr 46+1) (shift+s.nr 38)) (s.nr 46+2) (shift+s.nr 39) ∧
    u.rm = Function.update s.rm (s.nr 47) 1 ∧
    (∀ i, i ≠ 3 → i ≠ 7 → i ≠ 8 → i ≠ 46 → i ≠ 47 → i ≠ 50 → u.nr i = s.nr i) ∧
    (∀ i, i ≠ 6 → u.rr i = s.rr i) := by
  simp [emitInitialEdge, arithmeticStep, Function.iterate_succ_apply', hp, hh, hone, Nat.add_assoc]
  constructor
  · intro i h3 h7 h8 h46 h47 h50
    simp only [Function.update_of_ne h3, Function.update_of_ne h7, Function.update_of_ne h8,
      Function.update_of_ne h46, Function.update_of_ne h47, Function.update_of_ne h50]
  · intro i hi
    simp only [Function.update_of_ne hi]

/-- The two branches read the same packed initial graph representation. -/
theorem weighted_input_fields (n m : ℕ) (ε : ℝ) (G : Graph) (i : Fin G.length) :
    let ns := initialNatInput n m G
    let rs := initialRealInput ε G
    ns[3*i.val+3]?.getD 0 = G[i].id ∧ ns[3*i.val+4]?.getD 0 = G[i].u ∧
    ns[3*i.val+5]?.getD 0 = G[i].v ∧ rs[i.val+1]?.getD 0 = G[i].weight := by
  obtain ⟨hid,hu,hv⟩ := exactInputEdgeFields n m G i
  simp only [inputEdgeField, exactOutputHead_eq] at hid hu hv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, Nat.add_assoc] using hid
  · simpa only [Nat.add_assoc] using hu
  · simpa only [Nat.add_assoc] using hv
  · simp [initialRealInput]

private theorem weighted_initialNatInput_length (n m : ℕ) (G : Graph) :
    (initialNatInput n m G).length = 3*G.length+3 := by
  have fields : (G.flatMap (fun e => [e.id,e.u,e.v])).length = 3*G.length := by
    induction G with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp [initialNatInput, fields]

/-- The actual input arrays agree with the initial encoding used by the child. -/
def VirtualInitialBuffer (s : ArithmeticState) (n m : ℕ) (δ : ℝ) (G : Graph) : Prop :=
  s.nr 21 = (initialNatInput n m G).length ∧ s.nr 22 = (initialRealInput δ G).length ∧
  (∀ i < s.nr 21, s.nm (s.nr 17+i) = (initialNatInput n m G)[i]?.getD 0) ∧
  (∀ i < s.nr 22, s.rm (s.nr 18+i) = (initialRealInput δ G)[i]?.getD 0)

theorem initialBuffer_readNat {s : ArithmeticState} {n m : ℕ} {δ : ℝ} {G : Graph}
    (h : VirtualInitialBuffer s n m δ G) (i : ℕ) :
    (if i < s.nr 21 then s.nm (s.nr 17+i) else 0) = (initialNatInput n m G)[i]?.getD 0 := by
  by_cases hi : i < s.nr 21
  · rw [if_pos hi]
    exact h.2.2.1 i hi
  · rw [h.1] at hi
    simp [h.1,hi,List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem initialBuffer_readReal {s : ArithmeticState} {n m : ℕ} {δ : ℝ} {G : Graph}
    (h : VirtualInitialBuffer s n m δ G) (i : ℕ) :
    (if i < s.nr 22 then s.rm (s.nr 18+i) else 0) = (initialRealInput δ G)[i]?.getD 0 := by
  by_cases hi : i < s.nr 22
  · rw [if_pos hi]
    exact h.2.2.2 i hi
  · rw [h.2.1] at hi
    simp [h.2.1,hi,List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem compiledInitialRead_step (init : OnlineProgram) (hooks : WrapperHooks)
    (child : OnlineProgram) {pc : ℕ} (field : Bool) (dst address : ℕ)
    (hf : child[pc]? = some (if field then .inputReal dst address else .inputNat dst address))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (nChild : ℕ) (εChild : ℝ) (GChild : Graph)
    (hbuf : VirtualInitialBuffer s.machine nChild m εChild GChild)
    (hp : s.machine.pc = childEntry init.length hooks child pc)
    (hh : s.machine.halted = false) (hd : s.done = false) :
    let i := s.machine.nr (childReg address)
    let cost := if i < s.machine.nr (if field then 22 else 21) then 4 else 2
    let u := (onlineStep (compileChildProgram init hooks child) n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = childEntry init.length hooks child (pc+1) ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then {q with rr := Function.update q.rr dst ((initialRealInput εChild GChild)[i]?.getD 0)}
      else {q with nr := Function.update q.nr dst ((initialNatInput nChild m GChild)[i]?.getD 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j) := by
  cases field
  · have h := compiledVirtualRead_step init hooks child hf false 17 21 dst address
      (by intros; rfl) n m b T ε G dec S ω s hp hh hd
    simpa only [Bool.false_eq_true, if_false, initialBuffer_readNat hbuf] using h
  · have h := compiledVirtualRead_step init hooks child hf true 18 22 dst address
      (by intros; rfl) n m b T ε G dec S ω s hp hh hd
    simpa only [if_true, initialBuffer_readReal hbuf] using h

private theorem initialVirtualState_eq (s : ArithmeticState)
    (hh : s.halted = false)
    (hnr : ∀ j, 64 ≤ j → s.nr j = 0) (hrr : ∀ j, 64 ≤ j → s.rr j = 0)
    (hnm : ∀ a, s.nr 16 ≤ a → s.nm a = 0) (hrm : ∀ a, s.nr 16 ≤ a → s.rm a = 0) :
    virtualState s 0 = ({} : ArithmeticState) := by
  have nr : (fun j => s.nr (childReg j)) = fun _ => 0 := by
    funext j
    exact hnr _ (by unfold childReg; omega)
  have rr : (fun j => s.rr (childReg j)) = fun _ => 0 := by
    funext j
    exact hrr _ (by unfold childReg; omega)
  have nm : (fun j => s.nm (s.nr 16+j)) = fun _ => 0 := by
    funext j
    exact hnm _ (Nat.le_add_right _ _)
  have rm : (fun j => s.rm (s.nr 16+j)) = fun _ => 0 := by
    funext j
    exact hrm _ (Nat.le_add_right _ _)
  simp only [virtualState, nr, rr, nm, rm, hh]

private theorem virtualInitialBuffer_of_rows (s : ArithmeticState) (n m : ℕ) (δ : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hδ : s.rm (s.nr 18) = δ)
    (hrow : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧
      s.rm (s.nr 18+(j.val+1)) = G[j].weight) :
    VirtualInitialBuffer s n m δ G := by
  refine ⟨hnLen.trans (weighted_initialNatInput_length n m G).symm, ?_, ?_, ?_⟩
  · simpa [initialRealInput, Nat.add_comm] using hrLen
  · intro i hi
    rw [hnLen] at hi
    by_cases hsmall : i < 3
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp [initialNatInput,hn,hm,hg]
    · let j : Fin G.length := ⟨(i-3)/3, by omega⟩
      obtain ⟨nid,nu,nv,rw⟩ := weighted_input_fields n m δ G j
      obtain ⟨mid,mu,mv,mw⟩ := hrow j
      have hc : i = 3*j.val+3 ∨ i = 3*j.val+4 ∨ i = 3*j.val+5 := by
        change i = 3*((i-3)/3)+3 ∨ i = 3*((i-3)/3)+4 ∨ i = 3*((i-3)/3)+5
        omega
      rcases hc with he | he | he
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mid.trans (nid.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mu.trans (nu.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mv.trans (nv.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
  · intro i hi
    rw [hrLen] at hi
    by_cases hzero : i = 0
    · subst i
      simpa [initialRealInput] using hδ
    · let j : Fin G.length := ⟨i-1, by omega⟩
      have he : i = j.val+1 := by change i = i-1+1; omega
      exact (congrArg (fun a => s.rm (s.nr 18+a)) he).trans
        ((hrow j).2.2.2.trans ((weighted_input_fields n m δ G j).2.2.2.symm.trans
          (congrArg (fun a => (initialRealInput δ G)[a]?.getD 0) he.symm)))

private theorem readInitialEdge_correct (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (i : Fin G.length)
    (hp : s.machine.pc = 0) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1)
    (hNat : s.machine.nr 48 = 3*i.val+3) (hReal : s.machine.nr 49 = i.val+1) :
    let u := (onlineStep readInitialEdge n m b T ε G false S ω)^[11] s
    u.machine.pc = 11 ∧ u.work = s.work+11 ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 37 = G[i].id ∧ u.machine.nr 38 = G[i].u ∧ u.machine.nr 39 = G[i].v ∧
    u.machine.rr 0 = G[i].weight ∧ u.machine.rr 1 = s.machine.rr 36 ∧
    u.machine.rr 2 = s.machine.rr 40 ∧
    u.machine.nr 48 = 3*i.val+6 ∧ u.machine.nr 49 = i.val+2 ∧
    (∀ j, j ≠ 37 → j ≠ 38 → j ≠ 39 → j ≠ 48 → j ≠ 49 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, 3 < j → u.machine.rr j = s.machine.rr j) ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  obtain ⟨hid,hu,hv,hw⟩ := weighted_input_fields n m ε G i
  simp [readInitialEdge, onlineStep, arithmeticStep, Function.iterate_succ_apply',
    hp, hh, hd, hone, hNat, hReal, Nat.add_assoc, hid, hu, hv, hw]
  constructor
  · intro j h37 h38 h39 h48 h49
    simp only [Function.update_of_ne h37, Function.update_of_ne h38, Function.update_of_ne h39,
      Function.update_of_ne h48, Function.update_of_ne h49]
  · intro j hj
    simp only [Function.update_of_ne (by omega : j ≠ 0), Function.update_of_ne (by omega : j ≠ 1),
      Function.update_of_ne (by omega : j ≠ 2), Function.update_of_ne (by omega : j ≠ 3)]

private theorem scanInitialEdges_branch (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 0) (hd : s.done = false) (hh : s.machine.halted = false) :
    onlineStep (scanInitialEdges 0) n m b T ε G false S ω s =
      {s with
        work := s.work+1
        machine := {s.machine with
          pc := if s.machine.nr 41 ≤ s.machine.nr 50 then (scanInitialEdges 0).length else 1}} := by
  simp [onlineStep, hp, hd, hh, scanInitialEdges, readInitialEdge, emitInitialEdge,
    findWeightBucketKernel, wrapperCoreAt, arithmeticStep]

private theorem scanInitialEdges_classify (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (k : ℕ)
    (hp : s.machine.pc = 12) (hh : s.machine.halted = false) (hd : s.done = false)
    (hlo : 0 < s.machine.rr 2) (ha : 1 < s.machine.rr 1)
    (hLower : s.machine.rr 2 * s.machine.rr 1^k ≤ s.machine.rr 0)
    (hUpper : s.machine.rr 0 < s.machine.rr 2 * s.machine.rr 1^(k+1)) :
    let u := (onlineStep (scanInitialEdges 0) n m b T ε G false S ω)^[5*k+5] s
    u.machine.pc = 20 ∧ u.work = s.work+(5*k+5) ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 0 = k ∧ u.machine.nr 1 = 1 ∧ u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 0 → j ≠ 1 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let leading := (scanInitialEdges 0).take 12
  let trailing := (scanInitialEdges 0).drop 20
  have hlen : leading.length = 12 := rfl
  have hprog : embedCoreBlock leading findWeightBucketKernel trailing = scanInitialEdges 0 := rfl
  obtain ⟨hpc,hk,hone,_,hnm,hrm,hhalt,hnr,hrr⟩ :=
    findWeightBucketKernel_correct {s.machine with pc := 0} k rfl hh hlo ha hLower hUpper
  have run := onlineCore_run b n m T (scanInitialEdges 0) ε G S ω leading trailing
    findWeightBucketKernel hprog s (5*k+5) (hp.trans hlen.symm) hd hhalt
  dsimp only at run ⊢
  rw [run]
  refine ⟨?_,rfl,hd,hhalt,hk,hone,hnm,hrm,hnr,hrr,rfl,rfl,rfl,rfl⟩
  change leading.length+_ = _
  rw [hlen,hpc]

private theorem scanInitialEdges_jump (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 34) (hd : s.done = false) (hh : s.machine.halted = false) :
    onlineStep (scanInitialEdges 0) n m b T ε G false S ω s =
      {s with work := s.work+1, machine := {s.machine with pc := 0}} := by
  have hFetch : (scanInitialEdges 0)[34]? = some (.core (.jump 0)) := rfl
  simp [onlineStep, arithmeticStep, hp, hd, hh, hFetch]

private theorem scanInitialEdges_read_run (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (i : Fin G.length)
    (hp : s.machine.pc = 1) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1)
    (hNat : s.machine.nr 48 = 3*i.val+3) (hReal : s.machine.nr 49 = i.val+1) :
    (onlineStep (scanInitialEdges 0) n m b T ε G false S ω)^[11] s =
      relocateInteraction 1
        ((onlineStep readInitialEdge n m b T ε G false S ω)^[11]
          {s with machine := {s.machine with pc := 0}}) := by
  let leading := (scanInitialEdges 0).take 1
  let trailing := (scanInitialEdges 0).drop 12
  have hlen : leading.length = 1 := rfl
  have hprog : leading ++ readInitialEdge.map (relocateOnline leading.length) ++ trailing =
      scanInitialEdges 0 := rfl
  let a := {s with machine := {s.machine with pc := 0}}
  obtain ⟨_,_,hdone,hlive,_⟩ :=
    readInitialEdge_correct n m b T ε G S ω a i rfl hd hh hone hNat hReal
  have run := relocateOnline_activeRun leading readInitialEdge trailing n m b T ε G false S ω a 11
    hdone hlive
  rw [hprog,hlen] at run
  have hstart : relocateInteraction 1 a = s := by
    change {s with machine := {s.machine with pc := 1}} = s
    rw [← hp]
  rw [hstart] at run
  exact run

private theorem scanInitialEdges_emit_run (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 20) (hh : s.machine.halted = false) (hd : s.done = false)
    (hone : s.machine.nr 1 = 1) :
    let result := (arithmeticStep emitInitialEdge)^[14] {s.machine with pc := 0}
    (onlineStep (scanInitialEdges 0) n m b T ε G false S ω)^[14] s =
      {s with machine := {result with pc := 20+result.pc}, work := s.work+14} := by
  let leading := (scanInitialEdges 0).take 20
  let trailing := (scanInitialEdges 0).drop 34
  have hlen : leading.length = 20 := rfl
  have hprog : embedCoreBlock leading emitInitialEdge trailing = scanInitialEdges 0 := rfl
  obtain ⟨_,hlive,_⟩ := emitInitialEdge_correct {s.machine with pc := 0} rfl hh hone
  have run := onlineCore_run b n m T (scanInitialEdges 0) ε G S ω leading trailing
    emitInitialEdge hprog s 14 (hp.trans hlen.symm) hd hlive
  rw [hlen] at run
  exact run

private theorem scanInitialEdges_iteration (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (i : Fin G.length) (k : ℕ)
    (hp : s.machine.pc = 0) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1) (hcount : s.machine.nr 41 = G.length)
    (hi : s.machine.nr 50 = i.val)
    (hNat : s.machine.nr 48 = 3*i.val+3) (hReal : s.machine.nr 49 = i.val+1)
    (hpos : 0 < s.machine.rr 40) (hratio : 1 < s.machine.rr 36)
    (hLower : s.machine.rr 40 * s.machine.rr 36^k ≤ G[i].weight)
    (hUpper : G[i].weight < s.machine.rr 40 * s.machine.rr 36^(k+1)) :
    let u := (onlineStep (scanInitialEdges 0) n m b T ε G false S ω)^[32+5*k] s
    let shift := s.machine.nm (s.machine.nr 34+k)
    u.machine.pc = 0 ∧ u.work = s.work+(32+5*k) ∧ u.done = false ∧ u.machine.halted = false ∧
    u.machine.nr 46 = s.machine.nr 46+3 ∧ u.machine.nr 47 = s.machine.nr 47+1 ∧
    u.machine.nr 48 = 3*(i.val+1)+3 ∧ u.machine.nr 49 = (i.val+1)+1 ∧
    u.machine.nr 50 = i.val+1 ∧ u.machine.nr 1 = 1 ∧
    u.machine.nm =
      Function.update (Function.update (Function.update s.machine.nm (s.machine.nr 46) G[i].id)
        (s.machine.nr 46+1) (shift+G[i].u)) (s.machine.nr 46+2) (shift+G[i].v) ∧
    u.machine.rm = Function.update s.machine.rm (s.machine.nr 47) 1 ∧
    (∀ j, (j = 4 ∨ 8 < j) → j ≠ 37 → j ≠ 38 → j ≠ 39 → (j < 46 ∨ 50 < j) →
      u.machine.nr j = s.machine.nr j) ∧
    (∀ j, 6 < j → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep (scanInitialEdges 0) n m b T ε G false S ω
  let a := {s with work := s.work+1, machine := {s.machine with pc := 1}}
  have ha : f s = a := by
    have hmore : ¬s.machine.nr 41 ≤ s.machine.nr 50 := by simpa [hcount,hi] using Nat.not_le_of_lt i.isLt
    simpa only [hmore, if_false] using scanInitialEdges_branch n m b T ε G S ω s hp hd hh
  let a0 := {a with machine := {a.machine with pc := 0}}
  let localRead := (onlineStep readInitialEdge n m b T ε G false S ω)^[11] a0
  let read := f^[11] a
  have hRead : read = relocateInteraction 1 localRead :=
    scanInitialEdges_read_run n m b T ε G S ω a i rfl hd hh hone hNat hReal
  obtain ⟨rpc,rwork,rdone,rhalt,rid,ru,rv,rweight,rratio,rlo,r48,r49,rnr,rrr,rnm,rrm,rG,rout,rhist,rmsg⟩ :=
    readInitialEdge_correct n m b T ε G S ω a0 i rfl hd hh hone hNat hReal
  have hReadPC : read.machine.pc = 12 := by
    rw [hRead]
    change 1+localRead.machine.pc = 12
    rw [rpc]
  have hReadWork : read.work = s.work+1+11 := by rw [hRead]; exact rwork
  have hReadDone : read.done = false := by rw [hRead]; exact rdone
  have hReadHalt : read.machine.halted = false := by rw [hRead]; exact rhalt
  have hReadNR : read.machine.nr = localRead.machine.nr := by rw [hRead]; rfl
  have hReadRR : read.machine.rr = localRead.machine.rr := by rw [hRead]; rfl
  have hReadNM : read.machine.nm = s.machine.nm := by rw [hRead]; exact rnm
  have hReadRM : read.machine.rm = s.machine.rm := by rw [hRead]; exact rrm
  have hReadG : read.G = s.G := by rw [hRead]; exact rG
  have hReadOut : read.outputs = s.outputs := by rw [hRead]; exact rout
  have hReadHist : read.history = s.history := by rw [hRead]; exact rhist
  have hReadMsg : read.message = s.message := by rw [hRead]; exact rmsg
  have hLo : read.machine.rr 2 = s.machine.rr 40 := (congrFun hReadRR 2).trans rlo
  have hRatio : read.machine.rr 1 = s.machine.rr 36 := (congrFun hReadRR 1).trans rratio
  have hWeight : read.machine.rr 0 = G[i].weight := (congrFun hReadRR 0).trans rweight
  let classified := f^[5*k+5] read
  obtain ⟨cpc,cwork,cdone,chalt,ck,c1,cnm,crm,cnr,crr,cG,cout,chist,cmsg⟩ :=
    scanInitialEdges_classify n m b T ε G S ω read k hReadPC hReadHalt hReadDone
      (by rwa [hLo]) (by rwa [hRatio]) (by rwa [hLo,hRatio,hWeight]) (by rwa [hLo,hRatio,hWeight])
  let emitted := f^[14] classified
  let classified0 := {classified.machine with pc := 0}
  let result := (arithmeticStep emitInitialEdge)^[14] classified0
  have hEmit : emitted =
      {classified with machine := {result with pc := 20+result.pc}, work := classified.work+14} :=
    scanInitialEdges_emit_run n m b T ε G S ω classified cpc chalt cdone c1
  obtain ⟨epc,ehalt,e46,e47,e50,enm,erm,enr,err⟩ :=
    emitInitialEdge_correct classified0 rfl chalt c1
  have hEmitPC : emitted.machine.pc = 34 := by
    rw [hEmit]
    change 20+result.pc = 34
    rw [epc]
  have hEmitDone : emitted.done = false := by rw [hEmit]; exact cdone
  have hEmitHalt : emitted.machine.halted = false := by rw [hEmit]; exact ehalt
  have hjump := scanInitialEdges_jump n m b T ε G S ω emitted hEmitPC hEmitDone hEmitHalt
  have hsplit : f^[32+5*k] s = f emitted := by
    rw [show 32+5*k = 1+(14+((5*k+5)+(11+1))) by omega]
    simp only [Function.iterate_add_apply, Function.iterate_one, ha, emitted, classified, read]
  have cFrame (j : ℕ) (h0 : j ≠ 0) (h1 : j ≠ 1) (h37 : j ≠ 37) (h38 : j ≠ 38)
      (h39 : j ≠ 39) (h48 : j ≠ 48) (h49 : j ≠ 49) :
      classified.machine.nr j = s.machine.nr j :=
    (cnr j h0 h1).trans ((congrFun hReadNR j).trans (rnr j h37 h38 h39 h48 h49))
  have hShift : classified.machine.nm (classified.machine.nr 34+classified.machine.nr 0) =
      s.machine.nm (s.machine.nr 34+k) := by
    rw [show classified.machine.nm = _ from cnm.trans hReadNM, show classified.machine.nr 0 = k from ck,
      cFrame 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  dsimp only
  change (f^[32+5*k] s).machine.pc = _ ∧ _
  rw [hsplit, show f emitted = _ from hjump, hEmit]
  refine ⟨rfl,?_,cdone,ehalt,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    cG.trans hReadG,cout.trans hReadOut,chist.trans hReadHist,cmsg.trans hReadMsg⟩
  · change classified.work+14+1 = _
    rw [show classified.work = _ from cwork, hReadWork]
    omega
  · exact e46.trans (congrArg (· + 3) (cFrame 46 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)))
  · exact e47.trans (congrArg (· + 1) (cFrame 47 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)))
  · have h := (enr 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((cnr 48 (by decide) (by decide)).trans ((congrFun hReadNR 48).trans r48))
    exact h.trans (by omega)
  · exact (enr 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((cnr 49 (by decide) (by decide)).trans ((congrFun hReadNR 49).trans r49))
  · exact e50.trans (congrArg (· + 1) ((cFrame 50 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hi))
  · exact (enr 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans c1
  · have h46 := cFrame 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h37 := (cnr 37 (by decide) (by decide)).trans ((congrFun hReadNR 37).trans rid)
    have h38 := (cnr 38 (by decide) (by decide)).trans ((congrFun hReadNR 38).trans ru)
    have h39 := (cnr 39 (by decide) (by decide)).trans ((congrFun hReadNR 39).trans rv)
    refine enm.trans ?_
    change Function.update (Function.update
      (Function.update classified.machine.nm (classified.machine.nr 46) (classified.machine.nr 37))
        (classified.machine.nr 46+1) (_+classified.machine.nr 38)) (classified.machine.nr 46+2)
          (_+classified.machine.nr 39) = _
    rw [hShift,h46,h37,h38,h39,cnm.trans hReadNM]
  · refine erm.trans ?_
    change Function.update classified.machine.rm (classified.machine.nr 47) 1 = _
    rw [crm.trans hReadRM, cFrame 47 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  · intro j hj h37 h38 h39 hcursor
    exact (enr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (cFrame j (by omega) (by omega) h37 h38 h39 (by omega) (by omega))
  · intro j hj
    exact (err j (by omega)).trans
      ((crr j (by omega) (by omega) (by omega)).trans ((congrFun hReadRR j).trans (rrr j (by omega))))

private def initialScanWork (bucket : ℕ → ℕ) (rows : ℕ) : ℕ :=
  ∑ i ∈ Finset.range rows, (32+5*bucket i)

private theorem initialScanWork_le (bucket : ℕ → ℕ) (rows K : ℕ)
    (hk : ∀ i < rows, bucket i < K) :
    initialScanWork bucket rows ≤ rows*(32+5*K) := by
  calc
    initialScanWork bucket rows ≤ ∑ i ∈ Finset.range rows, (32+5*K) := by
      apply Finset.sum_le_sum
      intro i hi
      have := hk i (Finset.mem_range.mp hi)
      omega
    _ = _ := by simp

private theorem scanInitialEdges_prefix (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (bucket : ℕ → ℕ) (K : ℕ)
    (hp : s.machine.pc = 0) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1) (hcount : s.machine.nr 41 = G.length)
    (h0 : s.machine.nr 50 = 0) (hn0 : s.machine.nr 48 = 3) (hr0 : s.machine.nr 49 = 1)
    (hpos : 0 < s.machine.rr 40) (hratio : 1 < s.machine.rr 36)
    (hsep : s.machine.nr 34+K ≤ s.machine.nr 46)
    (hclasses : ∀ k < K, s.machine.nm (s.machine.nr 34+k) = n*k)
    (hBucket : ∀ i : Fin G.length, bucket i.val < K ∧
      s.machine.rr 40 * s.machine.rr 36^(bucket i.val) ≤ G[i].weight ∧
      G[i].weight < s.machine.rr 40 * s.machine.rr 36^(bucket i.val+1))
    (rows : ℕ) (hrows : rows ≤ G.length) :
    let u := (onlineStep (scanInitialEdges 0) n m b T ε G false S ω)^[initialScanWork bucket rows] s
    u.machine.pc = 0 ∧ u.work = s.work+initialScanWork bucket rows ∧
    u.done = false ∧ u.machine.halted = false ∧ u.machine.nr 1 = 1 ∧
    u.machine.nr 46 = s.machine.nr 46+3*rows ∧ u.machine.nr 47 = s.machine.nr 47+rows ∧
    u.machine.nr 48 = 3*rows+3 ∧ u.machine.nr 49 = rows+1 ∧ u.machine.nr 50 = rows ∧
    (∀ i : Fin G.length, i.val < rows →
      u.machine.nm (s.machine.nr 46+3*i.val) = G[i].id ∧
      u.machine.nm (s.machine.nr 46+3*i.val+1) = n*bucket i.val+G[i].u ∧
      u.machine.nm (s.machine.nr 46+3*i.val+2) = n*bucket i.val+G[i].v ∧
      u.machine.rm (s.machine.nr 47+i.val) = 1) ∧
    (∀ a, (a < s.machine.nr 46 ∨ s.machine.nr 46+3*rows ≤ a) →
      u.machine.nm a = s.machine.nm a) ∧
    (∀ a, (a < s.machine.nr 47 ∨ s.machine.nr 47+rows ≤ a) →
      u.machine.rm a = s.machine.rm a) ∧
    (∀ j, (j = 4 ∨ 8 < j) → j ≠ 37 → j ≠ 38 → j ≠ 39 → (j < 46 ∨ 50 < j) →
      u.machine.nr j = s.machine.nr j) ∧
    (∀ j, 6 < j → u.machine.rr j = s.machine.rr j) ∧
    u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep (scanInitialEdges 0) n m b T ε G false S ω
  induction rows with
  | zero =>
    simp [initialScanWork,hp,hd,hh,hone,h0,hn0,hr0]
  | succ rows ih =>
    let i : Fin G.length := ⟨rows, by omega⟩
    let k := bucket rows
    let a := f^[initialScanWork bucket rows] s
    obtain ⟨apc,aw,adone,ahalt,aone,a46,a47,a48,a49,a50,aRows,anm,arm,anr,arr,aG,aout,ahist,amsg⟩ :=
      ih (by omega)
    change a.work = s.work+initialScanWork bucket rows at aw
    change a.machine.nr 46 = s.machine.nr 46+3*rows at a46
    change a.machine.nr 47 = s.machine.nr 47+rows at a47
    have a34 : a.machine.nr 34 = s.machine.nr 34 :=
      anr 34 (by decide) (by decide) (by decide) (by decide) (by decide)
    have a41 : a.machine.nr 41 = G.length :=
      (anr 41 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcount
    have a36 : a.machine.rr 36 = s.machine.rr 36 := arr 36 (by decide)
    have a40 : a.machine.rr 40 = s.machine.rr 40 := arr 40 (by decide)
    obtain ⟨hk,hLower,hUpper⟩ := hBucket i
    have aShift : a.machine.nm (a.machine.nr 34+k) = n*k := by
      rw [a34, anm _ (Or.inl (by change k < K at hk; omega))]
      exact hclasses k hk
    let u := f^[32+5*k] a
    obtain ⟨upc,uw,udone,uhalt,u46,u47,u48,u49,u50,uone,unm,urm,unr,urr,uG,uout,uhist,umsg⟩ :=
      scanInitialEdges_iteration n m b T ε G S ω a i k apc adone ahalt aone a41 a50 a48 a49
        (a40.symm ▸ hpos) (a36.symm ▸ hratio) (by rwa [a40,a36]) (by rwa [a40,a36])
    have hwork : initialScanWork bucket (rows+1) = (32+5*k)+initialScanWork bucket rows := by
      simp [initialScanWork, Finset.sum_range_succ, k, Nat.add_comm]
    have hrun : f^[initialScanWork bucket (rows+1)] s = u := by
      rw [hwork, Function.iterate_add_apply]
    dsimp only
    change (f^[initialScanWork bucket (rows+1)] s).machine.pc = _ ∧ _
    rw [hrun]
    refine ⟨upc,?_,udone,uhalt,uone,?_,?_,u48,u49,u50,?_,?_,?_,
      fun j h8 h37 h38 h39 h => (unr j h8 h37 h38 h39 h).trans (anr j h8 h37 h38 h39 h),
      fun j hj => (urr j hj).trans (arr j hj),uG.trans aG,uout.trans aout,uhist.trans ahist,umsg.trans amsg⟩
    · rw [uw,aw,hwork]
      omega
    · rw [u46,a46]
      omega
    · rw [u47,a47]
      omega
    · intro j hj
      by_cases hjPrev : j.val < rows
      · obtain ⟨jid,ju,jv,jw⟩ := aRows j hjPrev
        rw [unm,urm,a46,a47]
        simp only [Function.update_of_ne (by omega : s.machine.nr 46+3*j.val ≠ s.machine.nr 46+3*rows+2),
          Function.update_of_ne (by omega : s.machine.nr 46+3*j.val ≠ s.machine.nr 46+3*rows+1),
          Function.update_of_ne (by omega : s.machine.nr 46+3*j.val ≠ s.machine.nr 46+3*rows),
          Function.update_of_ne (by omega : s.machine.nr 46+3*j.val+1 ≠ s.machine.nr 46+3*rows+2),
          Function.update_of_ne (by omega : s.machine.nr 46+3*j.val+1 ≠ s.machine.nr 46+3*rows+1),
          Function.update_of_ne (by omega : s.machine.nr 46+3*j.val+1 ≠ s.machine.nr 46+3*rows),
          Function.update_of_ne (by omega : s.machine.nr 46+3*j.val+2 ≠ s.machine.nr 46+3*rows+2),
          Function.update_of_ne (by omega : s.machine.nr 46+3*j.val+2 ≠ s.machine.nr 46+3*rows+1),
          Function.update_of_ne (by omega : s.machine.nr 46+3*j.val+2 ≠ s.machine.nr 46+3*rows),
          Function.update_of_ne (by omega : s.machine.nr 47+j.val ≠ s.machine.nr 47+rows)]
        exact ⟨jid,ju,jv,jw⟩
      · have hji : j = i := Fin.ext (by change j.val = rows; omega)
        subst j
        change u.machine.nm (s.machine.nr 46+3*rows) = G[i].id ∧
          u.machine.nm (s.machine.nr 46+3*rows+1) = n*k+G[i].u ∧
          u.machine.nm (s.machine.nr 46+3*rows+2) = n*k+G[i].v ∧
          u.machine.rm (s.machine.nr 47+rows) = 1
        rw [← a46,← a47,unm,urm,aShift]
        simp
    · intro addr haddr
      rw [unm]
      simp only [Function.update_of_ne (by omega : addr ≠ a.machine.nr 46+2),
        Function.update_of_ne (by omega : addr ≠ a.machine.nr 46+1),
        Function.update_of_ne (by omega : addr ≠ a.machine.nr 46)]
      exact anm addr (by omega)
    · intro addr haddr
      rw [urm, Function.update_of_ne (by omega : addr ≠ a.machine.nr 47)]
      exact arm addr (by omega)

private theorem weightedReduction_scan_run (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (hp : s.machine.pc = 95+(weightLayoutInit r).length+13)
    (hdone : ((onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks]
      {s with machine := {s.machine with pc := 0}}).done = false)
    (hlive : ((onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks]
      {s with machine := {s.machine with pc := 0}}).machine.halted = false) :
    let localState := {s with machine := {s.machine with pc := 0}}
    (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[ticks] s =
      relocateInteraction (95+(weightLayoutInit r).length+13)
        ((onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks] localState) := by
  obtain ⟨leading,trailing,hlen,hprog⟩ := weightedReduction_scan_block r child
  let localState := {s with machine := {s.machine with pc := 0}}
  have run := relocateOnline_activeRun leading (scanInitialEdges 0) trailing n m r T ε G false S ω
    localState ticks hdone hlive
  have hstart : relocateInteraction leading.length localState = s := by
    change {s with machine := {s.machine with pc := leading.length+0}} = s
    rw [Nat.add_zero,hlen,← hp]
  rw [hprog,hstart,hlen] at run
  exact run

private theorem weightedReduction_scan_finish (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (hp : s.machine.pc = 95+(weightLayoutInit r).length+13)
    (hdone : ((onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks]
      {s with machine := {s.machine with pc := 0}}).done = false)
    (hlive : ((onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks]
      {s with machine := {s.machine with pc := 0}}).machine.halted = false)
    (hpc : ((onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks]
      {s with machine := {s.machine with pc := 0}}).machine.pc = 0)
    (hstop :
      let a := {s with machine := {s.machine with pc := 0}}
      let u := (onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks] a
      u.machine.nr 41 ≤ u.machine.nr 50) :
    let a := {s with machine := {s.machine with pc := 0}}
    let u := (onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks] a
    (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[ticks+1] s =
      {u with machine := {u.machine with pc := 95+(weightLiftInit r).length}, work := u.work+1} := by
  let f := onlineStep (scanInitialEdges 0) n m r T ε G false S ω
  let a := {s with machine := {s.machine with pc := 0}}
  let u := f^[ticks] a
  have hExit : f u =
      {u with machine := {u.machine with pc := (scanInitialEdges 0).length}, work := u.work+1} := by
    have hstop' : u.machine.nr 41 ≤ u.machine.nr 50 := hstop
    simpa only [hstop', if_true] using scanInitialEdges_branch n m r T ε G S ω u hpc hdone hlive
  have hsplit : f^[ticks+1] a = f u := Function.iterate_succ_apply' f ticks a
  have hd' : (f^[ticks+1] a).done = false := by rw [hsplit,hExit]; exact hdone
  have hh' : (f^[ticks+1] a).machine.halted = false := by rw [hsplit,hExit]; exact hlive
  have hrun := weightedReduction_scan_run r n m T child ε G S ω s (ticks+1) hp hd' hh'
  dsimp only at hrun ⊢
  rw [hrun]
  change relocateInteraction (95+(weightLayoutInit r).length+13) (f^[ticks+1] a) = _
  rw [hsplit,hExit]
  have hlen : (weightLiftInit r).length = (weightLayoutInit r).length+13+(scanInitialEdges 0).length := by
    simp only [weightLiftInit, appendWrapperCore, List.length_append, wrapperCoreAt, List.length_map]
    rfl
  change {u with
    machine := {u.machine with
      pc := 95+(weightLayoutInit r).length+13+(scanInitialEdges 0).length}
    work := u.work+1} = _
  rw [hlen, show 95+(weightLayoutInit r).length+13+(scanInitialEdges 0).length =
    95+((weightLayoutInit r).length+13+(scanInitialEdges 0).length) by omega]

private theorem weightedReduction_scan_liftedInput
    (r n m T K : ℕ) (child : OnlineProgram) (ε δ : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (classify : Edge → Fin K)
    (hp : s.machine.pc = 95+(weightLayoutInit r).length+13)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1) (hcount : s.machine.nr 41 = G.length)
    (hIndex : s.machine.nr 50 = 0) (hn0 : s.machine.nr 48 = 3) (hr0 : s.machine.nr 49 = 1)
    (hNatCursor : s.machine.nr 46 = s.machine.nr 17+3)
    (hRealCursor : s.machine.nr 47 = s.machine.nr 18+1)
    (hnLen : s.machine.nr 21 = 3*G.length+3) (hrLen : s.machine.nr 22 = G.length+1)
    (hOrder : s.machine.nm (s.machine.nr 17) = n*K)
    (hCap : s.machine.nm (s.machine.nr 17+1) = m)
    (hSize : s.machine.nm (s.machine.nr 17+2) = G.length)
    (hδ : s.machine.rm (s.machine.nr 18) = δ)
    (hpos : 0 < s.machine.rr 40) (hratio : 1 < s.machine.rr 36)
    (hsep : s.machine.nr 34+K ≤ s.machine.nr 46)
    (hclasses : ∀ k < K, s.machine.nm (s.machine.nr 34+k) = n*k)
    (hClassify : ∀ e ∈ G,
      s.machine.rr 40 * s.machine.rr 36^(classify e).val ≤ e.weight ∧
      e.weight < s.machine.rr 40 * s.machine.rr 36^((classify e).val+1)) :
    ∃ ticks ≤ G.length*(32+5*K)+1,
      let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[ticks] s
      u.machine.pc = 95+(weightLiftInit r).length ∧ u.work = s.work+ticks ∧
      u.done = false ∧ u.machine.halted = false ∧
      VirtualInitialBuffer u.machine (n*K) m δ (liftedInput n classify G) ∧
      (∀ a, (a < s.machine.nr 46 ∨ s.machine.nr 46+3*G.length ≤ a) →
        u.machine.nm a = s.machine.nm a) ∧
      (∀ a, (a < s.machine.nr 47 ∨ s.machine.nr 47+G.length ≤ a) →
        u.machine.rm a = s.machine.rm a) ∧
      (∀ j, (j = 4 ∨ 8 < j) → j ≠ 37 → j ≠ 38 → j ≠ 39 → (j < 46 ∨ 50 < j) →
        u.machine.nr j = s.machine.nr j) ∧
      (∀ j, 6 < j → u.machine.rr j = s.machine.rr j) ∧
      u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let bucket (j : ℕ) : ℕ := (G[j]?.map fun e => (classify e).val).getD 0
  have hAt (i : Fin G.length) : bucket i.val = (classify G[i]).val := by
    simp [bucket]
  have hBucket (i : Fin G.length) : bucket i.val < K ∧
      s.machine.rr 40 * s.machine.rr 36^(bucket i.val) ≤ G[i].weight ∧
      G[i].weight < s.machine.rr 40 * s.machine.rr 36^(bucket i.val+1) := by
    rw [hAt i]
    exact ⟨(classify _).isLt,hClassify G[i] (List.getElem_mem i.isLt)⟩
  let a := {s with machine := {s.machine with pc := 0}}
  let ticks := initialScanWork bucket G.length
  let u := (onlineStep (scanInitialEdges 0) n m r T ε G false S ω)^[ticks] a
  obtain ⟨upc,uwork,udone,uhalt,_,_,_,_,_,u50,uRows,unm,urm,unr,urr,uG,uOut,uHist,uMsg⟩ :=
    scanInitialEdges_prefix n m r T ε G S ω a bucket K rfl hd hh hone hcount
      hIndex hn0 hr0 hpos hratio hsep hclasses hBucket G.length le_rfl
  have hU (j : ℕ) (hj : 8 < j) (h37 : j ≠ 37) (h38 : j ≠ 38) (h39 : j ≠ 39)
      (hcursor : j < 46 ∨ 50 < j) : u.machine.nr j = s.machine.nr j :=
    unr j (Or.inr hj) h37 h38 h39 hcursor
  have hU17 := hU 17 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hU18 := hU 18 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hU21 := hU 21 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hU22 := hU 22 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hU41 := hU 41 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hU50 : u.machine.nr 50 = G.length := u50
  have hStop : u.machine.nr 41 ≤ u.machine.nr 50 := by rw [hU41,hU50,hcount]
  have hRun := weightedReduction_scan_finish r n m T child ε G S ω s ticks hp udone uhalt upc hStop
  have hBound : ticks ≤ G.length*(32+5*K) :=
    initialScanWork_le bucket G.length K (fun i hi => (hBucket ⟨i,hi⟩).1)
  refine ⟨ticks+1,Nat.add_le_add_right hBound 1,?_⟩
  dsimp only at hRun ⊢
  rw [hRun]
  refine ⟨rfl,?_,udone,uhalt,?_,unm,urm,unr,urr,uG,uOut,uHist,uMsg⟩
  · change u.work+1 = s.work+(ticks+1)
    have hw : u.work = s.work+ticks := uwork
    rw [hw,Nat.add_assoc]
  · let L := liftedInput n classify G
    have hLen : L.length = G.length := by simp [L,liftedInput]
    change VirtualInitialBuffer {u.machine with pc := 95+(weightLiftInit r).length} (n*K) m δ L
    refine virtualInitialBuffer_of_rows _ (n*K) m δ L ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hU21.trans (hnLen.trans (by rw [hLen]))
    · exact hU22.trans (hrLen.trans (by rw [hLen]))
    · change u.machine.nm (u.machine.nr 17) = n*K
      rw [hU17]
      exact (unm (s.machine.nr 17) (Or.inl (by change _ < s.machine.nr 46; omega))).trans hOrder
    · change u.machine.nm (u.machine.nr 17+1) = m
      rw [hU17]
      exact (unm (s.machine.nr 17+1) (Or.inl (by change _ < s.machine.nr 46; omega))).trans hCap
    · change u.machine.nm (u.machine.nr 17+2) = L.length
      rw [hLen,hU17]
      exact (unm (s.machine.nr 17+2) (Or.inl (by change _ < s.machine.nr 46; omega))).trans hSize
    · change u.machine.rm (u.machine.nr 18) = δ
      rw [hU18]
      exact (urm (s.machine.nr 18) (Or.inl (by change _ < s.machine.nr 47; omega))).trans hδ
    · intro j
      let i : Fin G.length := ⟨j.val,hLen ▸ j.isLt⟩
      have hL : L[j] = liftClassEdge n (classify G[i]).val G[i] := by
        exact List.getElem_map (fun e => liftClassEdge n (classify e).val e)
          (i := j.val) (h := j.isLt)
      obtain ⟨hid,hu,hv,hw⟩ := uRows i i.isLt
      change u.machine.nm (s.machine.nr 46+3*i.val) = G[i].id at hid
      change u.machine.nm (s.machine.nr 46+3*i.val+1) = n*bucket i.val+G[i].u at hu
      change u.machine.nm (s.machine.nr 46+3*i.val+2) = n*bucket i.val+G[i].v at hv
      change u.machine.rm (s.machine.nr 47+(i.val)) = 1 at hw
      rw [hNatCursor] at hid hu hv
      rw [hRealCursor] at hw
      rw [hAt i] at hu hv
      simp only [hL,liftClassEdge]
      change u.machine.nm (u.machine.nr 17+(3*j.val+3)) = _ ∧
        u.machine.nm (u.machine.nr 17+(3*j.val+4)) = _ ∧
        u.machine.nm (u.machine.nr 17+(3*j.val+5)) = _ ∧
        u.machine.rm (u.machine.nr 18+(j.val+1)) = _
      rw [hU17,hU18]
      have hi : i.val = j.val := rfl
      refine ⟨?_,?_,?_,?_⟩
      · rwa [show s.machine.nr 17+(3*j.val+3) = s.machine.nr 17+3+3*i.val by omega]
      · rwa [show s.machine.nr 17+(3*j.val+4) = s.machine.nr 17+3+3*i.val+1 by omega]
      · rwa [show s.machine.nr 17+(3*j.val+5) = s.machine.nr 17+3+3*i.val+2 by omega]
      · rwa [show s.machine.nr 18+(j.val+1) = s.machine.nr 18+1+i.val by omega]

/-- The reserved regions of the weighted wrapper and the read-only tables
used to decode a child output row. -/
structure LiftedLayout (s : ArithmeticState) (n m K g : ℕ) (lower ratio : ℝ) : Prop where
  capacity : s.nr 25 = m
  naturalOutputEnd : s.nr 26 = 3*m
  rowIndexBase : s.nr 27 = 3*m+1
  vertexBase : s.nr 4 = 6*m+2
  directoryBase : s.nr 34 = s.nr 4+K*n
  naturalInputBase : s.nr 17 = s.nr 34+K
  naturalInputLength : s.nr 21 = 3*g+3
  realInputBase : s.nr 18 = s.nr 17+s.nr 21
  realInputLength : s.nr 22 = g+1
  naturalUpdateBase : s.nr 19 = s.nr 18+s.nr 22
  realUpdateBase : s.nr 20 = s.nr 19+4
  childBase : s.nr 16 = s.nr 20+1
  lowReg : s.rr 40 = lower
  ratioReg : s.rr 36 = ratio
  rowIndex : ∀ i < m, ∀ j < 3, s.nm (s.nr 27+1+3*i+j) = i
  vertices : ∀ k < K, ∀ j < n, s.nm (s.nr 4+k*n+j) = j ∧
    s.rm (s.nr 4+k*n+j) = lower*ratio^k
  directory : ∀ k < K, s.nm (s.nr 34+k) = k*n

theorem LiftedLayout.rowIndex_read {s : ArithmeticState} {n m K g : ℕ} {lower ratio : ℝ}
    (h : LiftedLayout s n m K g lower ratio) {a : ℕ} (ha : 0 < a) (hm : a ≤ 3*m) :
    (a-1)/3 < m ∧ s.nm (s.nr 27+a) = (a-1)/3 := by
  let i := (a-1)/3
  let j := (a-1)%3
  have hi : i < m := by dsimp [i]; omega
  have hj : j < 3 := Nat.mod_lt _ (by decide)
  have hAddr : s.nr 27+a = s.nr 27+1+3*i+j := by dsimp [i,j]; omega
  exact ⟨hi,by rw [hAddr]; exact h.rowIndex i hi j hj⟩

theorem LiftedLayout.vertex_read {s : ArithmeticState} {n m K g : ℕ} {lower ratio : ℝ}
    (h : LiftedLayout s n m K g lower ratio) (hn : 0 < n) {a : ℕ} (ha : a < n*K) :
    s.nm (s.nr 4+a) = a%n ∧ s.rm (s.nr 4+a) = lower*ratio^(a/n) := by
  have hk : a/n < K := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm])
  have hAddr : s.nr 4+a = s.nr 4+(a/n)*n+a%n := by
    rw [Nat.add_assoc,Nat.mul_comm (a/n) n,Nat.div_add_mod]
  rw [hAddr]
  exact h.vertices (a/n) hk (a%n) (Nat.mod_lt _ hn)

theorem LiftedLayout.memory_bounds {s : ArithmeticState} {n m K g : ℕ} {lower ratio : ℝ}
    (h : LiftedLayout s n m K g lower ratio) :
    3*m < s.nr 17 ∧ m ≤ s.nr 18 ∧
    s.nr 17+s.nr 21 ≤ s.nr 19 ∧ s.nr 18+s.nr 22 ≤ s.nr 19 ∧
    s.nr 19+4 ≤ s.nr 16 ∧ s.nr 20+1 ≤ s.nr 16 ∧ 3*m < s.nr 16 := by
  have h4 := h.vertexBase
  have h34 := h.directoryBase
  have h17 := h.naturalInputBase
  have h18 := h.realInputBase
  have h19 := h.naturalUpdateBase
  have h20 := h.realUpdateBase
  have h16 := h.childBase
  omega

theorem LiftedLayout.frame {s t : ArithmeticState} {n m K g : ℕ} {lower ratio : ℝ}
    (h : LiftedLayout s n m K g lower ratio)
    (hnr : ∀ i, i = 4 ∨ (16 ≤ i ∧ i ≤ 34 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 31) → t.nr i = s.nr i)
    (hrr : ∀ i, 6 < i → i < 64 → t.rr i = s.rr i)
    (hnm : ∀ a, 3*m < a → a < s.nr 17 → t.nm a = s.nm a)
    (hrm : ∀ a, m ≤ a → a < s.nr 17 → t.rm a = s.rm a) :
    LiftedLayout t n m K g lower ratio := by
  have hn (i : ℕ) (hi : 16 ≤ i ∧ i ≤ 34 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 31) := hnr i (Or.inr hi)
  have h4 := hnr 4 (Or.inl rfl)
  have h34 := hn 34 (by decide)
  have h17 := hn 17 (by decide)
  have h18 := hn 18 (by decide)
  have h19 := hn 19 (by decide)
  have h20 := hn 20 (by decide)
  have h21 := hn 21 (by decide)
  have h22 := hn 22 (by decide)
  have h27 := hn 27 (by decide)
  have hRow := h.rowIndexBase
  have hv := h.vertexBase
  have hDir := h.directoryBase
  have hInput := h.naturalInputBase
  refine ⟨(hn 25 (by decide)).trans h.capacity,(hn 26 (by decide)).trans h.naturalOutputEnd,
    h27.trans hRow,h4.trans hv,
    by rw [h34,h4,hDir],by rw [h17,h34,hInput],
    h21.trans h.naturalInputLength,by rw [h18,h17,h21,h.realInputBase],
    h22.trans h.realInputLength,by rw [h19,h18,h22,h.naturalUpdateBase],
    by rw [h20,h19,h.realUpdateBase],by rw [hn 16 (by decide),h20,h.childBase],
    (hrr 40 (by decide) (by decide)).trans h.lowReg,(hrr 36 (by decide) (by decide)).trans h.ratioReg,?_,?_,?_⟩
  · intro i hi j hj
    rw [h27]
    exact (hnm (s.nr 27+1+3*i+j) (by omega) (by omega)).trans (h.rowIndex i hi j hj)
  · intro k hk j hj
    rw [h4]
    have hmul := Nat.mul_le_mul_right n (show k+1 ≤ K by omega)
    rw [Nat.add_mul,one_mul] at hmul
    exact ⟨(hnm (s.nr 4+k*n+j) (by omega) (by omega)).trans (h.vertices k hk j hj).1,
      (hrm (s.nr 4+k*n+j) (by omega) (by omega)).trans (h.vertices k hk j hj).2⟩
  · intro k hk
    rw [h34]
    exact (hnm (s.nr 34+k) (by omega) (by omega)).trans (h.directory k hk)

theorem mirrorStore_memoryFrame {n m K g : ℕ} {lower ratio : ℝ}
    (s : ArithmeticState) (field : Bool) (address : ℕ) (hp : s.pc = 0) (hh : s.halted = false)
    (layout : LiftedLayout s n m K g lower ratio) :
    let u := (arithmeticStep (mirrorStoreCore field address))^[mirrorStoreTicks s field address] s
    (∀ a, 3*m < a → u.nm a = s.nm a) ∧ (∀ a, m ≤ a → u.rm a = s.rm a) := by
  let a := s.nr (childReg address)
  let u := (arithmeticStep (mirrorStoreCore field address))^[mirrorStoreTicks s field address] s
  obtain ⟨_,_,effect⟩ := mirrorStore_run s field address hp hh
  dsimp only at effect ⊢
  by_cases hzero : field = false ∧ a = 0
  · rw [if_pos hzero] at effect
    obtain ⟨hnm,hrm⟩ := effect
    refine ⟨fun j hj => ?_,fun j _ => congrFun hrm j⟩
    rw [hnm,Function.update_of_ne (by omega : j ≠ 0)]
  · rw [if_neg hzero] at effect
    by_cases hInside : if field then a < s.nr 25 else a ≤ s.nr 26
    · rw [if_pos hInside] at effect
      let row := if field then a else s.nm (s.nr 27+a)
      have hRow : row < m := by
        cases field
        · have hPos : 0 < a := by
            apply Nat.pos_of_ne_zero
            intro hz
            exact hzero ⟨rfl,hz⟩
          have hBound : a ≤ 3*m := by
            change a ≤ s.nr 26 at hInside
            rwa [layout.naturalOutputEnd] at hInside
          obtain ⟨hi,hLookup⟩ := layout.rowIndex_read hPos hBound
          change s.nm (s.nr 27+a) < m
          rw [hLookup]
          exact hi
        · change a < s.nr 25 at hInside
          rwa [layout.capacity] at hInside
      obtain ⟨hnm,hrm⟩ := effect
      let head := row+row+row+1
      refine ⟨fun j hj => ?_,fun j hj => ?_⟩
      · have h0 : j ≠ head := by dsimp [head]; omega
        have h1 : j ≠ head+1 := by dsimp [head]; omega
        have h2 : j ≠ head+1+1 := by dsimp [head]; omega
        change u.nm j = s.nm j
        rw [hnm]
        exact (Function.update_of_ne h2 _ _).trans
          ((Function.update_of_ne h1 _ _).trans (Function.update_of_ne h0 _ _))
      · change u.rm j = s.rm j
        rw [hrm]
        exact Function.update_of_ne (by omega : j ≠ row) _ _
    · rw [if_neg hInside] at effect
      exact ⟨fun j _ => congrFun effect.1 j,fun j _ => congrFun effect.2 j⟩

theorem mirrorStore_virtualState_frame {n m K g : ℕ} {lower ratio : ℝ}
    (s : ArithmeticState) (field : Bool) (address pc : ℕ) (hp : s.pc = 0) (hh : s.halted = false)
    (layout : LiftedLayout s n m K g lower ratio) :
    let u := (arithmeticStep (mirrorStoreCore field address))^[mirrorStoreTicks s field address] s
    LiftedLayout u n m K g lower ratio ∧ virtualState u pc = virtualState s pc := by
  obtain ⟨hnr,hrr⟩ := mirrorStore_registers s field address (mirrorStoreTicks s field address)
  obtain ⟨hnm,hrm⟩ := mirrorStore_memoryFrame s field address hp hh layout
  have hlive := (mirrorStore_run s field address hp hh).2.1
  obtain ⟨_,_,_,_,_,_,hc⟩ := layout.memory_bounds
  exact ⟨layout.frame (fun i hi => hnr i (by omega)) (fun i hi _ => hrr i (by omega)) (fun a ha _ => hnm a ha)
      (fun a ha _ => hrm a ha),
    virtualState_frame pc (hnr 16 (by decide)) (hlive.trans hh.symm)
      (fun j hj => hnr j (by omega)) (fun j hj => hrr j (by omega))
      (fun a ha => hnm a (by omega)) (fun a ha => hrm a (by omega))⟩

set_option maxHeartbeats 700000 in
theorem mirrorStore_preserves_rows {n m K g : ℕ} {lower ratio : ℝ}
    (s before : ArithmeticState) (field : Bool) (address pc : ℕ)
    (hp : s.pc = 0) (hh : s.halted = false) (hn : 0 < n)
    (layout : LiftedLayout s n m K g lower ratio)
    (hm : LegalRowMirror n (n*K) m (fun k => lower*ratio^k) before s)
    (hNat : ∀ a, field = true ∨ a ≠ s.nr (childReg address) →
      (virtualState s pc).nm a = before.nm a)
    (hReal : ∀ a, field = false ∨ a ≠ s.nr (childReg address) →
      (virtualState s pc).rm a = before.rm a) :
    let u := (arithmeticStep (mirrorStoreCore field address))^[mirrorStoreTicks s field address] s
    LegalRowMirror n (n*K) m (fun k => lower*ratio^k) (virtualState u pc) u := by
  let child := virtualState s pc
  let a := s.nr (childReg address)
  let u := (arithmeticStep (mirrorStoreCore field address))^[mirrorStoreTicks s field address] s
  change LegalRowMirror n (n*K) m _ (virtualState u pc) u
  have hv : virtualState u pc = child := (mirrorStore_virtualState_frame s field address pc hp hh layout).2
  rw [hv]
  obtain ⟨_,_,effect⟩ := mirrorStore_run s field address hp hh
  dsimp only at effect
  by_cases hz : field = false ∧ a = 0
  · rw [if_pos hz] at effect
    obtain ⟨hnm,hrm⟩ := effect
    apply legalRowMirror_update (j := m) hm
    · change child.nm 0 = u.nm 0
      rw [hnm,Function.update_self]
      rfl
    · intro i hi _
      have childN (j : ℕ) (hj : 0 < j) : child.nm j = before.nm j :=
        hNat j (Or.inr (by change j ≠ a; omega))
      have childR : child.rm i = before.rm i := hReal i (Or.inl hz.1)
      have parentN (j : ℕ) (hj : 0 < j) : u.nm j = s.nm j := by
        rw [hnm,Function.update_of_ne (Nat.ne_of_gt hj)]
      have parentR : u.rm i = s.rm i := congrFun hrm i
      change packedOutputRow child i = packedOutputRow before i ∧ packedOutputRow u i = packedOutputRow s i
      constructor
      · simp only [packedOutputRow,childN _ (by omega : 0 < 3*i+1),
          childN _ (by omega : 0 < 3*i+2),childN _ (by omega : 0 < 3*i+3),childR]
      · simp only [packedOutputRow,parentN _ (by omega : 0 < 3*i+1),
          parentN _ (by omega : 0 < 3*i+2),parentN _ (by omega : 0 < 3*i+3),parentR]
    · exact fun hi => (Nat.lt_irrefl _ hi).elim
  · rw [if_neg hz] at effect
    have hLen : child.nm 0 = s.nm 0 := by
      refine (hNat 0 ?_).trans hm.1
      cases hField : field
      · exact Or.inr (fun hzero => hz ⟨hField,hzero.symm⟩)
      · exact Or.inl rfl
    by_cases hInside : if field then a < s.nr 25 else a ≤ s.nr 26
    · rw [if_pos hInside] at effect
      let row := if field then a else s.nm (s.nr 27+a)
      let head := row+row+row+1
      let raw := s.nr 16+head
      let left := s.nr 4+s.nm (raw+1)
      let right := s.nr 4+s.nm (raw+1+1)
      have hRow : row < m := by
        cases hField : field
        · have hBound : a ≤ 3*m := by
            simpa only [hField,Bool.false_eq_true,if_false,layout.naturalOutputEnd] using hInside
          have hPos : 0 < a := Nat.pos_of_ne_zero (fun ha => hz ⟨hField,ha⟩)
          obtain ⟨hi,hRead⟩ := layout.rowIndex_read hPos hBound
          simpa [row,hField,hRead] using hi
        · simpa only [row,hField,if_true,layout.capacity] using hInside
      obtain ⟨hnm,hrm⟩ := effect
      change u.nm = Function.update (Function.update (Function.update s.nm head (s.nm raw))
        (head+1) (s.nm left)) (head+1+1) (s.nm right) at hnm
      change u.rm = Function.update s.rm row (s.rm left*s.rm (s.nr 16+row)) at hrm
      have untouched (i j : ℕ) (hij : i ≠ row) (hj : 0 < j) (hj' : j ≤ 3) :
          u.nm (3*i+j) = s.nm (3*i+j) := by
        rw [hnm]
        have h1 : 3*i+j ≠ head := by dsimp [head]; omega
        have h2 : 3*i+j ≠ head+1 := by dsimp [head]; omega
        have h3 : 3*i+j ≠ head+1+1 := by dsimp [head]; omega
        simp only [Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
      have childNat (i j : ℕ) (hi : i ≠ row) (hj : 0 < j) (hj' : j ≤ 3) :
          child.nm (3*i+j) = before.nm (3*i+j) := by
        apply hNat
        cases hField : field
        · right
          have hBound : a ≤ 3*m := by
            simpa only [hField,Bool.false_eq_true,if_false,layout.naturalOutputEnd] using hInside
          have hPos : 0 < a := Nat.pos_of_ne_zero (fun ha => hz ⟨hField,ha⟩)
          have hIndex : row = (a-1)/3 := by
            simpa [row,hField] using (layout.rowIndex_read hPos hBound).2
          change 3*i+j ≠ a
          omega
        · exact Or.inl rfl
      have childReal (i : ℕ) (hi : i ≠ row) : child.rm i = before.rm i := by
        apply hReal
        cases hField : field
        · exact Or.inl rfl
        · exact Or.inr (by simpa [row,hField] using hi)
      apply legalRowMirror_update (j := row) hm
      · refine hLen.trans ?_
        rw [hnm]
        have h0 : 0 ≠ head := by dsimp [head]; omega
        have h1 : 0 ≠ head+1 := by dsimp [head]; omega
        have h2 : 0 ≠ head+1+1 := by dsimp [head]; omega
        simp only [Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2]
      · intro i hi hij
        have hu : u.rm i = s.rm i := by rw [hrm,Function.update_of_ne hij]
        simp only [packedOutputRow,childNat i 1 hij (by decide) (by decide),
          childNat i 2 hij (by decide) (by decide),childNat i 3 hij (by decide) (by decide),
          childReal i hij,untouched i 1 hij (by decide) (by decide),
          untouched i 2 hij (by decide) (by decide),untouched i 3 hij (by decide) (by decide),hu,and_self]
      · intro _ hu hv
        have hHead : head = 3*row+1 := by dsimp [head]; omega
        have hRaw : raw = s.nr 16+(3*row+1) := by rw [show raw = s.nr 16+head from rfl,hHead]
        have hLeft : left = s.nr 4+(packedOutputRow child row).u := by
          change s.nr 4+s.nm (raw+1) = s.nr 4+s.nm (s.nr 16+(3*row+2))
          congr 2
          rw [hRaw]
          omega
        have hRight : right = s.nr 4+(packedOutputRow child row).v := by
          change s.nr 4+s.nm (raw+1+1) = s.nr 4+s.nm (s.nr 16+(3*row+3))
          congr 2
          rw [hRaw]
          omega
        obtain ⟨lNat,lReal⟩ := layout.vertex_read hn hu
        obtain ⟨rNat,_⟩ := layout.vertex_read hn hv
        have hInput : s.nm raw = (packedOutputRow child row).id := by
          change s.nm raw = s.nm (s.nr 16+(3*row+1))
          rw [hRaw]
        have hWeight : s.rm (s.nr 16+row) = (packedOutputRow child row).weight := rfl
        have fId : u.nm head = s.nm raw := by
          rw [hnm]
          simp [Function.update_of_ne (by omega : head ≠ head+1+1)]
        have fU : u.nm (head+1) = s.nm left := by
          rw [hnm]
          simp [Function.update_of_ne (by omega : head+1 ≠ head+1+1)]
        have fV : u.nm (head+1+1) = s.nm right := by rw [hnm,Function.update_self]
        have fW : u.rm row = s.rm left*s.rm (s.nr 16+row) := by rw [hrm,Function.update_self]
        have hU := fU.trans (by rw [hLeft,lNat])
        have hV := fV.trans (by rw [hRight,rNat])
        have hW := fW.trans (by rw [hLeft,lReal,hWeight])
        have h₂ : head+1 = 3*row+2 := by omega
        have h₃ : head+1+1 = 3*row+3 := by omega
        rw [hHead] at fId
        rw [h₂] at hU
        rw [h₃] at hV
        unfold packedOutputRow
        rw [fId.trans hInput,hU,hV,hW]
        rfl
    · rw [if_neg hInside] at effect
      refine legalRowMirror_frame hm (fun i hi => hNat i ?_) (fun i hi => hReal i ?_)
        (fun j _ => congrFun effect.1 j) (fun j _ => congrFun effect.2 j)
      · cases hField : field
        · right
          have hb : ¬a ≤ 3*m := by
            simpa only [hField,Bool.false_eq_true,if_false,layout.naturalOutputEnd] using hInside
          change i ≠ a
          omega
        · exact Or.inl rfl
      · cases hField : field
        · exact Or.inl rfl
        · right
          have hb : ¬a < m := by simpa only [hField,if_true,layout.capacity] using hInside
          change i ≠ a
          omega

theorem weightLiftProgram_store_hook_run (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (field : Bool) (address value : ℕ) {pc : ℕ}
    (hf : child[pc]? = some (.core (childMemoryOp field true address value)))
    (hp : s.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child pc+2)
    (hd : s.done = false) (hh : s.machine.halted = false) :
    let a := {s.machine with pc := 0}
    let ticks := mirrorStoreTicks a field address
    let result := (arithmeticStep (mirrorStoreCore field address))^[ticks] a
    (onlineStep (weightLiftProgram r child) n m r T ε G false S ω)^[ticks] s =
      {s with
        machine := {result with pc := childEntry (weightLiftInit r).length weightWrapperHooks child (pc+1)}
        work := s.work+ticks} := by
  obtain ⟨leading,trailing,hstart,hend,hprog⟩ :=
    compileChildProgram_storeMirror (weightLiftInit r) weightUpdateAdapter child field address value hf
  let a := {s.machine with pc := 0}
  let ticks := mirrorStoreTicks a field address
  let result := (arithmeticStep (mirrorStoreCore field address))^[ticks] a
  obtain ⟨hpc,hlive,_⟩ := mirrorStore_run a field address rfl hh
  have hRun := onlineCore_run r n m T (weightLiftProgram r child) ε G S ω leading trailing
    (mirrorStoreCore field address) hprog s ticks (hp.trans hstart.symm) hd hlive
  dsimp only at hRun ⊢
  rw [hRun]
  have hEnd : leading.length+result.pc = childEntry (weightLiftInit r).length weightWrapperHooks child (pc+1) :=
    (congrArg (leading.length+·) hpc).trans hend.symm
  rw [hEnd]

set_option maxHeartbeats 900000 in
theorem weightLiftProgram_store_step (r n m T K g : ℕ) (child : OnlineProgram)
    (ε lower ratio : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (field : Bool) (address value : ℕ) {pc : ℕ} (hn : 0 < n)
    (hf : child[pc]? = some (.core (childMemoryOp field true address value)))
    (hp : s.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child pc)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (layout : LiftedLayout s.machine n m K g lower ratio)
    (hm : LegalRowMirror n (n*K) m (fun k => lower*ratio^k)
      (virtualState s.machine pc) s.machine) :
    ∃ ticks, 1 ≤ ticks ∧ ticks ≤ 35 ∧
      let u := (onlineStep (weightLiftProgram r child) n m r T ε G false S ω)^[ticks] s
      u.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child (pc+1) ∧
      u.work = s.work+ticks ∧ u.done = false ∧ u.machine.halted = false ∧
      virtualState u.machine (pc+1) = arithmeticStep (onlineCoreCode child) (virtualState s.machine pc) ∧
      LiftedLayout u.machine n m K g lower ratio ∧
      LegalRowMirror n (n*K) m (fun k => lower*ratio^k) (virtualState u.machine (pc+1)) u.machine ∧
      (∀ a, 3*m < a → a < s.machine.nr 16 → u.machine.nm a = s.machine.nm a) ∧
      (∀ a, m ≤ a → a < s.machine.nr 16 → u.machine.rm a = s.machine.rm a) ∧
      (∀ j < 64, j ≠ 31 → (j = 4 ∨ 16 ≤ j) → u.machine.nr j = s.machine.nr j) ∧
      (∀ j, 2 < j → u.machine.rr j = s.machine.rr j) ∧
      u.G = s.G ∧ u.outputs = s.outputs ∧ u.history = s.history ∧ u.message = s.message := by
  let f := onlineStep (weightLiftProgram r child) n m r T ε G false S ω
  let a := {s.machine with pc := 0}
  let p := (arithmeticStep (childMemoryCode field true address value))^[2] a
  let afterStore := {s with machine := {p with pc := s.machine.pc+2}, work := s.work+2}
  have hStore : f^[2] s = afterStore :=
    compiled_memory_prefix (weightLiftInit r) weightWrapperHooks child field true address value hf
      n m r T ε G false S ω s hp hh hd
  obtain ⟨pPC,pLive,pNR,pRR,pNM,pRM⟩ := childStore_memory field address value a rfl hh
  have pMemN (j : ℕ) (hj : j < s.machine.nr 16) : p.nm j = s.machine.nm j := by
    rw [pNM]
    cases field
    · change Function.update s.machine.nm (s.machine.nr 16+s.machine.nr (childReg address))
        (s.machine.nr (childReg value)) j = s.machine.nm j
      exact Function.update_of_ne (by omega) _ _
    · rfl
  have pMemR (j : ℕ) (hj : j < s.machine.nr 16) : p.rm j = s.machine.rm j := by
    rw [pRM]
    cases field
    · rfl
    · change Function.update s.machine.rm (s.machine.nr 16+s.machine.nr (childReg address))
        (s.machine.rr (childReg value)) j = s.machine.rm j
      exact Function.update_of_ne (by omega) _ _
  have pReg (j : ℕ) (hj : j ≠ 31) : p.nr j = s.machine.nr j := by
    rw [pNR]
    exact Function.update_of_ne hj _ _
  let post := {afterStore.machine with pc := 0}
  have post16 : post.nr 16 = s.machine.nr 16 := pReg 16 (by decide)
  obtain ⟨_,_,_,_,_,_,hHigh⟩ := layout.memory_bounds
  have postLayout : LiftedLayout post n m K g lower ratio := by
    apply layout.frame
    · exact fun j hj => pReg j (by omega)
    · exact fun j _ _ => congrFun pRR j
    · intro j _ hj
      exact pMemN j (by omega)
    · intro j _ hj
      exact pMemR j (by omega)
  let before := virtualState s.machine pc
  have postMirror : LegalRowMirror n (n*K) m (fun k => lower*ratio^k) before post :=
    legalRowMirror_frame hm (fun _ _ => rfl) (fun _ _ => rfl)
      (fun j hj => pMemN j (by omega)) (fun j hj => pMemR j (by omega))
  have postNat (j : ℕ) (hj : field = true ∨ j ≠ post.nr (childReg address)) :
      (virtualState post (pc+1)).nm j = before.nm j := by
    change p.nm (post.nr 16+j) = s.machine.nm (s.machine.nr 16+j)
    rw [post16,pNM]
    cases hField : field
    · have hj' : j ≠ s.machine.nr (childReg address) := by
        have had := pReg (childReg address) (by unfold childReg; omega)
        change post.nr (childReg address) = s.machine.nr (childReg address) at had
        rwa [hField,Bool.false_eq_true,false_or,had] at hj
      have hAddr : s.machine.nr 16+j ≠ s.machine.nr 16+s.machine.nr (childReg address) :=
        fun h => hj' (Nat.add_left_cancel h)
      exact Function.update_of_ne hAddr _ _
    · rfl
  have postReal (j : ℕ) (hj : field = false ∨ j ≠ post.nr (childReg address)) :
      (virtualState post (pc+1)).rm j = before.rm j := by
    change p.rm (post.nr 16+j) = s.machine.rm (s.machine.nr 16+j)
    rw [post16,pRM]
    cases hField : field
    · rfl
    · have hj' : j ≠ s.machine.nr (childReg address) := by
        have had := pReg (childReg address) (by unfold childReg; omega)
        change post.nr (childReg address) = s.machine.nr (childReg address) at had
        rwa [hField,Bool.true_eq_false,false_or,had] at hj
      have hAddr : s.machine.nr 16+j ≠ s.machine.nr 16+s.machine.nr (childReg address) :=
        fun h => hj' (Nat.add_left_cancel h)
      exact Function.update_of_ne hAddr _ _
  let hTicks := mirrorStoreTicks post field address
  let result := (arithmeticStep (mirrorStoreCore field address))^[hTicks] post
  have hRun := weightLiftProgram_store_hook_run r n m T child ε G S ω afterStore field address value hf
    (by change s.machine.pc+2 = _; rw [hp]) hd pLive
  obtain ⟨_,hLive,_⟩ := mirrorStore_run post field address rfl pLive
  obtain ⟨hMemN,hMemR⟩ := mirrorStore_memoryFrame post field address rfl pLive postLayout
  obtain ⟨hRegN,hRegR⟩ := mirrorStore_registers post field address hTicks
  obtain ⟨hLayout,hVirtual⟩ := mirrorStore_virtualState_frame post field address (pc+1) rfl pLive postLayout
  have hMirror := mirrorStore_preserves_rows post before field address (pc+1) rfl pLive hn
    postLayout postMirror postNat postReal
  have hChild : virtualState post (pc+1) = arithmeticStep (onlineCoreCode child) before := by
    have hStep := (childMemoryCode_simulates field true address value a rfl hh).2
    have hFetch : (onlineCoreCode child)[pc]? = some (childMemoryOp field true address value) := by
      simp [onlineCoreCode,hf]
    have hpStep : virtualState post (pc+1) = {virtualState p 1 with pc := pc+1} := rfl
    have haStep : virtualState a 0 = {before with pc := 0} := rfl
    rw [hpStep,show virtualState p 1 = _ from hStep,haStep]
    cases field <;> simp [arithmeticStep,before,virtualState,childMemoryOp,hh,hFetch]
  have hCost : 2+hTicks ≤ 35 := by have := mirrorStoreTicks_le post field address; omega
  refine ⟨hTicks+2,by omega,by omega,?_⟩
  dsimp only
  have hTogether : (onlineStep (weightLiftProgram r child) n m r T ε G false S ω)^[hTicks+2] s =
      {afterStore with
        machine := {result with pc := childEntry (weightLiftInit r).length weightWrapperHooks child (pc+1)}
        work := afterStore.work+hTicks} := by
    change f^[hTicks+2] s = _
    rw [Function.iterate_add_apply,hStore]
    exact hRun
  rw [hTogether]
  refine ⟨rfl,?_,hd,hLive,hVirtual.trans hChild,?_,hMirror,?_,?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · change s.work+2+hTicks = s.work+(hTicks+2)
    omega
  · exact hLayout.frame (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · exact fun j hj hEnd => (hMemN j hj).trans (pMemN j hEnd)
  · exact fun j hj hEnd => (hMemR j hj).trans (pMemR j hEnd)
  · exact fun j _ hj hj' => (hRegN j (by omega)).trans (pReg j hj)
  · exact fun j hj => (hRegR j hj).trans (congrFun pRR j)

set_option maxHeartbeats 900000 in
theorem weightedReduction_dense_startup
    (r n m T K : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (classify : Edge → Fin K)
    (hn : 0 < n) (hm : n < m) (hε : 0 < ε) (hK : 0 < K)
    (hlow : (((max 2 (n : ℝ))^r)⁻¹) * (1+ε/2)^(K-1) ≤ (max 2 (n : ℝ))^r)
    (hhigh : (max 2 (n : ℝ))^r < (((max 2 (n : ℝ))^r)⁻¹) * (1+ε/2)^K)
    (hClassify : ∀ e ∈ G,
      (((max 2 (n : ℝ))^r)⁻¹) * (1+ε/2)^(classify e).val ≤ e.weight ∧
      e.weight < (((max 2 (n : ℝ))^r)⁻¹) * (1+ε/2)^((classify e).val+1)) :
    ∃ ticks ≤ r+80+4*n+9*m+17*K+7*(n*K)+G.length*(32+5*K),
      let u := interaction (weightedReductionProgram r child) n m r T ε G false S ω ticks
      let lower := (((max 2 (n : ℝ))^r)⁻¹)
      u.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child 0 ∧
      u.work = ticks ∧ u.done = false ∧ u.G = G ∧ u.outputs = [] ∧
      u.history = ([],[],[]) ∧ u.message = ([],[]) ∧
      virtualState u.machine 0 = ({} : ArithmeticState) ∧
      LiftedLayout u.machine n m K G.length lower (1+ε/2) ∧
      VirtualInitialBuffer u.machine (n*K) m (ε/2) (liftedInput n classify G) ∧
      VirtualUpdateBuffer u.machine ([],[]) ∧
      LegalRowMirror n (n*K) m (fun k => lower*(1+ε/2)^k) (virtualState u.machine 0) u.machine := by
  let P := weightedReductionProgram r child
  let f := onlineStep P n m r T ε G false S ω
  let initial : InteractionState := {G := G}
  let lower := (((max 2 (n : ℝ))^r)⁻¹)
  let ratio := 1+ε/2
  have hKpred : K-1+1 = K := by omega
  obtain ⟨t₀,t₀Bound,hA⟩ :=
    weightedReduction_dense_parameters r n m T child ε G S ω hn hm hε (K-1) hlow (by rwa [hKpred])
  dsimp only at hA
  generalize ha : interaction (weightedReductionProgram r child) n m r T ε G false S ω t₀ = a at hA
  change f^[t₀] initial = a at ha
  obtain ⟨apc,aw,ah,ad,a25,a32,a33,a41,a35,a36,a40,a45,anm,arm,aframe,aG,ao,ahi,amsg⟩ := hA
  have ak : a.machine.nr 33 = K := a33.trans hKpred
  let t₁ := 25+4*K
  have hregs := weightedReduction_layout_registers r n m T child ε G S ω a apc ah ad
  dsimp only at hregs
  rw [ak] at hregs
  generalize hb : (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[t₁] a = b at hregs
  change f^[t₁] a = b at hb
  obtain ⟨bpc,bw,bh,bd,b26,b27,b4,b34,b17,b21,b18,b22,b19,b20,b16,b23,b24,
    b25,b32,b33,b41,b42,bnm,brm,brr,bFrame,bG,bo,bhi,bmsg⟩ := hregs
  change b.machine.nr 25 = a.machine.nr 25 at b25
  change b.machine.nr 32 = a.machine.nr 32 at b32
  change b.machine.nr 33 = K at b33
  change b.machine.nr 41 = a.machine.nr 41 at b41
  change b.machine.nr 18 = b.machine.nr 17+b.machine.nr 21 at b18
  change b.machine.nr 19 = b.machine.nr 18+b.machine.nr 22 at b19
  change b.machine.nr 20 = b.machine.nr 19+4 at b20
  change b.machine.nr 16 = b.machine.nr 20+1 at b16
  have aM : a.machine.nr 25 = m := a25
  have aN : a.machine.nr 32 = n := a32
  have aGlen : a.machine.nr 41 = G.length := a41
  have bM := b25.trans aM
  have bN := b32.trans aN
  have bK := b33
  have bGlen := b41.trans aGlen
  have bb26 : b.machine.nr 26 = 3*m := b26.trans (congrArg (3*·) aM)
  have bb27 : b.machine.nr 27 = 3*m+1 := b27.trans (congrArg (fun M => 3*M+1) aM)
  have bb4 : b.machine.nr 4 = 6*m+2 := b4.trans (congrArg (fun M => 6*M+2) aM)
  have bb34 : b.machine.nr 34 = b.machine.nr 4+K*n := by
    exact b34.trans (by rw [aN])
  have bb17 : b.machine.nr 17 = b.machine.nr 34+K := b17
  have bRow : b.machine.nr 27+1+3*b.machine.nr 25 ≤ b.machine.nr 4 := by rw [bb27,bb4,bM]; omega
  have bClass : b.machine.nr 4+b.machine.nr 33*b.machine.nr 32 ≤ b.machine.nr 34 := by rw [bK,bN,bb34]
  let t₂ := (4+9*m)+(3+(4+7*n+4)*K+1)
  have htables := weightedReduction_layout_tables r n m T child ε G S ω b bpc bh bd bRow bClass
  dsimp only at htables
  rw [bM,bN,bK] at htables
  generalize hc : (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[t₂] b = c at htables
  change f^[t₂] b = c at hc
  obtain ⟨cpc,cw,ch,cd,cRows,cDir,cClass,cnm,crm,cnr,crr,cG,co,chi,cmsg⟩ := htables
  have hHeader := weightedReduction_writeInputHeader r n m T child ε G S ω c cpc ch cd
  dsimp only at hHeader
  generalize hd : (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[13] c = d at hHeader
  change f^[13] c = d at hd
  obtain ⟨dpc,dw,dh,dd,d46,d47,d48,d49,d50,d1,dnm,drm,drr,dnr,dG,dOut,dhi,dmsg⟩ := hHeader
  have dcNR (j : ℕ) (hj : 6 < j) (hc : j < 46 ∨ 50 < j) :
      d.machine.nr j = b.machine.nr j :=
    (dnr j (by omega) (by omega) hc).trans
      (cnr j (by omega) (by omega) (by omega) (by omega) (by omega))
  have cNR (j : ℕ) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hj2 : j ≠ 2) (hj3 : j ≠ 3) (hj6 : j ≠ 6) :
      c.machine.nr j = b.machine.nr j := cnr j hj0 hj1 hj2 hj3 hj6
  have c17 := cNR 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  have c18 := cNR 18 (by decide) (by decide) (by decide) (by decide) (by decide)
  have c25 := (cNR 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bM
  have c41 := (cNR 41 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bGlen
  have c42 : c.machine.nr 42 = n*K := by
    trans b.machine.nr 42
    · exact cNR 42 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact b42.trans (by rw [aN,Nat.mul_comm])
  have d17 := dcNR 17 (by decide) (Or.inl (by decide))
  have d18 := dcNR 18 (by decide) (Or.inl (by decide))
  have d34 := dcNR 34 (by decide) (Or.inl (by decide))
  have hNatCursor : d.machine.nr 46 = d.machine.nr 17+3 := by rw [d17,d46,c17]
  have hRealCursor : d.machine.nr 47 = d.machine.nr 18+1 := by rw [d18,d47,c18]
  have dNMLower (addr : ℕ) (h : addr < c.machine.nr 17) : d.machine.nm addr = c.machine.nm addr := by
    change d.machine.nm = _ at dnm
    rw [dnm]
    simp only [Function.update_of_ne (by omega : addr ≠ c.machine.nr 17+2),
      Function.update_of_ne (by omega : addr ≠ c.machine.nr 17+1),Function.update_of_ne (Nat.ne_of_lt h)]
  have dNMUpper (addr : ℕ) (h : c.machine.nr 17+3 ≤ addr) :
      d.machine.nm addr = c.machine.nm addr := by
    rw [dnm]
    simp only [Function.update_of_ne (by omega : addr ≠ c.machine.nr 17+2),
      Function.update_of_ne (by omega : addr ≠ c.machine.nr 17+1),
      Function.update_of_ne (by omega : addr ≠ c.machine.nr 17)]
  have dRMPreserve (addr : ℕ) (h : addr ≠ c.machine.nr 18) : d.machine.rm addr = c.machine.rm addr := by
    rw [drm]
    exact Function.update_of_ne h _ _
  have dLower : d.machine.rr 40 = lower :=
    (congrFun drr 40).trans ((crr 40 (by decide)).trans ((congrFun brr 40).trans a40))
  have dRatio : d.machine.rr 36 = ratio :=
    (congrFun drr 36).trans ((crr 36 (by decide)).trans ((congrFun brr 36).trans a36))
  have cAcc : c.machine.rr 45 = ε/2 :=
    (crr 45 (by decide)).trans ((congrFun brr 45).trans a45)
  have dOrder : d.machine.nm (d.machine.nr 17) = n*K := by
    rw [d17,← c17,dnm,c42]
    simp
  have dCap : d.machine.nm (d.machine.nr 17+1) = m := by
    rw [d17,← c17,dnm,c25]
    simp
  have dSize : d.machine.nm (d.machine.nr 17+2) = G.length := by
    rw [d17,← c17,dnm,c41]
    simp
  have dAcc : d.machine.rm (d.machine.nr 18) = ε/2 := by rw [d18,← c18,drm,cAcc,Function.update_self]
  have dRange : d.machine.nr 34+K ≤ d.machine.nr 46 := by rw [d34,hNatCursor,d17,bb17]; omega
  have dDir : ∀ j < K, d.machine.nm (d.machine.nr 34+j) = n*j := by
    intro j hj
    have ha : b.machine.nr 34+j < c.machine.nr 17 := by rw [c17,bb17]; omega
    rw [d34,dNMLower _ ha,Nat.mul_comm]
    exact cDir j hj
  have dNatLength : d.machine.nr 21 = 3*G.length+3 :=
    (dcNR 21 (by decide) (Or.inl (by decide))).trans (b21.trans (by rw [aGlen]))
  have dRealLength : d.machine.nr 22 = G.length+1 :=
    (dcNR 22 (by decide) (Or.inl (by decide))).trans (b22.trans (by rw [aGlen]))
  obtain ⟨t₃,t₃Bound,hE⟩ :=
    weightedReduction_scan_liftedInput r n m T K child ε (ε/2) G S ω d classify dpc dd dh d1
      ((dcNR 41 (by decide) (Or.inl (by decide))).trans bGlen) d50 d48 d49 hNatCursor hRealCursor
      dNatLength dRealLength dOrder dCap dSize dAcc (by rw [dLower]; positivity)
      (by rw [dRatio]; dsimp [ratio]; linarith) dRange dDir (by simpa only [dLower,dRatio] using hClassify)
  dsimp only at hE
  generalize he : (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[t₃] d = e at hE
  change f^[t₃] d = e at he
  obtain ⟨epc,ew,ed,eh,eInput,enm,erm,enr,err,eG,eo,ehi,emsg⟩ := hE
  let ticks := t₃+(13+(t₂+(t₁+t₀)))
  have hTicks : ticks ≤ r+80+4*n+9*m+17*K+7*(n*K)+G.length*(32+5*K) := by
    dsimp [ticks,t₂,t₁]
    have ht : (4+7*n+4)*K = 8*K+7*(n*K) := by ring
    rw [ht]
    omega
  have hRun : interaction (weightedReductionProgram r child) n m r T ε G false S ω ticks = e := by
    change f^[t₃+(13+(t₂+(t₁+t₀)))] initial = e
    rw [Function.iterate_add_apply f t₃ (13+(t₂+(t₁+t₀))),
      Function.iterate_add_apply f 13 (t₂+(t₁+t₀)), Function.iterate_add_apply f t₂ (t₁+t₀),
      Function.iterate_add_apply f t₁ t₀,ha,hb,hc,hd,he]
  have eNR (j : ℕ) (hj : 8 < j) (h37 : j ≠ 37) (h38 : j ≠ 38) (h39 : j ≠ 39)
      (hcursor : j < 46 ∨ 50 < j) :
      e.machine.nr j = b.machine.nr j :=
    (enr j (Or.inr hj) h37 h38 h39 hcursor).trans (dcNR j (by omega) hcursor)
  have eStable (j : ℕ) (hj : 16 ≤ j) (hj' : j ≤ 34) : e.machine.nr j = b.machine.nr j :=
    eNR j (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have e4 : e.machine.nr 4 = b.machine.nr 4 :=
    (enr 4 (Or.inl rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))).trans
      ((dnr 4 (by decide) (by decide) (Or.inl (by decide))).trans
        (cNR 4 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have eNatLow (addr : ℕ) (haddr : addr < b.machine.nr 17) :
      e.machine.nm addr = c.machine.nm addr := by
    have hc17 : addr < c.machine.nr 17 := by rwa [c17]
    have hd46 : addr < d.machine.nr 46 := by rw [hNatCursor,d17]; omega
    exact (enm addr (Or.inl hd46)).trans (dNMLower addr hc17)
  have eRealLow (addr : ℕ) (haddr : addr < b.machine.nr 18) :
      e.machine.rm addr = c.machine.rm addr := by
    have hc18 : addr ≠ c.machine.nr 18 := by rw [c18]; omega
    have hd47 : addr < d.machine.nr 47 := by rw [hRealCursor,d18]; omega
    exact (erm addr (Or.inl hd47)).trans (dRMPreserve addr hc18)
  have eChildNat (addr : ℕ) (haddr : e.machine.nr 16 ≤ addr) : e.machine.nm addr = 0 := by
    have hbase := eStable 16 (by decide) (by decide)
    change e.machine.nr 16 = b.machine.nr 16 at hbase
    rw [hbase] at haddr
    have h46 : d.machine.nr 46+3*G.length ≤ addr := by
      rw [hNatCursor,d17]
      have hl : b.machine.nr 21 = 3*G.length+3 := b21.trans (by rw [aGlen])
      omega
    exact (enm addr (Or.inr h46)).trans ((dNMUpper addr (by rw [c17]; omega)).trans
      ((cnm addr (Or.inr (by omega))).trans ((congrFun bnm addr).trans (congrFun anm addr))))
  have eChildReal (addr : ℕ) (haddr : e.machine.nr 16 ≤ addr) : e.machine.rm addr = 0 := by
    rw [eStable 16 (by decide) (by decide)] at haddr
    have h47 : d.machine.nr 47+G.length ≤ addr := by
      rw [hRealCursor,d18]
      have hl : b.machine.nr 22 = G.length+1 := b22.trans (by rw [aGlen])
      omega
    exact (erm addr (Or.inr h47)).trans ((dRMPreserve addr (by rw [c18]; omega)).trans
      ((crm addr (Or.inr (by omega))).trans ((congrFun brm addr).trans (congrFun arm addr))))
  have eVirtual : virtualState e.machine 0 = ({} : ArithmeticState) :=
    initialVirtualState_eq e.machine eh
      (fun j hj => (eNR j (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))).trans
        ((bFrame j hj).trans (aframe j hj).1))
      (fun j hj => (err j (by omega)).trans ((congrFun drr j).trans
        ((crr j (by omega)).trans ((congrFun brr j).trans (aframe j hj).2))))
      eChildNat eChildReal
  refine ⟨ticks,hTicks,?_⟩
  dsimp only
  rw [hRun]
  refine ⟨?_,?_,ed,eG.trans (dG.trans (cG.trans (bG.trans aG))),
    eo.trans (dOut.trans (co.trans (bo.trans ao))),
    ehi.trans (dhi.trans (chi.trans (bhi.trans ahi))),
    emsg.trans (dmsg.trans (cmsg.trans (bmsg.trans amsg))),eVirtual,?_,eInput,?_,?_⟩
  · exact epc.trans (by simp [childEntry])
  · change e.work = ticks
    rw [show e.work = d.work+t₃ from ew,show d.work = c.work+13 from dw,
      show c.work = b.work+t₂ from cw,show b.work = a.work+t₁ from bw,show a.work = t₀ from aw]
    dsimp only [ticks]
    omega
  · refine ⟨(eStable 25 (by decide) (by decide)).trans bM,
      (eStable 26 (by decide) (by decide)).trans bb26,(eStable 27 (by decide) (by decide)).trans bb27,
      e4.trans bb4,?_,?_,?_,?_,?_,?_,?_,?_,
      (err 40 (by decide)).trans dLower,(err 36 (by decide)).trans dRatio,?_,?_,?_⟩
    · rw [eStable 34 (by decide) (by decide),e4,bb34]
    · rw [eStable 17 (by decide) (by decide),eStable 34 (by decide) (by decide),bb17]
    · exact (eStable 21 (by decide) (by decide)).trans (b21.trans (by rw [aGlen]))
    · rw [eStable 18 (by decide) (by decide),eStable 17 (by decide) (by decide),
        eStable 21 (by decide) (by decide),b18]
    · exact (eStable 22 (by decide) (by decide)).trans (b22.trans (by rw [aGlen]))
    · rw [eStable 19 (by decide) (by decide),eStable 18 (by decide) (by decide),
        eStable 22 (by decide) (by decide),b19]
    · rw [eStable 20 (by decide) (by decide),eStable 19 (by decide) (by decide),b20]
    · rw [eStable 16 (by decide) (by decide),eStable 20 (by decide) (by decide),b16]
    · intro i hi j hj
      have ha : b.machine.nr 27+1+3*i+j < b.machine.nr 17 := by omega
      rw [eStable 27 (by decide) (by decide),eNatLow _ ha]
      exact cRows i hi j hj
    · intro k hk j hj
      rw [e4]
      let addr := b.machine.nr 4+k*n+j
      have ha : addr < b.machine.nr 34 := by
        dsimp [addr]
        rw [bb34]
        have hm := Nat.mul_le_mul_right n (show k+1 ≤ K by omega)
        rw [Nat.add_mul,one_mul] at hm
        omega
      have hC : c.machine.nm addr = j ∧ c.machine.rm addr = lower*ratio^k := by
        have h := cClass k hk j hj
        change c.machine.nm addr = _ ∧ c.machine.rm addr = _ at h
        exact ⟨h.1,h.2.trans (by rw [show b.machine.rr 35 = lower from (congrFun brr 35).trans a35,
          show b.machine.rr 36 = ratio from (congrFun brr 36).trans a36])⟩
      exact ⟨(eNatLow addr (by omega)).trans hC.1,(eRealLow addr (by omega)).trans hC.2⟩
    · intro k hk
      have ha : b.machine.nr 34+k < b.machine.nr 17 := by omega
      rw [eStable 34 (by decide) (by decide),eNatLow _ ha]
      exact cDir k hk
  · refine ⟨(eStable 23 (by decide) (by decide)).trans b23,(eStable 24 (by decide) (by decide)).trans b24,?_,?_⟩
    · simp
    · simp
  · apply legalRowMirror_zero
    · intro addr
      change e.machine.nm (e.machine.nr 16+addr) = 0
      exact eChildNat _ (Nat.le_add_right _ _)
    · intro addr
      change e.machine.rm (e.machine.nr 16+addr) = 0
      exact eChildReal _ (Nat.le_add_right _ _)
    · intro addr ha
      exact (eNatLow addr (by omega)).trans ((cnm addr (Or.inl (by omega))).trans
        ((congrFun bnm addr).trans (congrFun anm addr)))
    · intro addr ha
      exact (eRealLow addr (by omega)).trans ((crm addr (Or.inl (by omega))).trans
        ((congrFun brm addr).trans (congrFun arm addr)))

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-budgets.lean -/
section
set_option autoImplicit false
namespace AdaptiveRefresh.Main.Reduction

/-- One extra factor of log-capacity times inverse accuracy pays for the
number of geometric classes. The power of two pays for halving the accuracy. -/
def liftedSizeConstant (B : ResourceBounds) (D : ℝ) : ℝ :=
  1 + B.sizeConstant * D * 2 ^ B.sizeAccuracyExponent

def liftedSizeBounds (B : ResourceBounds) (D : ℝ) : ResourceBounds :=
  {B with
    sizeConstant := liftedSizeConstant B D
    sizeLogExponent := B.sizeLogExponent + 1
    sizeAccuracyExponent := B.sizeAccuracyExponent + 1}

theorem lifted_sizeBudget (B : ResourceBounds) (hB : PositiveBounds B)
    (n m K : ℕ) {ε D : ℝ} (hε : 0 < ε)
    (hK : (K : ℝ) ≤ D * logCapacity m * ε⁻¹) :
    sizeBudget B (n*K) m (ε/2) ≤ sizeBudget (liftedSizeBounds B D) n m ε := by
  have hL : 0 ≤ logCapacity m := by
    unfold logCapacity
    have : (1 : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
    linarith [Real.log_nonneg this]
  have hInv : (ε/2)⁻¹ = 2 * ε⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hs := hB.1
  simp only [sizeBudget, liftedSizeBounds, liftedSizeConstant, Nat.cast_mul, hInv,
    mul_pow, pow_succ]
  calc
    _ ≤ B.sizeConstant * ((n : ℝ) * (D * logCapacity m * ε⁻¹)) *
        logCapacity m ^ B.sizeLogExponent * (2 ^ B.sizeAccuracyExponent *
        ε⁻¹ ^ B.sizeAccuracyExponent) := by gcongr
    _ ≤ _ := by
      have hextra : 0 ≤ (n : ℝ) * logCapacity m ^ B.sizeLogExponent * logCapacity m *
          ε⁻¹ ^ B.sizeAccuracyExponent * ε⁻¹ := by positivity
      linarith only [hextra]

/-- Covers both kinds of work prefix: U is the initial input size or the
number of updates, and the second term pays for wrapper work on those inputs. -/
theorem absorb_lift_work (A C D U L x unit : ℝ) (p q : ℕ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hU : 0 ≤ U) (hL : 1 ≤ L) (hx : 1 ≤ x)
    (hunit : unit ≤ U * D * L * x) :
    A * (C * unit * L^p * (2*x)^q + U * D * L * x) ≤
      A * (C * 2^q + 1) * D * U * L^(p+1) * x^(q+1) := by
  have hscale : 1 ≤ L ^ p * x ^ q :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hx)
  have hcost : U*D*L*x ≤ U*D*L*x * (L^p*x^q) :=
    le_mul_of_one_le_right (by positivity) hscale
  have hmain : C * unit * L^p * (2*x)^q ≤ C * (U*D*L*x) * L^p * (2*x)^q := by
    gcongr
  calc
    _ ≤ A * (C * (U*D*L*x) * L^p * (2*x)^q + U*D*L*x * (L^p*x^q)) :=
      mul_le_mul_of_nonneg_left (add_le_add hmain hcost) hA
    _ = _ := by rw [pow_succ, pow_succ x, mul_pow]; ring

def weightedBounds (B : ResourceBounds) (A D : ℝ) : ResourceBounds :=
  {liftedSizeBounds B D with
    initConstant := A * (B.initConstant * 2 ^ B.initAccuracyExponent + 1) * D
    updateConstant := A * (B.updateConstant * 2 ^ B.updateAccuracyExponent + 1) * D
    initLogExponent := B.initLogExponent + 1
    initAccuracyExponent := B.initAccuracyExponent + 1
    updateLogExponent := B.updateLogExponent + 1
    updateAccuracyExponent := B.updateAccuracyExponent + 1}

theorem weightedBounds_pos (B : ResourceBounds) (hB : PositiveBounds B)
    {A D : ℝ} (hA : 0 < A) (hD : 0 < D) : PositiveBounds (weightedBounds B A D) := by
  obtain ⟨hs, hi, hu⟩ := hB
  dsimp [PositiveBounds, weightedBounds, liftedSizeBounds, liftedSizeConstant]
  exact ⟨by positivity, by positivity, by positivity⟩

private theorem weighted_factor_ge_one (m : ℕ) {D ε : ℝ} (hD : 1 ≤ D)
    (hε : 0 < ε) (he : ε ≤ 1) :
    1 ≤ logCapacity m ∧ 1 ≤ ε⁻¹ ∧ 1 ≤ D * logCapacity m * ε⁻¹ := by
  have hN : (1 : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  have hL : 1 ≤ logCapacity m := by unfold logCapacity; linarith [Real.log_nonneg hN]
  have hx : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr he
  exact ⟨hL, hx, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hL) hx⟩

theorem weighted_initBudget (B : ResourceBounds) (hB : PositiveBounds B)
    (n m K : ℕ) {A D ε : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D) (hε : 0 < ε) (he : ε ≤ 1)
    (hK : (K : ℝ) ≤ D * logCapacity m * ε⁻¹) :
    A * (initBudget B (n*K) m (ε/2) + ((n : ℝ)+m+1)*D*logCapacity m*ε⁻¹) ≤
      initBudget (weightedBounds B A D) n m ε := by
  obtain ⟨hL, hx, hf⟩ := weighted_factor_ge_one m hD hε he
  have hunit : (n : ℝ)*K + m + 1 ≤ ((n : ℝ)+m+1)*D*logCapacity m*ε⁻¹ := by
    have hfirst := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg n (α := ℝ))
    have hrest := mul_le_mul_of_nonneg_left hf (show 0 ≤ (m : ℝ)+1 by positivity)
    linarith only [hfirst, hrest]
  have ha := absorb_lift_work A B.initConstant D ((n : ℝ)+m+1) (logCapacity m) ε⁻¹ _
    B.initLogExponent B.initAccuracyExponent hA hB.2.1.le (by linarith) (by positivity)
    hL hx hunit
  have hhalf : (ε/2)⁻¹ = 2*ε⁻¹ := by rw [inv_div, div_eq_mul_inv]
  simpa only [initBudget, weightedBounds, Nat.cast_mul, hhalf] using ha

theorem weighted_updateBudget (B : ResourceBounds) (hB : PositiveBounds B)
    (m j : ℕ) {A D ε : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D) (hε : 0 < ε) (he : ε ≤ 1) :
    A * (updateBudget B m j (ε/2) + ((j : ℝ)+1)*D*logCapacity m*ε⁻¹) ≤
      updateBudget (weightedBounds B A D) m j ε := by
  obtain ⟨hL, hx, hf⟩ := weighted_factor_ge_one m hD hε he
  have hunit : (j : ℝ)+1 ≤ ((j : ℝ)+1)*D*logCapacity m*ε⁻¹ := by
    have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ (j : ℝ)+1 by positivity)
    linarith only [hh]
  have ha := absorb_lift_work A B.updateConstant D ((j : ℝ)+1) (logCapacity m) ε⁻¹ _
    B.updateLogExponent B.updateAccuracyExponent hA hB.2.2.le (by linarith) (by positivity)
    hL hx hunit
  have hhalf : (ε/2)⁻¹ = 2*ε⁻¹ := by rw [inv_div, div_eq_mul_inv]
  simpa only [updateBudget, weightedBounds, hhalf] using ha

/-- In the exact-storage branch a linear initialization and constant cost
per update fit the same budgets as the lifted branch. -/
theorem weighted_exact_budgets (B : ResourceBounds) (hB : PositiveBounds B)
    (n m j : ℕ) {A D ε : ℝ} (hA : 1 ≤ A) (hD : 1 ≤ D) (hp : 0 < ε) (he : ε ≤ 1) :
    (n : ℝ) ≤ sizeBudget (weightedBounds B A D) n m ε ∧
    A*((n : ℝ)+m+1) ≤ initBudget (weightedBounds B A D) n m ε ∧
    A*((j : ℝ)+1) ≤ updateBudget (weightedBounds B A D) m j ε := by
  obtain ⟨hL, hx, hf⟩ := weighted_factor_ge_one m hD hp he
  have hB' := hB
  obtain ⟨hs, hi, hu⟩ := hB'
  have hsize : 1 ≤ liftedSizeConstant B D := by
    unfold liftedSizeConstant
    have hD' : 0 ≤ D := by linarith
    have hc : 0 ≤ B.sizeConstant*D*2^B.sizeAccuracyExponent := by positivity
    linarith
  have hunit (u : ℝ) (hu' : 0 ≤ u) : u ≤ u*D*logCapacity m*ε⁻¹ := by
    simpa only [← mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hf hu'
  have hhalf : 0 ≤ (ε/2)⁻¹ := by positivity
  have hlog : 0 ≤ logCapacity m := by linarith
  refine ⟨?_, ?_, ?_⟩
  · change (n : ℝ) ≤ liftedSizeConstant B D * n * logCapacity m ^ (B.sizeLogExponent+1) *
      ε⁻¹ ^ (B.sizeAccuracyExponent+1)
    calc
      (n : ℝ) = 1 * n * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> first | assumption | apply one_le_pow₀ <;> assumption
  · apply le_trans _ (weighted_initBudget B hB n m 0 (by linarith : 0 ≤ A) hD hp he
      (by simpa only [Nat.cast_zero] using (zero_le_one.trans hf)))
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have hchild : 0 ≤ initBudget B (n*0) m (ε/2) := by unfold initBudget; positivity
    linarith only [hchild, hunit ((n : ℝ)+m+1) (by positivity)]
  · apply le_trans _ (weighted_updateBudget B hB m j (by linarith : 0 ≤ A) hD hp he)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have hchild : 0 ≤ updateBudget B m j (ε/2) := by unfold updateBudget; positivity
    linarith only [hchild, hunit ((j : ℝ)+1) (by positivity)]

/-- Budget the lifted initialization using one class for every usable
threshold, with at most m classified input edges. -/
theorem weighted_init_overhead (r n m K g : ℕ) (hK : 1 ≤ K) (hg : g ≤ m) :
    r+80+4*n+9*m+17*K+7*(n*K)+g*(32+5*K) ≤ 100*(r+1)*(n+m+1)*K := by
  have hmul (a : ℕ) : a ≤ a*K := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hK
  have hs : g*(32+5*K) ≤ m*(32+5*K) := Nat.mul_le_mul_right _ hg
  have hm : m*(32+5*K) = 32*m+5*(m*K) := by ring
  rw [hm] at hs
  have hbase : (r+97)*K = r*K+97*K := Nat.add_mul r 97 K
  have hconst : 80 ≤ 80*K := hmul 80
  have hr := hmul r
  have hn := hmul n
  have hm' := hmul m
  calc
    _ ≤ (r+97)*K+11*(n*K)+46*(m*K) := by
      rw [hbase]
      omega
    _ ≤ (r+100)*K+(r+100)*(n*K)+(r+100)*(m*K) := by
      have h1 := Nat.mul_le_mul_right K (show r+97 ≤ r+100 by omega)
      have h2 := Nat.mul_le_mul_right (n*K) (show 11 ≤ r+100 by omega)
      have h3 := Nat.mul_le_mul_right (m*K) (show 46 ≤ r+100 by omega)
      omega
    _ = (r+100)*(n+m+1)*K := by ring
    _ ≤ _ := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (n+m+1) (by omega))

end AdaptiveRefresh.Main.Reduction
end

/- ExactStorageUpdateBlock.lean -/
section
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

theorem exactDeleteMemory_preserves_index (nm : ℕ → ℕ) (base id j : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1) (hj : j < nm 0)
    (hdict : ∀ i < nm 0, nm (base + nm (3 * i + 1)) = i + 1) :
    ∀ i < exactDeleteMemory nm base id 0,
      exactDeleteMemory nm base id (base + exactDeleteMemory nm base id (3 * i + 1)) = i + 1 := by
  intro i hi
  rw [exactDeleteMemory_count] at hi
  have hi' : i < nm 0 := by omega
  have hl : nm 0 - 1 < nm 0 := by omega
  have hcell := exactDeleteMemory_output_cells nm base id j i 0 hbase hpos hj hi (by decide)
  simp only [Nat.add_zero] at hcell
  rw [hcell, exactDeleteMemory_dictionary nm base id j _ hbase hpos hj]
  by_cases hij : i = j
  · simp [hij]
  · have hne : nm (3 * i + 1) ≠ nm (3 * (nm 0 - 1) + 1) := by
      intro heq
      have ha := hdict i hi'
      have hb := hdict (nm 0 - 1) hl
      rw [heq, hb] at ha
      omega
    simp [hij, hne, hdict i hi']

end AdaptiveRefresh.Main
end

/- weighted-reduction-sparse-run.lean -/
section
set_option autoImplicit false
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.Reduction

/-- A delivered update preserves the graph invariants used by packed storage. -/
theorem weightedDeliver_valid {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (hg : ValidGraph n G) (hm : G.length ≤ m) (h : deliver n m r false G msg = some G') :
    ValidGraph n G' ∧ G'.length ≤ m := by
  classical
  unfold deliver at h
  split at h
  · dsimp only at h
    split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      exact ⟨ok.2.1, ok.2.2.1⟩
    · contradiction
  · split at h
    · obtain rfl := Option.some.inj h
      refine ⟨⟨?_, fun e he => hg.2 e (List.mem_of_mem_filter he)⟩,
        (List.length_filter_le _ _).trans hm⟩
      exact ((List.filter_sublist (l := G)).map Edge.id).nodup hg.1
    · contradiction
  · contradiction

theorem weightedDeliver_cases {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m r false G msg = some G') :
    (∃ e : Edge, msg = ([0,e.id,e.u,e.v],[e.weight]) ∧ G' = G ++ [e]) ∨
      (∃ id, msg = ([1,id],[]) ∧ (∃ e ∈ G, e.id = id) ∧
        G' = G.filter (fun e => e.id ≠ id)) := by
  classical
  unfold deliver at h
  split at h
  · dsimp only at h
    split at h
    · rename_i id u v w _
      exact Or.inl ⟨⟨id,u,v,w⟩,rfl,(Option.some.inj h).symm⟩
    · contradiction
  · split at h
    · rename_i id he
      exact Or.inr ⟨id,rfl,he,(Option.some.inj h).symm⟩
    · contradiction
  · contradiction

private theorem dispatch_steps (P : OnlineProgram) (r n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ)
    (h0 : P[0]? = some (.core (.natConst 0 0)))
    (h1 : P[1]? = some (.inputNat 32 0))
    (h2 : P[2]? = some (.core (.natConst 1 1)))
    (h3 : P[3]? = some (.inputNat 25 1))
    (h4 : P[4]? = some (.core (.natBranch 32 0 6 5)))
    (h5 : P[5]? = some (.core (.natBranch 25 32 6 95))) :
    let ticks := if n = 0 then 5 else 6
    let q := interaction P n m r T ε G false S ω ticks
    q.machine.pc = (if n = 0 ∨ m ≤ n then 6 else 95) ∧ q.work = ticks ∧
      q.done = false ∧ q.machine.halted = false ∧ q.G = G ∧ q.outputs = [] ∧
      q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m := by
  by_cases hn : n = 0
  · subst n
    simp [interaction, Function.iterate_succ_apply', onlineStep, arithmeticStep,
      List.getElem?_map, initialNatInput, h0,h1,h2,h3,h4]
  · have hn' : ¬n ≤ 0 := by omega
    by_cases hm : m ≤ n <;>
      simp [interaction, Function.iterate_succ_apply', onlineStep, arithmeticStep,
        List.getElem?_map, initialNatInput, h0,h1,h2,h3,h4,h5, hn, hn', hm]

theorem weighted_dispatch (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) :
    let ticks := if n = 0 then 5 else 6
    let q := interaction (weightedReductionProgram r child) n m r T ε G false S ω ticks
    q.machine.pc = (if n = 0 ∨ m ≤ n then 6 else 95) ∧ q.work = ticks ∧
      q.done = false ∧ q.machine.halted = false ∧ q.G = G ∧ q.outputs = [] ∧
      q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m :=
  dispatch_steps (weightedReductionProgram r child) r n m T ε G S ω rfl rfl rfl rfl rfl rfl

/-- Initialize the ID dictionary base and the three input cursors before
copying any original edges. Registers above 19 survive the packed kernels. -/
private theorem exact_setup_steps (P : OnlineProgram) (r n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = 6)
    (hh : s.machine.halted = false) (hd : s.done = false)
    (h6 : P[6]? = some (.core (.natConst 0 0)))
    (h7 : P[7]? = some (.core (.natConst 1 1)))
    (h8 : P[8]? = some (.inputNat 25 1))
    (h9 : P[9]? = some (.core (.natConst 7 2)))
    (h10 : P[10]? = some (.inputNat 41 7))
    (h11 : P[11]? = some (.core (.natAdd 2 25 25)))
    (h12 : P[12]? = some (.core (.natAdd 2 2 25)))
    (h13 : P[13]? = some (.core (.natAdd 2 2 1)))
    (h14 : P[14]? = some (.core (.natConst 48 3)))
    (h15 : P[15]? = some (.core (.natConst 49 1)))
    (h16 : P[16]? = some (.core (.natConst 50 0))) :
    let u := (onlineStep P n m r T ε G false S ω)^[11] s
    u.machine.pc = 17 ∧ u.work = s.work+11 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 0 = 0 ∧ u.machine.nr 1 = 1 ∧ u.machine.nr 2 = 3*m+1 ∧
    u.machine.nr 41 = G.length ∧ u.machine.nr 48 = 3 ∧ u.machine.nr 49 = 1 ∧ u.machine.nr 50 = 0 ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.outputs = s.outputs ∧
    u.G = s.G ∧ u.history = s.history := by
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    initialNatInput, hd, hh, hp, h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16] <;> omega

theorem weighted_exact_setup (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = 6)
    (hh : s.machine.halted = false) (hd : s.done = false) :
    let P := weightedReductionProgram r child
    let u := (onlineStep P n m r T ε G false S ω)^[11] s
    u.machine.pc = 17 ∧ u.work = s.work+11 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 0 = 0 ∧ u.machine.nr 1 = 1 ∧ u.machine.nr 2 = 3*m+1 ∧
    u.machine.nr 41 = G.length ∧ u.machine.nr 48 = 3 ∧ u.machine.nr 49 = 1 ∧ u.machine.nr 50 = 0 ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.outputs = s.outputs ∧
    u.G = s.G ∧ u.history = s.history :=
  exact_setup_steps (weightedReductionProgram r child) r n m T ε G S ω s hp hh hd
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The delivery predicate may end the game early, but every call to the
yield instruction appends its snapshot and charges exactly one unit. -/
theorem weightedYield_append (P : OnlineProgram) (n m r T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hy : P[s.machine.pc]? = some .yield) :
    let u := onlineStep P n m r T ε G false S ω s
    u.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work+1⟩] ∧
    u.work = s.work+1 ∧ u.machine = {s.machine with pc := s.machine.pc+1} ∧
    (u.done = true ∨ ∃ msg, deliver n m r false s.G msg = some u.G ∧ u.message = msg) := by
  classical
  simp only [onlineStep, hd, hh, Bool.false_eq_true, or_self, if_false, hy]
  split
  · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩
  · split
    · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩
    · rename_i he
      exact ⟨rfl,rfl,rfl,Or.inr ⟨_,he,rfl⟩⟩

/-- The exact branch reads the tag and edge identifier using the two
fixed update offsets, then dispatches to the packed update block. -/
theorem weighted_exact_update_dispatch (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 43) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1)
    (tag id : ℕ) (hmsg : s.message.1.take 2 = [tag,id]) :
    let P := weightedReductionProgram r child
    let u := (onlineStep P n m r T ε G false S ω)^[3] s
    u = {s with
      work := s.work+3
      machine := {s.machine with
        pc := if tag = 0 then 46 else 66
        nr := Function.update (Function.update s.machine.nr 10 tag) 3 id}} := by
  have h43 : (weightedReductionProgram r child)[43]? = some (.updateNat 10 0) := rfl
  have h44 : (weightedReductionProgram r child)[44]? = some (.updateNat 3 1) := rfl
  have h45 : (weightedReductionProgram r child)[45]? =
      some (.core (.natBranch 10 0 46 66)) := rfl
  have htag : s.message.1[0]? = some tag := by
    have h := congrArg (fun l : List ℕ => l[0]?) hmsg
    simpa [List.getElem?_take] using h
  have hid : s.message.1[1]? = some id := by
    have h := congrArg (fun l : List ℕ => l[1]?) hmsg
    simpa [List.getElem?_take] using h
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    hp, hd, hh, h0, h1, htag, hid, h43, h44, h45]

theorem weighted_exact_reads_row (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (i : Fin G.length)
    (hp : s.machine.pc = 17) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1) (hN : s.machine.nr 41 = G.length)
    (hNat : s.machine.nr 48 = 3*i.val+3) (hReal : s.machine.nr 49 = i.val+1)
    (hIndex : s.machine.nr 50 = i.val) :
    let P := weightedReductionProgram r child
    let u := (onlineStep P n m r T ε G false S ω)^[9] s
    u.machine.pc = 26 ∧ u.work = s.work+9 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      u.done = false ∧ u.machine.halted = false ∧
      u.machine.nr 3 = G[i].id ∧ u.machine.nr 8 = G[i].u ∧ u.machine.nr 9 = G[i].v ∧
      u.machine.rr 0 = G[i].weight ∧ u.machine.nr 48 = 3*(i.val+1)+3 ∧
      u.machine.nr 49 = i.val+2 ∧ u.machine.nr 50 = i.val ∧
      u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
      u.machine.nr 0 = s.machine.nr 0 ∧ u.machine.nr 1 = 1 ∧
      u.machine.nr 2 = s.machine.nr 2 ∧ u.machine.nr 41 = G.length := by
  let P := weightedReductionProgram r child
  have h17 : P[17]? = some (.core (.natBranch 41 50 42 18)) := rfl
  have h18 : P[18]? = some (.inputNat 3 48) := rfl
  have h19 : P[19]? = some (.core (.natAdd 48 48 1)) := rfl
  have h20 : P[20]? = some (.inputNat 8 48) := rfl
  have h21 : P[21]? = some (.core (.natAdd 48 48 1)) := rfl
  have h22 : P[22]? = some (.inputNat 9 48) := rfl
  have h23 : P[23]? = some (.core (.natAdd 48 48 1)) := rfl
  have h24 : P[24]? = some (.inputReal 0 49) := rfl
  have h25 : P[25]? = some (.core (.natAdd 49 49 1)) := rfl
  dsimp only [P] at h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨hid, hu, hv, hw⟩ := weighted_input_fields n m ε G i
  have hNext := not_le.mpr i.isLt
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    hp, hd, hh, hone, hN, hNat, hReal, hIndex, hNext,
    h17,h18,h19,h20,h21,h22,h23,h24,h25, hid, hu, hv, hw, Nat.add_assoc] <;> omega

/-- The two copies of packed insertion run with identical semantics, one
while reading the initial graph and one after a delivered insertion. -/
theorem weighted_exact_insert_block (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (entry : ℕ)
    (he : entry = 26 ∨ entry = 51) (hp : s.machine.pc = entry)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (e : Edge) (hid : s.machine.nr 3 = e.id) (hu : s.machine.nr 8 = e.u)
    (hv : s.machine.nr 9 = e.v) (hw : s.machine.rr 0 = e.weight)
    (hcap : s.machine.nm 0 + 1 ≤ m) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[14] s
    u.machine.pc = entry+14 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+14 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      readOutput u.machine = readOutput s.machine ++ [e] ∧
      (∀ id, u.machine.nm ((3*m+1)+id) =
        if id = e.id then s.machine.nm 0+1 else s.machine.nm ((3*m+1)+id)) ∧
      (∀ i, i ≤ 3 ∨ 11 < i → u.machine.nr i = s.machine.nr i) := by
  let P := weightedReductionProgram r child
  let leading := P.take entry
  let trailing := P.drop (entry+14)
  have hlength : leading.length = entry := by
    rcases he with rfl | rfl <;> rfl
  have hprogram : embedCoreBlock leading packedWeightedInsert trailing = P := by
    rcases he with rfl | rfl <;> rfl
  let localState := {s with machine := {s.machine with pc := 0}}
  let result := (arithmeticStep packedWeightedInsert)^[14] localState.machine
  have ⟨hpc, hhalt, hout, hdict, hreg, _⟩ :=
    packedInsert_liveState localState.machine rfl hh h0 h1 (3*m+1) hb e hid hu hv hw (by
      change 3*(s.machine.nm 0+1) < 3*m+1
      omega)
  have run := embedCoreBlock_liveRun leading packedWeightedInsert trailing n m r T ε G false
    S ω localState 14 hd hhalt
  rw [hprogram] at run
  change (onlineStep P n m r T ε G false S ω)^[14]
    {s with machine := {s.machine with pc := leading.length+0}} =
    {s with machine := {result with pc := leading.length+result.pc}, work := s.work+14} at run
  have hstart : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    cases s
    congr 1
    rw [hlength, Nat.add_zero, ← hp]
  rw [hstart] at run
  dsimp only
  rw [run]
  exact ⟨by rw [hlength, hpc], hd, hhalt, rfl, rfl, rfl, hout, hdict, hreg⟩

/-- After an initial copy the scan advances its edge counter and returns
to the loop header. The packed output and the dictionary remain accessible. -/
theorem weighted_exact_advance_scan (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 40) (hd : s.done = false) (hh : s.machine.halted = false)
    (h1 : s.machine.nr 1 = 1) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[2] s
    u = {s with
      work := s.work+2
      machine := {s.machine with
        pc := 17
        nr := Function.update s.machine.nr 50 (s.machine.nr 50+1)}} := by
  have h40 : (weightedReductionProgram r child)[40]? =
      some (.core (.natAdd 50 50 1)) := rfl
  have h41 : (weightedReductionProgram r child)[41]? = some (.core (.jump 17)) := rfl
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    hp, hd, hh, h1, h40, h41, Nat.add_assoc]

/-- The dictionary is needed only on live IDs. Delivery provides the
membership witness before the program attempts a deletion. -/
def WeightedPackedIndex (base : ℕ) (s : ArithmeticState) : Prop :=
  ∀ i < s.nm 0, s.nm (base+s.nm (3*i+1)) = i+1

private theorem weightedPacked_getId (s : ArithmeticState) {i : ℕ} (hi : i < s.nm 0) :
    ((readOutput s)[i]?).map Edge.id = some (s.nm (3*i+1)) := by
  simp [readOutput, hi]

theorem weightedPacked_find {base : ℕ} {s : ArithmeticState} {G : Graph} {id : ℕ}
    (hIndex : WeightedPackedIndex base s) (hOutput : (readOutput s).Perm G)
    (hLive : ∃ e ∈ G, e.id = id) :
    ∃ i < s.nm 0, s.nm (base+id) = i+1 ∧ ((readOutput s)[i]?).map Edge.id = some id := by
  obtain ⟨e, he, hID⟩ := hLive
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hOutput.mem_iff.mpr he)
  have hlen : (readOutput s).length = s.nm 0 := by simp [readOutput]
  have hir : i < s.nm 0 := by
    rw [← hlen]
    by_contra! hlo
    rw [List.getElem?_eq_none hlo] at hi
    contradiction
  have he' : ((readOutput s)[i]?).map Edge.id = some id := by simp [hi,hID]
  have hraw := Option.some.inj ((weightedPacked_getId s hir).symm.trans he')
  exact ⟨i, hir, hraw ▸ hIndex i hir, he'⟩

theorem weightedPacked_insertIndex {base : ℕ} {s u : ArithmeticState} {e : Edge}
    (hIndex : WeightedPackedIndex base s) (hFresh : e.id ∉ (readOutput s).map Edge.id)
    (hOutput : readOutput u = readOutput s ++ [e])
    (hDict : ∀ id, u.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)) :
    WeightedPackedIndex base u := by
  have hLen (p : ArithmeticState) : (readOutput p).length = p.nm 0 := by simp [readOutput]
  have hu : u.nm 0 = s.nm 0+1 := by
    simpa [hLen] using congrArg List.length hOutput
  intro i hi
  by_cases hp : i < s.nm 0
  · have hsrc : ((readOutput u)[i]?).map Edge.id = ((readOutput s)[i]?).map Edge.id := by
      rw [hOutput, List.getElem?_append_left (by simpa only [hLen] using hp)]
    have heq := Option.some.inj ((weightedPacked_getId u hi).symm.trans
      (hsrc.trans (weightedPacked_getId s hp)))
    have hne : s.nm (3*i+1) ≠ e.id := by
      intro hsame
      apply hFresh
      apply List.mem_iff_getElem?.mpr
      exact ⟨i, by rw [List.getElem?_map, weightedPacked_getId s hp, hsame]⟩
    rw [heq, hDict, if_neg hne]
    exact hIndex i hp
  · have heq : i = s.nm 0 := by omega
    subst i
    have hs : ((readOutput u)[s.nm 0]?).map Edge.id = some e.id := by
      rw [hOutput, List.getElem?_append_right (by simp [hLen]), hLen, Nat.sub_self]
      rfl
    have hid := Option.some.inj ((weightedPacked_getId u hi).symm.trans hs)
    rw [hid, hDict, if_pos rfl]

theorem weightedPacked_deleteIndex {base id slot : ℕ} {s u : ArithmeticState}
    (hIndex : WeightedPackedIndex base s) (hbase : 3*s.nm 0 < base)
    (hpos : s.nm (base+id) = slot+1) (hslot : slot < s.nm 0)
    (hnm : u.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0)
    (hout : (readOutput u).Perm ((readOutput s).filter fun e => e.id ≠ id)) :
    WeightedPackedIndex base u := by
  have hzero : u.nm 0 = exactDeleteMemory s.nm base id 0 := by
    rw [hnm, Function.update_of_ne (by omega)]
  have hcount : u.nm 0 = s.nm 0-1 := hzero.trans (exactDeleteMemory_count _ _ _)
  intro i hi
  have hrow : u.nm (3*i+1) = exactDeleteMemory s.nm base id (3*i+1) := by
    rw [hnm, Function.update_of_ne (by omega)]
  have hne : u.nm (3*i+1) ≠ id := by
    intro heq
    have hlt : i < (readOutput u).length := by simpa [readOutput] using hi
    let e := (readOutput u)[i]
    have hmem : e ∈ (readOutput s).filter (fun e => e.id ≠ id) :=
      hout.mem_iff.mp (List.getElem_mem hlt)
    have hID : e.id = id := by
      have h := weightedPacked_getId u hi
      simpa [List.getElem?_eq_getElem hlt, e, heq] using h
    have hne' := (List.mem_filter.mp hmem).2
    simp [hID] at hne'
  have hgoal : u.nm (base+u.nm (3*i+1)) =
      exactDeleteMemory s.nm base id (base+exactDeleteMemory s.nm base id (3*i+1)) := by
    calc
      _ = exactDeleteMemory s.nm base id (base+u.nm (3*i+1)) :=
        (congrFun hnm _).trans (by rw [Function.update_of_ne (by omega)])
      _ = _ := by rw [hrow]
  rw [hgoal]
  exact exactDeleteMemory_preserves_index s.nm base id slot hbase hpos hslot hIndex i
    (by simpa only [← hzero] using hi)

/-- A live deletion first copies the packed tail over the removed row and
then clears the removed identifier from the dictionary. -/
theorem weighted_exact_delete_block (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 66) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (id : ℕ) (hid : s.machine.nr 3 = id) (hlen : s.machine.nm 0 ≤ m)
    (slot : ℕ) (hslot : slot < s.machine.nm 0)
    (hpos : s.machine.nm (3*m+1+id) = slot+1)
    (hID : ((readOutput s.machine)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s.machine).map Edge.id).Nodup) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[28] s
    u.machine.pc = 94 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+28 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      (readOutput u.machine).Perm ((readOutput s.machine).filter fun e => e.id ≠ id) ∧
      u.machine.nm = Function.update (exactDeleteMemory s.machine.nm (3*m+1) id) (3*m+1+id) 0 ∧
      (∀ i, i ≤ 3 ∨ 19 < i → u.machine.nr i = s.machine.nr i) := by
  let P := weightedReductionProgram r child
  let leading := P.take 66
  let trailing := P.drop 94
  have hlength : leading.length = 66 := rfl
  have hprogram : embedCoreBlock leading packedWeightedDelete trailing = P := rfl
  let localState := {s with machine := {s.machine with pc := 0}}
  let result := (arithmeticStep packedWeightedDelete)^[28] localState.machine
  obtain ⟨hpc, hhalt, hnm, hrm, hregs⟩ :=
    packedDelete_liveState localState.machine rfl hh h0 h1 (3*m+1) id hb hid
  have run := embedCoreBlock_liveRun leading packedWeightedDelete trailing n m r T ε G false
    S ω localState 28 hd hhalt
  rw [hprogram] at run
  change (onlineStep P n m r T ε G false S ω)^[28]
    {s with machine := {s.machine with pc := leading.length+0}} =
    {s with machine := {result with pc := leading.length+result.pc}, work := s.work+28} at run
  have hstart : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    cases s
    congr 1
    rw [hlength, Nat.add_zero, ← hp]
  rw [hstart] at run
  have hbase : 3*s.machine.nm 0 < 3*m+1 := by omega
  have hcanonical := packedWeightedDelete_perm s.machine (3*m+1) id slot hbase hpos hslot hID hnd
  let canonical := (arithmeticStep packedWeightedDelete)^[28]
    {nr := exactDeleteRegisters (3*m+1) id, nm := s.machine.nm, rm := s.machine.rm}
  have hc := packedWeightedDelete_correct s.machine.nm s.machine.rm (3*m+1) id
  have hout : readOutput result = readOutput canonical := by
    unfold readOutput
    rw [hnm, hrm, show canonical.nm = _ from hc.1, show canonical.rm = _ from hc.2.1]
  dsimp only
  rw [run]
  refine ⟨by rw [hlength, hpc], hd, hhalt, rfl, rfl, rfl, ?_, hnm, hregs⟩
  change (readOutput result).Perm _
  rw [hout]
  exact hcanonical

/-- The first i input edges have been copied with their original weights. -/
structure WeightedExactScan (m : ℕ) (G : Graph) (i : ℕ) (s : InteractionState) : Prop where
  pc : s.machine.pc = 17
  live : s.machine.halted = false
  active : s.done = false
  zeroReg : s.machine.nr 0 = 0
  oneReg : s.machine.nr 1 = 1
  baseReg : s.machine.nr 2 = 3*m+1
  endReg : s.machine.nr 41 = G.length
  natCursor : s.machine.nr 48 = 3*i+3
  realCursor : s.machine.nr 49 = i+1
  indexReg : s.machine.nr 50 = i
  packed : readOutput s.machine = G.take i
  indices : WeightedPackedIndex (3*m+1) s.machine

theorem weighted_exact_copy_step (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (i : Fin G.length) (hcap : G.length ≤ m) (hnd : (G.map Edge.id).Nodup)
    (hs : WeightedExactScan m G i.val s) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[25] s
    WeightedExactScan m G (i.val+1) u ∧ u.work = s.work+25 ∧
      u.G = s.G ∧ u.outputs = s.outputs := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  let a := f^[9] s
  let b := f^[14] a
  have read := weighted_exact_reads_row r n m T child ε G S ω s i hs.pc hs.active hs.live
    hs.oneReg hs.endReg hs.natCursor hs.realCursor hs.indexReg
  obtain ⟨haPc, haWork, haG, haOut, haDone, haLive, hid, hu, hv, hw, hnat, hreal, hind,
    hnm, hrm, hzero, hone, hbase, hend⟩ := read
  have how : readOutput a.machine = readOutput s.machine := by
    unfold readOutput
    rw [show a.machine.nm = _ from hnm, show a.machine.rm = _ from hrm]
  have hcount : a.machine.nm 0 = i.val := by
    have h := congrArg List.length (how.trans hs.packed)
    simpa [readOutput, List.length_take, min_eq_left i.isLt.le] using h
  have insert := weighted_exact_insert_block r n m T child ε G S ω a 26 (Or.inl rfl) haPc
    haDone haLive (hzero.trans hs.zeroReg) hone (hbase.trans hs.baseReg) G[i] hid hu hv hw
    (by rw [hcount]; exact (Nat.succ_le_of_lt i.isLt).trans hcap)
  obtain ⟨hbPc, hbDone, hbLive, hbWork, hbG, hbOut, hbRead, hbDict, hbReg⟩ := insert
  have hFresh : G[i].id ∉ (readOutput a.machine).map Edge.id := by
    rw [how, hs.packed, List.map_take]
    have hidx : i.val < (G.map Edge.id).length := by simpa using i.isLt
    have hh := (List.take_sublist (i.val+1) (G.map Edge.id)).nodup hnd
    rw [List.take_succ_eq_append_getElem hidx, List.getElem_map] at hh
    intro he
    exact (List.nodup_append.mp hh).2.2 _ he _ (by simp) rfl
  have haIndex : WeightedPackedIndex (3*m+1) a.machine := by
    intro j hj
    have hMem : a.machine.nm = s.machine.nm := hnm
    change a.machine.nm _ = _
    rw [hMem]
    exact hs.indices j (by simpa only [hMem] using hj)
  have hbIndex : WeightedPackedIndex (3*m+1) b.machine :=
    weightedPacked_insertIndex haIndex hFresh hbRead hbDict
  have hbOne := (hbReg 1 (Or.inl (by decide))).trans hone
  have advance := weighted_exact_advance_scan r n m T child ε G S ω b hbPc hbDone hbLive hbOne
  have hsplit : f^[25] s = f^[2] b :=
    (Function.iterate_add_apply f 2 23 s).trans
      (congrArg (f^[2]) (Function.iterate_add_apply f 14 9 s))
  change f^[2] b = {b with
    work := b.work+2
    machine := {b.machine with
      pc := 17
      nr := Function.update b.machine.nr 50 (b.machine.nr 50+1)}} at advance
  change WeightedExactScan m G (i.val+1) (f^[25] s) ∧ _ ∧ _ ∧ _
  rw [hsplit, advance]
  refine ⟨⟨rfl, hbLive, hbDone, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbIndex⟩, ?_, ?_, ?_⟩
  · simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 50)]
    exact (hbReg 0 (Or.inl (by decide))).trans (hzero.trans hs.zeroReg)
  · simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 50)]
    exact hbOne
  · simp only [Function.update_of_ne (by decide : (2 : ℕ) ≠ 50)]
    exact (hbReg 2 (Or.inl (by decide))).trans (hbase.trans hs.baseReg)
  · simp only [Function.update_of_ne (by decide : (41 : ℕ) ≠ 50)]
    exact (hbReg 41 (Or.inr (by decide))).trans hend
  · simp only [Function.update_of_ne (by decide : (48 : ℕ) ≠ 50)]
    exact (hbReg 48 (Or.inr (by decide))).trans hnat
  · simp only [Function.update_of_ne (by decide : (49 : ℕ) ≠ 50)]
    exact (hbReg 49 (Or.inr (by decide))).trans hreal
  · simp only [Function.update_self]
    exact congrArg (· + 1) ((hbReg 50 (Or.inr (by decide))).trans hind)
  · change readOutput b.machine = G.take (i.val+1)
    rw [hbRead, how, hs.packed, List.take_succ_eq_append_getElem i.isLt]
    simp only [Fin.getElem_fin]
  · change b.work+2 = s.work+25
    have hbw : b.work = a.work+14 := hbWork
    have haw : a.work = s.work+9 := haWork
    omega
  · exact hbG.trans haG
  · exact hbOut.trans haOut

/-- The input scan costs 25 charged instructions per input edge. -/
theorem weighted_exact_scan_prefix (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hcap : G.length ≤ m) (hnd : (G.map Edge.id).Nodup)
    (hs : WeightedExactScan m G 0 s) (j : ℕ) (hj : j ≤ G.length) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[25*j] s
    WeightedExactScan m G j u ∧ u.work = s.work+25*j ∧
      u.G = s.G ∧ u.outputs = s.outputs := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  induction j with
  | zero => exact ⟨hs,rfl,rfl,rfl⟩
  | succ j ih =>
    have hlt : j < G.length := by omega
    let t := f^[25*j] s
    obtain ⟨ht, hw, hg, ho⟩ := ih hlt.le
    obtain ⟨hu, hwork, hgraph, hout⟩ :=
      weighted_exact_copy_step r n m T child ε G S ω t ⟨j,hlt⟩ hcap hnd ht
    change WeightedExactScan m G (j+1) (f^[25*(j+1)] s) ∧ _ ∧ _ ∧ _
    rw [Nat.mul_succ, Nat.add_comm (25*j) 25, Function.iterate_add_apply]
    refine ⟨hu, ?_, hgraph.trans hg, hout.trans ho⟩
    exact (hwork.trans (congrArg (· + 25) hw)).trans (by omega)

theorem weighted_exact_exit_scan (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hs : WeightedExactScan m G G.length s) :
    onlineStep (weightedReductionProgram r child) n m r T ε G false S ω s =
      {s with machine := {s.machine with pc := 42}, work := s.work+1} := by
  have h17 : (weightedReductionProgram r child)[17]? =
      some (.core (.natBranch 41 50 42 18)) := rfl
  simp [onlineStep, arithmeticStep, List.getElem?_map, hs.pc, hs.active, hs.live,
    hs.endReg, hs.indexReg, h17]

theorem weighted_exact_reads_insertion (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (e : Edge)
    (hp : s.machine.pc = 46) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (hm : s.message = ([0,e.id,e.u,e.v],[e.weight])) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[5] s
    u = {s with
      work := s.work+5
      machine := {s.machine with
        pc := 51
        nr := Function.update (Function.update (Function.update s.machine.nr 8 e.u) 7 3) 9 e.v
        rr := Function.update s.machine.rr 0 e.weight}} := by
  have h46 : (weightedReductionProgram r child)[46]? = some (.core (.natConst 7 2)) := rfl
  have h47 : (weightedReductionProgram r child)[47]? = some (.updateNat 8 7) := rfl
  have h48 : (weightedReductionProgram r child)[48]? = some (.core (.natConst 7 3)) := rfl
  have h49 : (weightedReductionProgram r child)[49]? = some (.updateNat 9 7) := rfl
  have h50 : (weightedReductionProgram r child)[50]? = some (.updateReal 0 0) := rfl
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    hp, hd, hh, h0, hm, h46,h47,h48,h49,h50]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> rfl

theorem weighted_exact_return_to_yield (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 65 ∨ s.machine.pc = 94)
    (hd : s.done = false) (hh : s.machine.halted = false) :
    onlineStep (weightedReductionProgram r child) n m r T ε G false S ω s =
      {s with work := s.work+1, machine := {s.machine with pc := 42}} := by
  have h65 : (weightedReductionProgram r child)[65]? = some (.core (.jump 42)) := rfl
  have h94 : (weightedReductionProgram r child)[94]? = some (.core (.jump 42)) := rfl
  rcases hp with hp | hp <;>
    simp [onlineStep, arithmeticStep, List.getElem?_map, hp, hd, hh, h65, h94]

structure WeightedExactReady (n m : ℕ) (s : InteractionState) : Prop where
  pc : s.machine.pc = 42
  live : s.machine.halted = false
  active : s.done = false
  zeroReg : s.machine.nr 0 = 0
  oneReg : s.machine.nr 1 = 1
  baseReg : s.machine.nr 2 = 3*m+1
  packed : (readOutput s.machine).Perm s.G
  indices : WeightedPackedIndex (3*m+1) s.machine
  valid : ValidGraph n s.G
  capacity : s.G.length ≤ m

theorem weighted_exact_scan_to_yield (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hs : WeightedExactScan m G 0 s) (hg : ValidGraph n G) (hcap : G.length ≤ m)
    (hcurrent : s.G = G) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[
      1+25*G.length] s
    WeightedExactReady n m u ∧ u.work = s.work+25*G.length+1 ∧ u.outputs = s.outputs := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  let q := f^[25*G.length] s
  obtain ⟨hq, hw, hG, ho⟩ :=
    weighted_exact_scan_prefix r n m T child ε G S ω s hcap hg.1 hs G.length le_rfl
  have step := weighted_exact_exit_scan r n m T child ε G S ω q hq
  change f q = {q with machine := {q.machine with pc := 42}, work := q.work+1} at step
  change WeightedExactReady n m (f^[1+25*G.length] s) ∧ _ ∧ _
  rw [Function.iterate_add_apply, Function.iterate_one, step]
  have hG' : q.G = G := hG.trans hcurrent
  have hout : readOutput q.machine = G := hq.packed.trans (by simp)
  exact ⟨⟨rfl,hq.live,hq.active,hq.zeroReg,hq.oneReg,hq.baseReg,List.Perm.of_eq (hout.trans hG'.symm),
    hq.indices,hG'.symm ▸ hg,hG'.symm ▸ hcap⟩, congrArg (· + 1) hw, ho⟩

theorem weighted_exact_continue_delete (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (prior : Graph) (id : ℕ)
    (hp : s.machine.pc = 43) (hlive : s.machine.halted = false) (hactive : s.done = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (hpacked : (readOutput s.machine).Perm prior) (hindices : WeightedPackedIndex (3*m+1) s.machine)
    (hprior : ValidGraph n prior) (hcap : prior.length ≤ m)
    (hmsg : s.message = ([1,id],[])) (hdel : deliver n m r false prior s.message = some s.G)
    (hID : ∃ e ∈ prior, e.id = id) (hG : s.G = prior.filter (fun e => e.id ≠ id)) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[32] s
    WeightedExactReady n m u ∧ u.work = s.work+32 ∧ u.outputs = s.outputs := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  let a := f^[3] s
  let b := f^[28] a
  have rA : a = {s with work := s.work+3, machine := {s.machine with
      pc := 66
      nr := Function.update (Function.update s.machine.nr 10 1) 3 id}} :=
    weighted_exact_update_dispatch r n m T child ε G S ω s hp hactive hlive h0 h1 1 id (by simp [hmsg])
  have haMem : a.machine.nm = s.machine.nm := congrArg (fun x => x.machine.nm) rA
  have haOutput : readOutput a.machine = readOutput s.machine :=
    congrArg (fun x => readOutput x.machine) rA
  have haIndex : WeightedPackedIndex (3*m+1) a.machine := by
    unfold WeightedPackedIndex at hindices ⊢
    rw [haMem]
    exact hindices
  have haPacked : (readOutput a.machine).Perm prior := (List.Perm.of_eq haOutput).trans hpacked
  obtain ⟨slot, hslot, hpos, hslotID⟩ := weightedPacked_find haIndex haPacked hID
  have hcap' : a.machine.nm 0 ≤ m := by
    have hCount : a.machine.nm 0 = prior.length := by simpa [readOutput] using haPacked.length_eq
    exact hCount.le.trans hcap
  have haNd : ((readOutput a.machine).map Edge.id).Nodup :=
    (haPacked.map Edge.id).nodup_iff.mpr hprior.1
  obtain ⟨hpc, hd, hl, hwork, hg, ho, hout, hnm, hregs⟩ :=
    weighted_exact_delete_block r n m T child ε G S ω a (by simp [rA]) (by simp [rA,hactive])
      (by simp [rA,hlive]) (by simp [rA,h0]) (by simp [rA,h1]) (by simp [rA,hb])
      id (by simp [rA]) hcap' slot hslot hpos hslotID haNd
  have hbIndex : WeightedPackedIndex (3*m+1) b.machine :=
    weightedPacked_deleteIndex haIndex (by omega) hpos hslot hnm hout
  have hgb : b.G = s.G := hg.trans (by rw [rA])
  have hout' : (readOutput b.machine).Perm b.G := by
    have h := hout.trans (haPacked.filter _)
    rw [hgb, hG]
    exact h
  have hresume := weighted_exact_return_to_yield r n m T child ε G S ω b (Or.inr hpc) hd hl
  change f b = {b with work := b.work+1, machine := {b.machine with pc := 42}} at hresume
  have hsplit : f^[32] s = f b :=
    (Function.iterate_add_apply f 1 31 s).trans
      (congrArg f (Function.iterate_add_apply f 28 3 s))
  change WeightedExactReady n m (f^[32] s) ∧ _ ∧ _
  rw [hsplit, hresume]
  obtain ⟨hvalid, hsize⟩ := weightedDeliver_valid hprior hcap hdel
  refine ⟨⟨rfl,hl,hd,?_,?_,?_,hout',hbIndex, hgb.symm ▸ hvalid, hgb.symm ▸ hsize⟩, ?_, ?_⟩
  · exact (hregs 0 (Or.inl (by decide))).trans (by simp [rA,h0])
  · exact (hregs 1 (Or.inl (by decide))).trans (by simp [rA,h1])
  · exact (hregs 2 (Or.inl (by decide))).trans (by simp [rA,hb])
  · have haWork : a.work = s.work+3 := by rw [rA]
    have hbWork : b.work = a.work+28 := hwork
    change b.work+1 = s.work+32
    omega
  · exact ho.trans (by rw [rA])

theorem weighted_exact_continue_insert (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (prior : Graph) (e : Edge)
    (hp : s.machine.pc = 43) (hlive : s.machine.halted = false) (hactive : s.done = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (hpacked : (readOutput s.machine).Perm prior) (hindices : WeightedPackedIndex (3*m+1) s.machine)
    (hprior : ValidGraph n prior) (hcap : prior.length ≤ m)
    (hmsg : s.message = ([0,e.id,e.u,e.v],[e.weight]))
    (hdel : deliver n m r false prior s.message = some s.G) (hG : s.G = prior ++ [e]) :
    let u := (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω)^[23] s
    WeightedExactReady n m u ∧ u.work = s.work+23 ∧ u.outputs = s.outputs := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  let a := f^[3] s
  let c := f^[5] a
  let b := f^[14] c
  have rA : a = {s with work := s.work+3, machine := {s.machine with
      pc := 46
      nr := Function.update (Function.update s.machine.nr 10 0) 3 e.id}} :=
    weighted_exact_update_dispatch r n m T child ε G S ω s hp hactive hlive h0 h1 0 e.id (by simp [hmsg])
  have rC : c = {a with work := a.work+5, machine := {a.machine with
      pc := 51
      nr := Function.update (Function.update (Function.update a.machine.nr 8 e.u) 7 3) 9 e.v
      rr := Function.update a.machine.rr 0 e.weight}} :=
    weighted_exact_reads_insertion r n m T child ε G S ω a e (by simp [rA]) (by simp [rA,hactive])
      (by simp [rA,hlive]) (by simp [rA,h0]) (by simp [rA,hmsg])
  have hcMem : c.machine.nm = s.machine.nm := by simp [rC,rA]
  have hcOutput : readOutput c.machine = readOutput s.machine := by
    unfold readOutput
    rw [hcMem, show c.machine.rm = s.machine.rm by simp [rC,rA]]
  have hcIndex : WeightedPackedIndex (3*m+1) c.machine := by
    unfold WeightedPackedIndex at hindices ⊢
    rw [hcMem]
    exact hindices
  obtain ⟨hvalid, hsize⟩ := weightedDeliver_valid hprior hcap hdel
  have hcPacked : (readOutput c.machine).Perm prior := (List.Perm.of_eq hcOutput).trans hpacked
  have hcCap : c.machine.nm 0 + 1 ≤ m := by
    have hCount : c.machine.nm 0 = prior.length := by simpa [readOutput] using hcPacked.length_eq
    have h := hsize
    rw [hG] at h
    simpa [hCount] using h
  obtain ⟨hpc, hd, hl, hwork, hg, ho, hout, hdict, hregs⟩ :=
    weighted_exact_insert_block r n m T child ε G S ω c 51 (Or.inr rfl)
      (by simp [rC]) (by simp [rC,rA,hactive]) (by simp [rC,rA,hlive])
      (by simp [rC,rA,h0]) (by simp [rC,rA,h1]) (by simp [rC,rA,hb])
      e (by simp [rC,rA]) (by simp [rC]) (by simp [rC]) (by simp [rC]) hcCap
  have hfresh : e.id ∉ (readOutput c.machine).map Edge.id := by
    have hnd := hvalid.1
    rw [hG, List.map_append, List.map_singleton] at hnd
    intro he
    exact (List.nodup_append.mp hnd).2.2 _ ((hcPacked.map Edge.id).mem_iff.mp he) _ (by simp) rfl
  have hbIndex : WeightedPackedIndex (3*m+1) b.machine :=
    weightedPacked_insertIndex hcIndex hfresh hout hdict
  have hgb : b.G = s.G := hg.trans (by simp [rC,rA])
  have hout' : (readOutput b.machine).Perm b.G := by
    rw [hgb, hG]
    exact (List.Perm.of_eq hout).trans (hcPacked.append_right [e])
  have hresume := weighted_exact_return_to_yield r n m T child ε G S ω b (Or.inl hpc) hd hl
  change f b = {b with work := b.work+1, machine := {b.machine with pc := 42}} at hresume
  have hsplit : f^[23] s = f b :=
    (Function.iterate_add_apply f 1 22 s).trans
      (congrArg f ((Function.iterate_add_apply f 14 8 s).trans
        (congrArg (f^[14]) (Function.iterate_add_apply f 5 3 s))))
  change WeightedExactReady n m (f^[23] s) ∧ _ ∧ _
  rw [hsplit, hresume]
  refine ⟨⟨rfl,hl,hd,?_,?_,?_,hout',hbIndex,hgb.symm ▸ hvalid,hgb.symm ▸ hsize⟩, ?_, ?_⟩
  · exact (hregs 0 (Or.inl (by decide))).trans (by simp [rC,rA,h0])
  · exact (hregs 1 (Or.inl (by decide))).trans (by simp [rC,rA,h1])
  · exact (hregs 2 (Or.inl (by decide))).trans (by simp [rC,rA,hb])
  · have haWork : a.work = s.work+3 := by rw [rA]
    have hcWork : c.work = a.work+5 := by rw [rC]
    have hbWork : b.work = c.work+14 := hwork
    change b.work+1 = s.work+23
    omega
  · exact ho.trans (by simp [rC,rA])

/-- One exact-storage round emits the current weighted graph. If the
environment delivers an update, the program is ready to emit the next graph
after either a 24-step insertion round or a 33-step deletion round. -/
theorem weighted_exact_round (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hs : WeightedExactReady n m s) :
    let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
    let frame : Snapshot := ⟨s.G, readOutput s.machine, s.work+1⟩
    ((f s).done = true ∧ (f s).outputs = s.outputs ++ [frame]) ∨
    ∃ k, 1 ≤ k ∧ k ≤ 33 ∧
      WeightedExactReady n m (f^[k] s) ∧ (f^[k] s).work = s.work+k ∧
      (f^[k] s).outputs = s.outputs ++ [frame] := by
  let P := weightedReductionProgram r child
  let f := onlineStep P n m r T ε G false S ω
  let w := f s
  have hyield : P[s.machine.pc]? = some .yield := by rw [hs.pc]; rfl
  obtain ⟨hout, hwork, hmach, hsend⟩ :=
    weightedYield_append P n m r T ε G S ω s hs.active hs.live hyield
  by_cases hdone : w.done = true
  · exact Or.inl ⟨hdone,hout⟩
  have hwActive : w.done = false := Bool.eq_false_iff.mpr hdone
  obtain ⟨msg, hd, hmsg⟩ := hsend.resolve_left hdone
  have hdel : deliver n m r false s.G w.message = some w.G := by rw [hmsg]; exact hd
  have hwPc : w.machine.pc = 43 := by rw [hmach]; simp [hs.pc]
  have hwLive : w.machine.halted = false := by rw [hmach]; exact hs.live
  have hw0 : w.machine.nr 0 = 0 := by rw [hmach]; exact hs.zeroReg
  have hw1 : w.machine.nr 1 = 1 := by rw [hmach]; exact hs.oneReg
  have hwBase : w.machine.nr 2 = 3*m+1 := by rw [hmach]; exact hs.baseReg
  have hwPacked : (readOutput w.machine).Perm s.G := by rw [hmach]; exact hs.packed
  have hwIndex : WeightedPackedIndex (3*m+1) w.machine := by rw [hmach]; exact hs.indices
  rcases weightedDeliver_cases hdel with ⟨e, he, hg⟩ | ⟨id, hi, hLive, hg⟩
  · obtain ⟨hready, hw, hs'⟩ := weighted_exact_continue_insert r n m T child ε G S ω w s.G e
      hwPc hwLive hwActive hw0 hw1 hwBase hwPacked hwIndex hs.valid hs.capacity he hdel hg
    have hsplit : f^[24] s = f^[23] w := Function.iterate_add_apply f 23 1 s
    have hcost : (f^[23] w).work = s.work+24 := hw.trans (congrArg (· + 23) hwork)
    exact Or.inr ⟨24,by decide,by decide,hsplit.symm ▸ hready,
      hsplit.symm ▸ hcost,hsplit.symm ▸ hs'.trans hout⟩
  · obtain ⟨hready, hw, hs'⟩ := weighted_exact_continue_delete r n m T child ε G S ω w s.G id
      hwPc hwLive hwActive hw0 hw1 hwBase hwPacked hwIndex hs.valid hs.capacity hi hdel hLive hg
    have hsplit : f^[33] s = f^[32] w := Function.iterate_add_apply f 32 1 s
    have hcost : (f^[32] w).work = s.work+33 := hw.trans (congrArg (· + 32) hwork)
    exact Or.inr ⟨33,by decide,by decide,hsplit.symm ▸ hready,
      hsplit.symm ▸ hcost,hsplit.symm ▸ hs'.trans hout⟩

theorem weighted_exact_horizon (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hs : WeightedExactReady n m s) (ht : T ≤ s.outputs.length) :
    (onlineStep (weightedReductionProgram r child) n m r T ε G false S ω s).done = true := by
  have hyield : (weightedReductionProgram r child)[s.machine.pc]? = some .yield := by
    rw [hs.pc]
    rfl
  simp [onlineStep, hs.active, hs.live, hyield, ht]

private def WeightedExactFrames (n m initialWork : ℕ) (frames : List Snapshot) : Prop :=
  ∀ j o, frames[j]? = some o →
    ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧ o.work ≤ initialWork+33*j+1

private theorem weightedExactFrames_append {n m initialWork : ℕ} {frames : List Snapshot}
    {frame : Snapshot} (h : WeightedExactFrames n m initialWork frames)
    (hv : ValidGraph n frame.G) (hc : frame.G.length ≤ m) (hp : frame.H.Perm frame.G)
    (hw : frame.work ≤ initialWork+33*frames.length+1) :
    WeightedExactFrames n m initialWork (frames ++ [frame]) := by
  intro j o ho
  by_cases hj : j < frames.length
  · rw [List.getElem?_append_left hj] at ho
    exact h j o ho
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at ho
    have he : j = frames.length := by
      by_contra! hn
      have hout : [frame][j-frames.length]? = none := List.getElem?_eq_none (by simp; omega)
      rw [hout] at ho
      contradiction
    subst j
    have heq : frame = o := by simpa using ho
    subst o
    exact ⟨hv,hc,hp,hw⟩

/-- Run the exact program through its remaining update horizon. At least
one further snapshot is appended, even if the first response is rejected. -/
theorem weighted_exact_finish (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (initialWork : ℕ)
    (fuel : ℕ) (s : InteractionState) (hs : WeightedExactReady n m s)
    (hf : T ≤ s.outputs.length+fuel) (hw : s.work ≤ initialWork+33*s.outputs.length)
    (hframes : WeightedExactFrames n m initialWork s.outputs) :
    let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
    ∃ k rest, (f^[k] s).done = true ∧
      (f^[k] s).outputs = s.outputs ++ ⟨s.G,readOutput s.machine,s.work+1⟩ :: rest ∧
      WeightedExactFrames n m initialWork (f^[k] s).outputs := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  induction fuel generalizing s with
  | zero =>
    have done := weighted_exact_horizon r n m T child ε G S ω s hs (by omega)
    have hy : (weightedReductionProgram r child)[s.machine.pc]? = some .yield := by rw [hs.pc]; rfl
    have out := (weightedYield_append _ n m r T ε G S ω s hs.active hs.live hy).1
    change (f s).outputs = _ at out
    refine ⟨1,[],done,out,?_⟩
    rw [Function.iterate_one, out]
    exact weightedExactFrames_append hframes hs.valid hs.capacity hs.packed (by
      change s.work+1 ≤ _
      omega)
  | succ fuel ih =>
    rcases weighted_exact_round r n m T child ε G S ω s hs with ⟨hd,ho⟩ |
      ⟨j, hjlo, hjhi, hready, hjwork, hjout⟩
    · refine ⟨1,[],hd,ho,?_⟩
      change (f s).outputs = _ at ho
      rw [Function.iterate_one, ho]
      exact weightedExactFrames_append hframes hs.valid hs.capacity hs.packed (by
        change s.work+1 ≤ _
        omega)
    · let t := f^[j] s
      have htLen : t.outputs.length = s.outputs.length+1 := by
        have h := congrArg List.length hjout
        simpa only [List.length_append, List.length_cons, List.length_nil] using h
      have htFrames : WeightedExactFrames n m initialWork t.outputs := by
        change t.outputs = _ at hjout
        rw [hjout]
        exact weightedExactFrames_append hframes hs.valid hs.capacity hs.packed (by
          change s.work+1 ≤ _
          omega)
      obtain ⟨k,tail,hDone,hOut,hFrames⟩ :=
        ih t hready (by omega) (by change t.work = _ at hjwork; omega) htFrames
      refine ⟨k+j, ⟨t.G,readOutput t.machine,t.work+1⟩ :: tail, ?_, ?_, ?_⟩
      · rw [Function.iterate_add_apply]
        exact hDone
      · rw [Function.iterate_add_apply]
        change (f^[k] t).outputs = _
        rw [hOut, hjout, List.append_assoc]
        rfl
      · rw [Function.iterate_add_apply]
        exact hFrames

/-- Enter the exact branch, initialize its cursors, and reach its first
yield after copying the input graph. -/
theorem weighted_exact_initialize (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hs : n = 0 ∨ m ≤ n)
    (hG : ValidGraph n G) (hcap : G.length ≤ m) :
    ∃ k, let s := interaction (weightedReductionProgram r child) n m r T ε G false S ω k
      WeightedExactReady n m s ∧ s.outputs = [] ∧ s.work ≤ 18+25*G.length := by
  let P := weightedReductionProgram r child
  let f := onlineStep P n m r T ε G false S ω
  let ticks := if n = 0 then 5 else 6
  let initial : InteractionState := {G := G}
  have d := weighted_dispatch r n m T child ε G S ω
  simp only [hs, if_true] at d
  change (f^[ticks] initial).machine.pc = 6 ∧ (f^[ticks] initial).work = ticks ∧
    (f^[ticks] initial).done = false ∧ (f^[ticks] initial).machine.halted = false ∧
    (f^[ticks] initial).G = G ∧ (f^[ticks] initial).outputs = [] ∧
    (f^[ticks] initial).machine.nm = (fun _ => 0) ∧ (f^[ticks] initial).machine.rm = (fun _ => 0) ∧
    (f^[ticks] initial).machine.nr 32 = n ∧ (f^[ticks] initial).machine.nr 25 = m at d
  refine ⟨(1+25*G.length)+11+ticks, ?_⟩
  change WeightedExactReady n m (f^[(1+25*G.length)+11+ticks] initial) ∧
    (f^[(1+25*G.length)+11+ticks] initial).outputs = [] ∧
    (f^[(1+25*G.length)+11+ticks] initial).work ≤ 18+25*G.length
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  generalize f^[ticks] initial = a at d ⊢
  obtain ⟨haPc, haWork, haDone, haHalt, haG, haOut, haNM, _, _, _⟩ := d
  have setup := weighted_exact_setup r n m T child ε G S ω a haPc haHalt haDone
  change (f^[11] a).machine.pc = 17 ∧ (f^[11] a).work = a.work+11 ∧
    (f^[11] a).machine.halted = false ∧ (f^[11] a).done = false ∧
    (f^[11] a).machine.nr 0 = 0 ∧ (f^[11] a).machine.nr 1 = 1 ∧
    (f^[11] a).machine.nr 2 = 3*m+1 ∧ (f^[11] a).machine.nr 41 = G.length ∧
    (f^[11] a).machine.nr 48 = 3 ∧ (f^[11] a).machine.nr 49 = 1 ∧
    (f^[11] a).machine.nr 50 = 0 ∧ (f^[11] a).machine.nm = a.machine.nm ∧
    (f^[11] a).machine.rm = a.machine.rm ∧ (f^[11] a).outputs = a.outputs ∧
    (f^[11] a).G = a.G ∧ (f^[11] a).history = a.history at setup
  generalize f^[11] a = b at setup ⊢
  obtain ⟨hbPc,hbWork,hbLive,hbActive,h0,h1,hbase,hend,hnat,hreal,hidx,hnm,_,hout,hgraph,_⟩ := setup
  have hmem := hnm.trans haNM
  have hb : WeightedExactScan m G 0 b := by
    refine ⟨hbPc,hbLive,hbActive,h0,h1,hbase,hend,by simpa,by simpa,hidx,?_,?_⟩
    · simp [readOutput,hmem]
    · simp [WeightedPackedIndex,hmem]
  obtain ⟨hready,hw,ho⟩ :=
    weighted_exact_scan_to_yield r n m T child ε G S ω b hb hG hcap (hgraph.trans haG)
  have hticks : ticks ≤ 6 := by dsimp [ticks]; split <;> decide
  refine ⟨hready,ho.trans (hout.trans haOut),?_⟩
  have hfwork : (f^[1+25*G.length] b).work = b.work+25*G.length+1 := hw
  omega

theorem weighted_exact_trace (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hs : n = 0 ∨ m ≤ n)
    (hG : ValidGraph n G) (hcap : G.length ≤ m) :
    ∃ (k : ℕ) (first : Snapshot) (rest : List Snapshot),
      let s := interaction (weightedReductionProgram r child) n m r T ε G false S ω k
      s.done = true ∧ s.outputs = first::rest ∧ first.work ≤ 100*(n+m+1) ∧
      ∀ j o, s.outputs[j]? = some o →
        ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧
        o.work ≤ first.work+100*(j+1) := by
  let f := onlineStep (weightedReductionProgram r child) n m r T ε G false S ω
  let initial : InteractionState := {G := G}
  obtain ⟨i, hi, hiOut, hiWork⟩ :=
    weighted_exact_initialize r n m T child ε G S ω hs hG hcap
  let t := f^[i] initial
  let first : Snapshot := ⟨t.G, readOutput t.machine, t.work+1⟩
  have htOut : t.outputs = [] := hiOut
  have htWork : t.work ≤ 18+25*G.length := hiWork
  have hnone : WeightedExactFrames n m t.work t.outputs := by
    intro j o h
    simp [htOut] at h
  obtain ⟨j, tail, hdone, hout, hframes⟩ :=
    weighted_exact_finish r n m T child ε G S ω t.work T t hi (by omega) (by omega) hnone
  have hOut : (f^[j] t).outputs = first::tail := by
    change (f^[j] t).outputs = _ at hout
    rw [hout, htOut]
    rfl
  refine ⟨j+i, first, tail, ?_⟩
  change (f^[j+i] initial).done = true ∧ (f^[j+i] initial).outputs = first::tail ∧
    first.work ≤ 100*(n+m+1) ∧ ∀ p o, (f^[j+i] initial).outputs[p]? = some o →
      ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧ o.work ≤ first.work+100*(p+1)
  rw [Function.iterate_add_apply]
  refine ⟨hdone,hOut,?_,?_⟩
  · change t.work+1 ≤ 100*(n+m+1)
    omega
  · intro p o he
    obtain ⟨hv,hc,hp,hw⟩ := hframes p o he
    refine ⟨hv,hc,hp,?_⟩
    change o.work ≤ t.work+1+100*(p+1)
    omega

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-measurability.lean -/
section
set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing Filter
open scoped Topology
namespace AdaptiveRefresh.Main.Reduction

/-- Coordinatewise Borel dependence suffices for the countable RAM banks. -/
structure MeasurableRAM {α : Type*} [MeasurableSpace α] (q : α → ArithmeticState) : Prop where
  pc : Measurable fun x => (q x).pc
  halted : Measurable fun x => (q x).halted
  nr : ∀ i, Measurable fun x => (q x).nr i
  rr : ∀ i, Measurable fun x => (q x).rr i
  nm : ∀ i, Measurable fun x => (q x).nm i
  rm : ∀ i, Measurable fun x => (q x).rm i

theorem measurable_ramLookup {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (bank : α → ℕ → β) (address : α → ℕ) (hb : ∀ i, Measurable (fun x => bank x i))
    (ha : Measurable address) : Measurable fun x => bank x (address x) := by
  have hj : Measurable (fun z : ℕ × α => bank z.2 z.1) := measurable_from_prod_countable_right hb
  exact hj.comp (ha.prodMk measurable_id)

theorem measurable_ramStore {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (bank : α → ℕ → β) (address : α → ℕ) (value : α → β) (hb : ∀ i, Measurable (fun x => bank x i))
    (ha : Measurable address) (hv : Measurable value) (i : ℕ) :
    Measurable fun x => Function.update (bank x) (address x) (value x) i := by
  simp only [Function.update_apply]
  exact hv.ite (measurableSet_eq_fun measurable_const ha) (hb i)

theorem measurableRAM_ite {α : Type*} [MeasurableSpace α]
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x})
    (q r : α → ArithmeticState) (hq : MeasurableRAM q) (hr : MeasurableRAM r) :
    MeasurableRAM fun x => if p x then q x else r x := by
  constructor
  · simpa only [apply_ite ArithmeticState.pc] using hq.pc.ite hp hr.pc
  · simpa only [apply_ite ArithmeticState.halted] using hq.halted.ite hp hr.halted
  · intro i
    simpa only [apply_ite (fun s : ArithmeticState => s.nr i)] using (hq.nr i).ite hp (hr.nr i)
  · intro i
    simpa only [apply_ite (fun s : ArithmeticState => s.rr i)] using (hq.rr i).ite hp (hr.rr i)
  · intro i
    simpa only [apply_ite (fun s : ArithmeticState => s.nm i)] using (hq.nm i).ite hp (hr.nm i)
  · intro i
    simpa only [apply_ite (fun s : ArithmeticState => s.rm i)] using (hq.rm i).ite hp (hr.rm i)

theorem measurableRAM_select {α : Type*} [MeasurableSpace α] (f : ℕ → α → ArithmeticState)
    (index : α → ℕ) (hf : ∀ i, MeasurableRAM (f i)) (hi : Measurable index) :
    MeasurableRAM fun x => f (index x) x := by
  constructor
  · exact measurable_ramLookup _ index (fun i => (hf i).pc) hi
  · exact measurable_ramLookup _ index (fun i => (hf i).halted) hi
  · intro j; exact measurable_ramLookup _ index (fun i => (hf i).nr j) hi
  · intro j; exact measurable_ramLookup _ index (fun i => (hf i).rr j) hi
  · intro j; exact measurable_ramLookup _ index (fun i => (hf i).nm j) hi
  · intro j; exact measurable_ramLookup _ index (fun i => (hf i).rm j) hi

private theorem measurableRAM_setPC {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
    (hq : MeasurableRAM q) (v : α → ℕ) (hv : Measurable v) :
    MeasurableRAM fun x => {q x with pc := v x} :=
  ⟨hv,hq.halted,hq.nr,hq.rr,hq.nm,hq.rm⟩

private theorem measurableRAM_setNat {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
    (hq : MeasurableRAM q) (d : ℕ) (v : α → ℕ) (hv : Measurable v) :
    MeasurableRAM fun x => {q x with nr := Function.update (q x).nr d (v x)} :=
  ⟨hq.pc,hq.halted,measurable_ramStore _ _ _ hq.nr measurable_const hv,hq.rr,hq.nm,hq.rm⟩

private theorem measurableRAM_setReal {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
    (hq : MeasurableRAM q) (d : ℕ) (v : α → ℝ) (hv : Measurable v) :
    MeasurableRAM fun x => {q x with rr := Function.update (q x).rr d (v x)} :=
  ⟨hq.pc,hq.halted,hq.nr,measurable_ramStore _ _ _ hq.rr measurable_const hv,hq.nm,hq.rm⟩

theorem measurableRAM_arithmeticStep {α : Type*} [MeasurableSpace α] (p : List ArithmeticInstruction)
    (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    MeasurableRAM fun x => arithmeticStep p (q x) := by
  classical
  let stepAt := fun (k : ℕ) (x : α) => arithmeticStep p {(q x) with pc := k}
  have fixed (k : ℕ) : MeasurableRAM (stepAt k) := by
    have initial := measurableRAM_setPC hq (fun _ => k) measurable_const
    have next := measurableRAM_setPC hq (fun _ => k+1) measurable_const
    unfold stepAt arithmeticStep
    apply measurableRAM_ite (measurableSet_eq_fun hq.halted measurable_const) _ _ initial
    dsimp only
    cases he : p[k]? with
    | none => exact ⟨measurable_const,measurable_const,hq.nr,hq.rr,hq.nm,hq.rm⟩
    | some op =>
      cases op with
      | natConst => exact measurableRAM_setNat next _ _ measurable_const
      | natAdd d a b => exact measurableRAM_setNat next _ _ ((hq.nr a).add (hq.nr b))
      | natSub d a b => exact measurableRAM_setNat next _ _ ((hq.nr a).sub (hq.nr b))
      | realConst => exact measurableRAM_setReal next _ _ measurable_const
      | realAdd d a b => exact measurableRAM_setReal next _ _ ((hq.rr a).add (hq.rr b))
      | realSub d a b => exact measurableRAM_setReal next _ _ ((hq.rr a).sub (hq.rr b))
      | realMul d a b => exact measurableRAM_setReal next _ _ ((hq.rr a).mul (hq.rr b))
      | realDiv d a b => exact measurableRAM_setReal next _ _ ((hq.rr a).div (hq.rr b))
      | natLoad d a => exact measurableRAM_setNat next _ _ (measurable_ramLookup _ _ hq.nm (hq.nr a))
      | realLoad d a => exact measurableRAM_setReal next _ _ (measurable_ramLookup _ _ hq.rm (hq.nr a))
      | natStore a b => exact ⟨measurable_const,hq.halted,hq.nr,hq.rr,
          measurable_ramStore _ _ _ hq.nm (hq.nr a) (hq.nr b),hq.rm⟩
      | realStore a b => exact ⟨measurable_const,hq.halted,hq.nr,hq.rr,hq.nm,
          measurable_ramStore _ _ _ hq.rm (hq.nr a) (hq.rr b)⟩
      | natBranch a b y n => exact measurableRAM_setPC hq _ (measurable_const.ite
          (measurableSet_le (hq.nr a) (hq.nr b)) measurable_const)
      | realBranch a b y n => exact measurableRAM_setPC hq _ (measurable_const.ite
          (measurableSet_le (hq.rr a) (hq.rr b)) measurable_const)
      | jump => exact measurableRAM_setPC hq _ measurable_const
      | halt => exact ⟨measurable_const,measurable_const,hq.nr,hq.rr,hq.nm,hq.rm⟩
  exact measurableRAM_select stepAt _ fixed hq.pc

private instance : BorelSpace (List ℝ) := ⟨rfl⟩
private instance : BorelSpace (List ℕ) := ⟨rfl⟩

private theorem continuous_vecList (β : Type*) [TopologicalSpace β] (n : ℕ) :
    Continuous (fun f : Fin n → β => List.ofFn f) := by
  induction n with
  | zero => simpa [List.ofFn_zero] using
      (continuous_const : Continuous (fun _ : Fin 0 → β => ([] : List β)))
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact List.continuous_cons.comp ((continuous_apply (0 : Fin (n+1))).prodMk
      (ih.comp (continuous_pi fun j => continuous_apply j.succ)))

theorem measurable_rangeMap {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [MeasurableSpace (List β)] [BorelSpace (List β)]
    (len : α → ℕ) (v : α → ℕ → β) (hl : Measurable len)
    (hv : ∀ i, Measurable (fun x => v x i)) :
    Measurable fun x => (List.range (len x)).map (v x) := by
  apply measurable_ramLookup (fun x k => (List.range k).map (v x)) len _ hl
  intro k
  have hf : Measurable (fun (x : α) (i : Fin k) => v x i.val) :=
    measurable_pi_iff.mpr fun i => hv i.val
  have he (x : α) : (List.range k).map (v x) = List.ofFn (fun i : Fin k => v x i.val) := by
    apply List.ext_getElem <;> simp
  simpa only [he, Function.comp_def] using (continuous_vecList β k).measurable.comp hf

/-- Read out the measurable real weight vector from a machine with a
variable output length. -/
theorem measurable_readOutputWeights {α : Type*} [MeasurableSpace α]
    (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    Measurable (fun x => (readOutput (q x)).map Edge.weight) := by
  simpa only [readOutput, List.map_map, Function.comp_def] using
    measurable_rangeMap (fun x => (q x).nm 0) (fun x i => (q x).rm i) (hq.nm 0) hq.rm

/-- Encode the three natural fields in the same order as the yield transcript. -/
theorem measurable_readOutputFields {α : Type*} [MeasurableSpace α]
    (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    Measurable (fun x => (readOutput (q x)).flatMap (fun e => [e.id,e.u,e.v])) := by
  let fields := fun (x : α) (i : ℕ) =>
    ((q x).nm (3*i+1), (q x).nm (3*i+2), (q x).nm (3*i+3))
  letI : MeasurableSpace (List (ℕ × ℕ × ℕ)) := borel _
  haveI : BorelSpace (List (ℕ × ℕ × ℕ)) := ⟨rfl⟩
  have hm := measurable_rangeMap (fun x => (q x).nm 0) fields (hq.nm 0)
    (fun i => (hq.nm _).prodMk ((hq.nm _).prodMk (hq.nm _)))
  let flatten := fun (l : List (ℕ × ℕ × ℕ)) => l.flatMap (fun t => [t.1,t.2.1,t.2.2])
  have hc : Continuous flatten := continuous_of_discreteTopology
  simpa [flatten, Function.comp_def, readOutput, fields, List.flatMap_map] using hc.measurable.comp hm

private theorem continuous_listRead {β : Type*} [TopologicalSpace β] (fallback : β) (i : ℕ) :
    Continuous (fun l : List β => l[i]?.getD fallback) := by
  induction i with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact tendsto_fst
  | succ i ih =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact Tendsto.comp (ih.continuousAt (x := l)) tendsto_snd

theorem measurable_realListLength : Measurable (List.length : List ℝ → ℕ) :=
  (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable

theorem measurable_realListRead {α : Type*} [MeasurableSpace α]
    (values : α → List ℝ) (address : α → ℕ) (hv : Measurable values) (ha : Measurable address) :
    Measurable fun x => (values x)[address x]?.getD 0 :=
  measurable_ramLookup _ address (fun i => (continuous_listRead 0 i).measurable.comp hv) ha

theorem measurable_listAppend {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [MeasurableSpace (List β)] [BorelSpace (List β)] (fallback : β)
    (xs ys : α → List β) (hxs : Measurable xs) (hys : Measurable ys) :
    Measurable (fun x => xs x ++ ys x) := by
  have hlen : Measurable (List.length : List β → ℕ) :=
    (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable
  have hl := hlen.comp hxs
  have hr := hlen.comp hys
  let read := fun (x : α) (i : ℕ) =>
    if i < (xs x).length then (xs x)[i]?.getD fallback else (ys x)[i-(xs x).length]?.getD fallback
  have hread (i : ℕ) : Measurable fun x => read x i :=
    ((continuous_listRead fallback i).measurable.comp hxs).ite
      (measurableSet_lt measurable_const hl)
      (measurable_ramLookup (fun x j => (ys x)[j]?.getD fallback) _
        (fun j => (continuous_listRead fallback j).measurable.comp hys) (measurable_const.sub hl))
  have hmap := measurable_rangeMap (fun x => (xs x).length+(ys x).length) read (hl.add hr) hread
  have hEq (x : α) : (List.range ((xs x).length+(ys x).length)).map (read x) = xs x ++ ys x := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < (xs x).length+(ys x).length
    · by_cases hleft : i < (xs x).length
      · simp [hi, read, hleft]
      · have hright : i-(xs x).length < (ys x).length := by omega
        rw [List.getElem?_append_right (Nat.le_of_not_gt hleft)]
        simp [hi, read, hleft, hright]
    · have hnone : (xs x ++ ys x)[i]? = none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
      simp [List.getElem?_range, hi, hnone]
  simpa only [hEq] using hmap

theorem measurable_realListAppend {α : Type*} [MeasurableSpace α] (xs ys : α → List ℝ)
    (hxs : Measurable xs) (hys : Measurable ys) : Measurable (fun x => xs x ++ ys x) :=
  measurable_listAppend 0 xs ys hxs hys

theorem measurable_yieldHistory {α : Type*} [MeasurableSpace α] (s : α → InteractionState)
    (hq : MeasurableRAM fun x => (s x).machine)
    (hw : Measurable fun x => (s x).work) (hh : Measurable fun x => (s x).history) :
    Measurable (fun x =>
      let q := s x
      let H := readOutput q.machine
      (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
        q.history.2.1 ++ H.map Edge.weight, q.history.2.2)) := by
  have hlen : Measurable (fun x => (readOutput (s x).machine).length) := by
    simpa only [readOutput, List.length_map, List.length_range] using hq.nm 0
  have hheader : Measurable (fun x => [(s x).work+1,(readOutput (s x).machine).length]) := by
    have h : Measurable (fun p : ℕ × ℕ => [p.1,p.2]) :=
      (continuous_of_discreteTopology : Continuous (fun p : ℕ × ℕ => [p.1,p.2])).measurable
    exact h.comp ((hw.add_const 1).prodMk hlen)
  have hnappend : Measurable (fun p : List ℕ × List ℕ => p.1 ++ p.2) :=
    (continuous_of_discreteTopology : Continuous (fun p : List ℕ × List ℕ => p.1 ++ p.2)).measurable
  have hnat := hnappend.comp ((hnappend.comp ((measurable_fst.comp hh).prodMk hheader)).prodMk
    (measurable_readOutputFields _ hq))
  have hreal := measurable_realListAppend _ _ (measurable_fst.comp (measurable_snd.comp hh))
    (measurable_readOutputWeights _ hq)
  exact hnat.prodMk (hreal.prodMk (measurable_snd.comp (measurable_snd.comp hh)))

private def edgeCoordinates (e : Edge) : ℕ × ℕ × ℕ × ℝ := (e.id,e.u,e.v,e.weight)

instance : TopologicalSpace Edge := TopologicalSpace.induced edgeCoordinates inferInstance
noncomputable instance : MeasurableSpace Edge := borel Edge
instance : BorelSpace Edge := ⟨rfl⟩
noncomputable instance : MeasurableSpace Graph := borel Graph
instance : BorelSpace Graph := ⟨rfl⟩

private theorem continuous_edgeCoordinates : Continuous edgeCoordinates := continuous_induced_dom

instance : SecondCountableTopology Edge :=
  (show Topology.IsInducing edgeCoordinates from ⟨rfl⟩).secondCountableTopology

theorem measurable_edgeFields : Measurable edgeCoordinates := continuous_edgeCoordinates.measurable

theorem measurable_edgeId : Measurable Edge.id := measurable_fst.comp measurable_edgeFields

theorem measurable_edgeU : Measurable Edge.u :=
  measurable_fst.comp (measurable_snd.comp measurable_edgeFields)

theorem measurable_edgeV : Measurable Edge.v :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_edgeFields))

theorem measurable_edgeWeight : Measurable Edge.weight :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_edgeFields))

theorem measurable_edgeMake : Measurable (fun x : ℕ × ℕ × ℕ × ℝ => (⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ : Edge)) := by
  apply Continuous.measurable
  refine continuous_induced_rng.mpr ?_
  exact (continuous_id : Continuous (fun x : ℕ × ℕ × ℕ × ℝ => x))

theorem measurable_graphLength : Measurable (List.length : Graph → ℕ) :=
  (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable

theorem measurable_graphRead (i : ℕ) : Measurable (fun G : Graph => G[i]?.getD ⟨0,0,0,0⟩) :=
  (continuous_listRead _ i).measurable

/-- A condition imposed on every edge is Borel when the corresponding
condition on an edge record is Borel. -/
theorem measurableSet_allGraphEdges (pred : Edge → Prop) (hp : MeasurableSet {e | pred e}) :
    MeasurableSet {G : Graph | ∀ e ∈ G, pred e} := by
  have heq : {G : Graph | ∀ e ∈ G, pred e} =
      ⋂ i : ℕ, {G : Graph | i < G.length → pred (G[i]?.getD ⟨0,0,0,0⟩)} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h i hi
      simpa [List.getElem?_eq_getElem hi] using h G[i] (List.getElem_mem hi)
    · intro h e he
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
      have hi' : i < G.length := by
        by_contra! hh
        simp [List.getElem?_eq_none hh] at hi
      simpa only [hi,Option.getD_some] using h i hi'
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  have hm : MeasurableSet {G : Graph | i < G.length} :=
    measurableSet_lt measurable_const measurable_graphLength
  have hpre : MeasurableSet {G : Graph | pred (G[i]?.getD ⟨0,0,0,0⟩)} :=
    (measurable_graphRead i) hp
  convert hm.compl.union hpre using 1
  ext G
  simp [imp_iff_not_or]

theorem measurable_graphIds : Measurable (fun G : Graph => G.map Edge.id) := by
  let value := fun (G : Graph) (j : ℕ) => (G[j]?.getD (⟨0,0,0,0⟩ : Edge)).id
  have hmap := measurable_rangeMap List.length value measurable_graphLength
    (fun j => measurable_edgeId.comp (measurable_graphRead j))
  have hEq (G : Graph) : (List.range G.length).map (value G) = G.map Edge.id := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < G.length
    · simp [hj, value, List.getElem?_eq_getElem hj]
    · simp [hj, List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  simpa only [hEq] using hmap

theorem measurableSet_ValidGraph (n : ℕ) : MeasurableSet {G : Graph | ValidGraph n G} := by
  have hId : MeasurableSet {G : Graph | (G.map Edge.id).Nodup} :=
    measurable_graphIds (MeasurableSet.of_discrete : MeasurableSet {ids : List ℕ | ids.Nodup})
  have hEdge : MeasurableSet {e : Edge | e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ 0 < e.weight} := by
    exact (measurableSet_lt measurable_edgeU measurable_const).inter
      ((measurableSet_lt measurable_edgeV measurable_const).inter
        ((measurableSet_eq_fun measurable_edgeU measurable_edgeV).compl.inter
          (measurableSet_lt measurable_const measurable_edgeWeight)))
  exact hId.inter (measurableSet_allGraphEdges _ hEdge)

theorem measurableSet_WeightBound (b n : ℕ) : MeasurableSet {G : Graph | WeightBound b n G} :=
  measurableSet_allGraphEdges _ (measurableSet_le measurable_edgeWeight measurable_const)

theorem measurable_graphSingleton : Measurable (fun e : Edge => ([e] : Graph)) := by
  exact (List.continuous_cons.comp (continuous_id.prodMk continuous_const)).measurable

theorem measurable_graphAppend {α : Type*} [MeasurableSpace α] (xs ys : α → Graph)
    (hxs : Measurable xs) (hys : Measurable ys) : Measurable (fun x => xs x ++ ys x) :=
  measurable_listAppend ⟨0,0,0,0⟩ xs ys hxs hys

private theorem measurable_graphFilterPrefix (id k : ℕ) :
    Measurable (fun G : Graph => (G.take k).filter (fun e => e.id ≠ id)) := by
  induction k with
  | zero => simpa using (measurable_const : Measurable (fun _ : Graph => ([] : Graph)))
  | succ k ih =>
    let e := fun G : Graph => G[k]?.getD (⟨0,0,0,0⟩ : Edge)
    let append := fun G : Graph => if (e G).id ≠ id then [e G] else []
    let copy := fun G : Graph => (G.take k).filter (fun f => f.id ≠ id)
    have he : Measurable e := measurable_graphRead k
    have hkeep : MeasurableSet {G : Graph | (e G).id ≠ id} :=
      (measurableSet_eq_fun (measurable_edgeId.comp he) measurable_const).compl
    have ha : Measurable append :=
      (measurable_graphSingleton.comp he).ite hkeep measurable_const
    have hinside : MeasurableSet {G : Graph | k < G.length} :=
      measurableSet_lt measurable_const measurable_graphLength
    have hmeas : Measurable (fun G => if k < G.length then copy G ++ append G else copy G) :=
      (measurable_graphAppend copy append ih ha).ite hinside ih
    have hEq (G : Graph) :
        (G.take (k+1)).filter (fun f => f.id ≠ id) =
          if k < G.length then copy G ++ append G else copy G := by
      by_cases hk : k < G.length
      · rw [if_pos hk, List.take_succ_eq_append_getElem hk, List.filter_append]
        by_cases hf : G[k].id = id <;> simp [copy,append,e,List.getElem?_eq_getElem hk,hf]
      · rw [if_neg hk]
        have hle : G.length ≤ k := Nat.le_of_not_gt hk
        simp [copy, List.take_of_length_le hle, List.take_of_length_le (show G.length ≤ k+1 by omega)]
    simpa only [hEq] using hmeas

theorem measurable_graphFilter : Measurable (fun p : ℕ × Graph => p.2.filter (fun e => e.id ≠ p.1)) := by
  apply measurable_from_prod_countable_right
  intro id
  have hm := measurable_ramLookup (fun (G : Graph) k => (G.take k).filter (fun e => e.id ≠ id))
    List.length (fun k => measurable_graphFilterPrefix id k) measurable_graphLength
  simpa using hm

noncomputable def deliveryOutcome (n m b : ℕ) (dec : Bool) (G : Graph) (msg : EncodedUpdate) :
    Bool × Graph :=
  let r := deliver n m b dec G msg
  (r.isSome,r.getD G)

private noncomputable def deliveryByFields (n m b : ℕ) (dec : Bool) (G : Graph)
    (ns : List ℕ) (rs : List ℝ) : Bool × Graph := by
  classical
  exact match ns with
  | [0,id,u,v] =>
    let H := G ++ [⟨id,u,v,rs[0]?.getD 0⟩]
    if rs.length = 1 ∧ ¬dec ∧ ValidGraph n H ∧ H.length ≤ m ∧ WeightBound b n H
    then (true,H) else (false,G)
  | [1,id] =>
    if rs.length = 0 ∧ id ∈ G.map Edge.id
    then (true,G.filter (fun e => e.id ≠ id)) else (false,G)
  | _ => (false,G)

private theorem deliveryByFields_eq (n m b : ℕ) (dec : Bool) (G : Graph)
    (ns : List ℕ) (rs : List ℝ) :
    deliveryOutcome n m b dec G (ns,rs) = deliveryByFields n m b dec G ns rs := by
  classical
  unfold deliveryByFields
  split
  · rename_i id u v
    rcases rs with _ | ⟨w, rest⟩
    · simp [deliveryOutcome,deliver]
    · cases rest with
      | nil =>
        simp only [deliveryOutcome,deliver,List.length_cons,List.length_nil,zero_add,eq_self,true_and,
          List.getElem?_cons_zero,Option.getD_some]
        split <;> simp_all
      | cons z rest => simp [deliveryOutcome,deliver]
  · rename_i id
    cases rs with
    | nil =>
      have heq : id ∈ G.map Edge.id ↔ ∃ e ∈ G, e.id = id := by
        simp only [List.mem_map, and_comm]
      by_cases h : ∃ e ∈ G, e.id = id <;> simp [deliveryOutcome,deliver,heq,h]
    | cons w rest => simp [deliveryOutcome,deliver]
  · unfold deliveryOutcome deliver
    split <;> simp_all

theorem measurable_deliveryOutcome (n m b : ℕ) (dec : Bool) :
    Measurable (fun p : Graph × EncodedUpdate => deliveryOutcome n m b dec p.1 p.2) := by
  classical
  let run := fun p : List ℕ × (Graph × List ℝ) => deliveryByFields n m b dec p.2.1 p.1 p.2.2
  have hr : Measurable run := by
    apply measurable_from_prod_countable_right
    intro ns
    unfold run deliveryByFields
    dsimp only
    split
    · rename_i id u v
      let edge : Graph × List ℝ → Edge := fun p => ⟨id,u,v,p.2[0]?.getD 0⟩
      have he : Measurable edge := measurable_edgeMake.comp
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
          (measurable_realListRead Prod.snd (fun _ => 0) measurable_snd measurable_const))))
      let next := fun p : Graph × List ℝ => p.1 ++ [edge p]
      have hnext : Measurable next :=
        measurable_graphAppend _ _ measurable_fst (measurable_graphSingleton.comp he)
      have hsize : MeasurableSet {p : Graph × List ℝ | (next p).length ≤ m} :=
        measurableSet_le (measurable_graphLength.comp hnext) measurable_const
      have hshape : MeasurableSet {p : Graph × List ℝ | p.2.length = 1} :=
        measurableSet_eq_fun (measurable_realListLength.comp measurable_snd) measurable_const
      have hguard := hshape.inter ((MeasurableSet.const (p := ¬dec)).inter
        ((hnext (measurableSet_ValidGraph n)).inter (hsize.inter (hnext (measurableSet_WeightBound b n)))))
      exact (measurable_const.prodMk hnext).ite hguard (measurable_const.prodMk measurable_fst)
    · rename_i id
      have hshape : MeasurableSet {p : Graph × List ℝ | p.2.length = 0} :=
        measurableSet_eq_fun (measurable_realListLength.comp measurable_snd) measurable_const
      have hId : MeasurableSet {p : Graph × List ℝ | id ∈ p.1.map Edge.id} :=
        (measurable_graphIds.comp measurable_fst)
          (MeasurableSet.of_discrete : MeasurableSet {ids : List ℕ | id ∈ ids})
      have hf : Measurable (fun p : Graph × List ℝ => p.1.filter (fun e => e.id ≠ id)) :=
        measurable_graphFilter.comp (measurable_const.prodMk measurable_fst)
      exact (measurable_const.prodMk hf).ite (hshape.inter hId) (measurable_const.prodMk measurable_fst)
    · exact measurable_const.prodMk measurable_fst
  simpa only [Function.comp_def, run, ← deliveryByFields_eq] using
    hr.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- The strategy observes the history and the machine's finite output
count. The recorded snapshots themselves are only needed in the pathwise
correctness proof. -/
structure MeasurableOnlineState {α : Type*} [MeasurableSpace α]
    (s : α → InteractionState) : Prop where
  machine : MeasurableRAM (fun x => (s x).machine)
  graph : Measurable (fun x => (s x).G)
  message : Measurable (fun x => (s x).message)
  history : Measurable (fun x => (s x).history)
  yields : Measurable (fun x => (s x).outputs.length)
  work : Measurable (fun x => (s x).work)
  done : Measurable (fun x => (s x).done)

theorem measurableOnlineState_select {α : Type*} [MeasurableSpace α] (s : ℕ → α → InteractionState)
    (i : α → ℕ) (hs : ∀ k, MeasurableOnlineState (s k)) (hi : Measurable i) :
    MeasurableOnlineState (fun x => s (i x) x) := by
  refine ⟨measurableRAM_select (fun k x => (s k x).machine) i (fun k => (hs k).machine) hi,
    ?_,?_,?_,?_,?_,?_⟩
  · exact measurable_ramLookup (fun x k => (s k x).G) i (fun k => (hs k).graph) hi
  · exact measurable_ramLookup (fun x k => (s k x).message) i (fun k => (hs k).message) hi
  · exact measurable_ramLookup (fun x k => (s k x).history) i (fun k => (hs k).history) hi
  · exact measurable_ramLookup (fun x k => (s k x).outputs.length) i (fun k => (hs k).yields) hi
  · exact measurable_ramLookup (fun x k => (s k x).work) i (fun k => (hs k).work) hi
  · exact measurable_ramLookup (fun x k => (s k x).done) i (fun k => (hs k).done) hi

theorem measurableOnlineState_ite {α : Type*} [MeasurableSpace α]
    (s t : α → InteractionState) (hs : MeasurableOnlineState s) (ht : MeasurableOnlineState t)
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x}) :
    MeasurableOnlineState (fun x => if p x then s x else t x) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have h := measurableRAM_ite hp (fun x => (s x).machine) (fun x => (t x).machine) hs.machine ht.machine
    simpa only [apply_ite InteractionState.machine] using h
  · simpa only [apply_ite InteractionState.G] using hs.graph.ite hp ht.graph
  · simpa only [apply_ite InteractionState.message] using hs.message.ite hp ht.message
  · simpa only [apply_ite InteractionState.history] using hs.history.ite hp ht.history
  · simpa only [apply_ite (fun u : InteractionState => u.outputs.length)] using hs.yields.ite hp ht.yields
  · simpa only [apply_ite InteractionState.work] using hs.work.ite hp ht.work
  · simpa only [apply_ite InteractionState.done] using hs.done.ite hp ht.done

private theorem measurable_yieldBranch {α : Type*} [MeasurableSpace α]
    (n m b T : ℕ) (dec : Bool) (S : Strategy) (hS : Measurable S)
    (s : α → InteractionState) (hs : MeasurableOnlineState s) :
    MeasurableOnlineState (fun x =>
      let q := s x
      let H := readOutput q.machine
      let outs := q.outputs ++ [⟨q.G,H,q.work+1⟩]
      let hist : History :=
        (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
          q.history.2.1 ++ H.map Edge.weight, q.history.2.2)
      let next := {q with
        machine := {q.machine with pc := q.machine.pc+1}
        history := hist
        outputs := outs
        work := q.work+1}
      if T+1 ≤ outs.length then {next with done := true}
      else
        let msg := S hist
        match deliver n m b dec q.G msg with
        | none => {next with done := true}
        | some G' => {next with
            G := G'
            message := msg
            history := (hist.1 ++ msg.1, hist.2.1 ++ msg.2, hist.2.2)}) := by
  classical
  let outs := fun x => (s x).outputs ++ [⟨(s x).G,readOutput (s x).machine,(s x).work+1⟩]
  let hist : α → History := fun x =>
    let q := s x
    let H := readOutput q.machine
    (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
      q.history.2.1 ++ H.map Edge.weight, q.history.2.2)
  let next := fun x => {s x with
    machine := {(s x).machine with pc := (s x).machine.pc+1}
    history := hist x
    outputs := outs x
    work := (s x).work+1}
  let msg := fun x => S (hist x)
  let result := fun x => deliveryOutcome n m b dec (s x).G (msg x)
  let rejected := fun x => {next x with done := true}
  let accepted := fun x => {next x with
    G := (result x).2
    message := msg x
    history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)}
  have hHist : Measurable hist := measurable_yieldHistory s hs.machine hs.work hs.history
  have hMsg : Measurable msg := hS.comp hHist
  have hResult : Measurable result := (measurable_deliveryOutcome n m b dec).comp (hs.graph.prodMk hMsg)
  have hNext : MeasurableOnlineState next := by
    have hOut : Measurable (fun x => (outs x).length) := by
      simpa only [outs,List.length_append,List.length_cons,List.length_nil] using hs.yields.add_const 1
    exact ⟨measurableRAM_setPC hs.machine _ (hs.machine.pc.add_const 1),
      hs.graph,hs.message,hHist,hOut,hs.work.add_const 1,hs.done⟩
  have hReject : MeasurableOnlineState rejected :=
    ⟨hNext.machine,hNext.graph,hNext.message,hNext.history,hNext.yields,hNext.work,measurable_const⟩
  have hAccept : MeasurableOnlineState accepted := by
    have hNatAppend : Measurable (fun p : List ℕ × List ℕ => p.1 ++ p.2) :=
      (continuous_of_discreteTopology : Continuous (fun p : List ℕ × List ℕ => p.1 ++ p.2)).measurable
    have hn := hNatAppend.comp ((measurable_fst.comp hHist).prodMk (measurable_fst.comp hMsg))
    have hr := measurable_realListAppend _ _ (measurable_fst.comp (measurable_snd.comp hHist))
      (measurable_snd.comp hMsg)
    have hu := hn.prodMk (hr.prodMk (measurable_snd.comp (measurable_snd.comp hHist)))
    exact ⟨hNext.machine,measurable_snd.comp hResult,hMsg,hu,hNext.yields,hNext.work,hNext.done⟩
  change MeasurableOnlineState (fun x =>
    if T+1 ≤ (outs x).length then rejected x
    else
      match deliver n m b dec (s x).G (msg x) with
      | none => rejected x
      | some H =>
        {next x with
          G := H
          message := msg x
          history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)})
  apply measurableOnlineState_ite rejected _ hReject _
    (measurableSet_le measurable_const hNext.yields)
  have hEq : (fun x => match deliver n m b dec (s x).G (msg x) with
    | none => rejected x
    | some H => {next x with
        G := H
        message := msg x
        history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)}) =
      fun x => if (result x).1 = true then accepted x else rejected x := by
    funext x
    cases he : deliver n m b dec (s x).G (msg x) <;> simp [result,deliveryOutcome,accepted,he]
  rw [hEq]
  exact measurableOnlineState_ite accepted rejected hAccept hReject
    (measurableSet_eq_fun (measurable_fst.comp hResult) measurable_const)

theorem measurable_onlineStep {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S)
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i))
    (s : α → InteractionState) (hs : MeasurableOnlineState s) :
    MeasurableOnlineState (fun x => onlineStep P n m b T ε G dec S (ω x) (s x)) := by
  classical
  let atPC := fun (k : ℕ) x => {s x with machine := {(s x).machine with pc := k}}
  let execAt := fun (k : ℕ) x => onlineStep P n m b T ε G dec S (ω x) (atPC k x)
  have fixed (k : ℕ) : MeasurableOnlineState (execAt k) := by
    have hx : MeasurableOnlineState (atPC k) :=
      ⟨measurableRAM_setPC hs.machine _ measurable_const, hs.graph,hs.message,hs.history,
        hs.yields,hs.work,hs.done⟩
    have hn := measurableRAM_setPC hx.machine (fun _ => k+1) measurable_const
    have hw := hs.work.add_const 1
    have idle : MeasurableSet {x : α | (s x).done = true ∨ (s x).machine.halted = true} :=
      (measurableSet_eq_fun hs.done measurable_const).union
        (measurableSet_eq_fun hs.machine.halted measurable_const)
    unfold execAt onlineStep
    apply measurableOnlineState_ite _ _ hx _ idle
    dsimp only [atPC]
    cases he : P[k]? with
    | none =>
      exact ⟨⟨measurable_const,measurable_const,hs.machine.nr,hs.machine.rr,hs.machine.nm,hs.machine.rm⟩,
        hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
    | some op =>
      cases op with
      | core ins =>
        exact ⟨measurableRAM_arithmeticStep _ _ hx.machine,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | inputNat d a =>
        have h : Measurable (fun x => ((initialNatInput n m G)[(s x).machine.nr a]?).getD 0) :=
          (measurable_from_nat : Measurable (fun i => ((initialNatInput n m G)[i]?).getD 0)).comp (hs.machine.nr a)
        exact ⟨measurableRAM_setNat hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | inputReal d a =>
        have h : Measurable (fun x => ((initialRealInput ε G)[(s x).machine.nr a]?).getD (0 : ℝ)) :=
          (measurable_from_nat : Measurable (fun i => ((initialRealInput ε G)[i]?).getD (0 : ℝ))).comp
            (hs.machine.nr a)
        exact ⟨measurableRAM_setReal hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | updateNat d a =>
        have h : Measurable (fun x => (s x).message.1[(s x).machine.nr a]?.getD 0) :=
          measurable_ramLookup (fun x i => (s x).message.1[i]?.getD 0) _
            (fun i => (continuous_listRead 0 i).measurable.comp (measurable_fst.comp hs.message))
            (hs.machine.nr a)
        exact ⟨measurableRAM_setNat hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | updateReal d a =>
        have h := measurable_realListRead _ _ (measurable_snd.comp hs.message) (hs.machine.nr a)
        exact ⟨measurableRAM_setReal hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | uniform d =>
        let draws := fun x => (s x).history.2.2
        let value := fun x => ω x (draws x).length
        have hdraws : Measurable draws := measurable_snd.comp (measurable_snd.comp hs.history)
        have hvalue : Measurable value :=
          measurable_ramLookup ω _ hω (measurable_realListLength.comp hdraws)
        have hsingle : Measurable (fun x : ℝ => ([x] : List ℝ)) :=
          (List.continuous_cons.comp (continuous_id.prodMk continuous_const)).measurable
        have ht := measurable_realListAppend draws (fun x => [value x]) hdraws (hsingle.comp hvalue)
        have hhist := (measurable_fst.comp hs.history).prodMk
          ((measurable_fst.comp (measurable_snd.comp hs.history)).prodMk ht)
        exact ⟨measurableRAM_setReal hn _ _ hvalue,hs.graph,hs.message,hhist,hs.yields,hw,hs.done⟩
      | yield => exact measurable_yieldBranch n m b T dec S hS (atPC k) hx
  exact measurableOnlineState_select execAt (fun x => (s x).machine.pc) fixed hs.machine.pc

theorem measurable_interaction {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S)
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)) (k : ℕ) :
    MeasurableOnlineState (fun x => interaction P n m b T ε G dec S (ω x) k) := by
  induction k with
  | zero =>
    exact ⟨⟨measurable_const,measurable_const,fun _ => measurable_const,fun _ => measurable_const,
        fun _ => measurable_const,fun _ => measurable_const⟩,
      measurable_const,measurable_const,measurable_const,measurable_const,measurable_const,measurable_const⟩
  | succ k ih =>
    simpa only [interaction,Function.iterate_succ_apply'] using
      measurable_onlineStep P n m b T ε G dec S hS ω hω _ ih

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-replay.lean -/
section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace AdaptiveRefresh.Main.Reduction

private instance : BorelSpace (List ℝ) := ⟨rfl⟩
private instance : BorelSpace (List ℕ) := ⟨rfl⟩

/-- Extend a visible finite sequence of draws to a tape for deterministic replay. -/
def replayTape (hist : History) : ℕ → ℝ := fun i => hist.2.2[i]?.getD 0

private theorem continuous_listLookup (i : ℕ) :
    Continuous (fun l : List ℝ => l[i]?.getD 0) := by
  induction i with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact tendsto_fst
  | succ i ih =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact Tendsto.comp (ih.continuousAt (x := l)) tendsto_snd

theorem measurable_replayTape : Measurable replayTape := by
  apply measurable_pi_iff.mpr
  intro i
  exact (continuous_listLookup i).measurable.comp (measurable_snd.comp measurable_snd)

/-- Replacing the tape after the draws consumed by a single step preserves
the entire state, including the adaptive strategy's response at a yield. -/
theorem onlineStep_visibleTape (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω ν : ℕ → ℝ) (s : InteractionState) :
    let f := onlineStep P n m b T ε G dec S
    s.history.2.2.length ≤ (f ω s).history.2.2.length ∧
      ((∀ i < (f ω s).history.2.2.length, ω i = ν i) → f ω s = f ν s) := by
  classical
  dsimp only
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, inactive]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => exact ⟨le_rfl, fun _ => rfl⟩
    | some op =>
      cases op with
      | uniform dst =>
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        refine ⟨by omega, fun h => ?_⟩
        rw [h s.history.2.2.length (by omega)]
      | yield =>
        dsimp only
        split
        · exact ⟨le_rfl, fun _ => rfl⟩
        · split <;> exact ⟨le_rfl, fun _ => rfl⟩
      | _ => exact ⟨le_rfl, fun _ => rfl⟩

theorem interaction_visibleTape (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω ν : ℕ → ℝ) (k : ℕ) :
    let run := interaction P n m b T ε G dec S
    (∀ i < (run ω k).history.2.2.length, ω i = ν i) → run ω k = run ν k := by
  dsimp only
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    simp only [interaction, Function.iterate_succ_apply'] at ih ⊢
    intro ha
    have step := onlineStep_visibleTape P n m b T ε G dec S ω ν
      ((onlineStep P n m b T ε G dec S ω)^[k] {G := G})
    exact (step.2 ha).trans (congrArg _ (ih fun i hi => ha i (hi.trans_le step.1)))

theorem onlineStep_draws (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length] := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, inactive]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => exact Or.inl rfl
    | some op =>
      cases op with
      | uniform => exact Or.inr rfl
      | yield =>
        dsimp only
        split
        · exact Or.inl rfl
        · split <;> exact Or.inl rfl
      | _ => exact Or.inl rfl

/-- The draw list recorded by the environment really is the initial segment of its tape. -/
theorem interaction_draws (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ) :
    let l := (interaction P n m b T ε G dec S ω k).history.2.2
    ∀ i < l.length, l[i]? = some (ω i) := by
  induction k with
  | zero => simp [interaction]
  | succ k ih =>
    let q := interaction P n m b T ε G dec S ω k
    simp only [interaction, Function.iterate_succ_apply']
    change ∀ i < (onlineStep P n m b T ε G dec S ω q).history.2.2.length,
      (onlineStep P n m b T ε G dec S ω q).history.2.2[i]? = some (ω i)
    rcases onlineStep_draws P n m b T ε G dec S ω q with h | h
    · rw [h]
      exact ih
    · rw [h]
      intro i hi
      by_cases hlt : i < q.history.2.2.length
      · rw [List.getElem?_append_left hlt]
        exact ih i hlt
      · have heq : i = q.history.2.2.length := by simp at hi; omega
        simp [heq]

theorem interaction_replay (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ) :
    let run := interaction P n m b T ε G dec S
    run ω k = run (replayTape (run ω k).history) k := by
  apply interaction_visibleTape
  intro i hi
  simp [replayTape, interaction_draws P n m b T ε G dec S ω k i hi]

private def replayHit (isMatch : History → ℕ → Prop) (h : History) (k : ℕ) : Prop :=
  isMatch h k ∨ k = 0 ∧ ¬ ∃ j, isMatch h j

private theorem replayHit_exists (isMatch : History → ℕ → Prop) (h : History) :
    ∃ k, replayHit isMatch h k := by
  by_cases hit : ∃ j, isMatch h j
  · obtain ⟨j, hj⟩ := hit
    exact ⟨j, Or.inl hj⟩
  · exact ⟨0, Or.inr ⟨rfl, hit⟩⟩

noncomputable def replayIndex (isMatch : History → ℕ → Prop) (h : History) : ℕ := by
  classical
  exact Nat.find (replayHit_exists isMatch h)

theorem replayIndex_spec (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j) : isMatch h (replayIndex isMatch h) := by
  classical
  exact (Nat.find_spec (replayHit_exists isMatch h)).elim id (fun hf => (hf.2 hit).elim)

theorem measurable_replayIndex (isMatch : History → ℕ → Prop)
    (hm : ∀ k, MeasurableSet {h | isMatch h k}) : Measurable (replayIndex isMatch) := by
  classical
  apply measurable_find (replayHit_exists isMatch)
  intro k
  by_cases hk : k = 0
  · have allHits : MeasurableSet {h | ∃ j, isMatch h j} := by
      simpa only [Set.ofPred_exists] using MeasurableSet.iUnion hm
    subst k
    have hc : MeasurableSet {h | ¬ ∃ j, isMatch h j} := by
      convert allHits.compl using 1
      ext h
      simp
    simpa only [replayHit, true_and, Set.ofPred_or] using (hm 0).union hc
  · simpa [replayHit, hk] using hm k

/-- Selecting the encoded update from the first matching finite replay
preserves measurability on the whole strategy domain, including unreachable histories. -/
theorem measurable_replayResponse (isMatch : History → ℕ → Prop)
    (response : ℕ → History → EncodedUpdate) (hm : ∀ k, MeasurableSet {h | isMatch h k})
    (hr : ∀ k, Measurable (response k)) :
    Measurable (fun h => response (replayIndex isMatch h) h) := by
  have joint : Measurable (fun z : ℕ × History => response z.1 z.2) :=
    measurable_from_prod_countable_right hr
  exact joint.comp ((measurable_replayIndex isMatch hm).prodMk measurable_id)

/-- Count the yields visible to the child at a strategy call. The natural
transcript includes a two-field header, three fields per edge, and the
valid update between consecutive headers. -/
def countRecordedYields : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] | _+1, [_] => 0
  | fuel+1, _ :: len :: fields =>
    match fields.drop (3*len) with
    | 0 :: _ :: _ :: _ :: rest => 1 + countRecordedYields fuel rest
    | 1 :: _ :: rest => 1 + countRecordedYields fuel rest
    | _ => 1

def childYieldCount (h : History) : ℕ := countRecordedYields h.1.length h.1

theorem measurable_childYieldCount : Measurable childYieldCount := by
  have hc : Continuous (fun ns : List ℕ => countRecordedYields ns.length ns) :=
    continuous_of_discreteTopology
  exact hc.measurable.comp measurable_fst

private def frameFields (work : ℕ) (G : Graph) : List ℕ :=
  work :: G.length :: G.flatMap (fun e => [e.id, e.u, e.v])

private theorem framePayload_length (G : Graph) :
    (G.flatMap fun e => [e.id,e.u,e.v]).length = 3*G.length := by
  induction G with
  | nil => simp
  | cons e es ih => simp [ih, Nat.mul_succ]

theorem countRecordedYields_last (fuel work : ℕ) (G : Graph) :
    countRecordedYields (fuel+1) (frameFields work G) = 1 := by
  unfold frameFields
  rw [countRecordedYields, ← framePayload_length G, List.drop_length]

theorem countRecordedYields_insert (fuel work id u v : ℕ) (G : Graph) (rest : List ℕ) :
    countRecordedYields (fuel+1) (frameFields work G ++ [0,id,u,v] ++ rest) =
      1 + countRecordedYields fuel rest := by
  simp [frameFields, countRecordedYields, ← framePayload_length G, List.append_assoc]

theorem countRecordedYields_delete (fuel work id : ℕ) (G : Graph) (rest : List ℕ) :
    countRecordedYields (fuel+1) (frameFields work G ++ [1,id] ++ rest) =
      1 + countRecordedYields fuel rest := by
  simp [frameFields, countRecordedYields, ← framePayload_length G, List.append_assoc]

/-- The natural part of a live child transcript consists of completed
yield and update pairs. The random draws are recorded separately. -/
inductive RecordedUpdatePrefix : ℕ → List ℕ → Prop
  | empty : RecordedUpdatePrefix 0 []
  | insert (work : ℕ) (G : Graph) (id u v : ℕ) {k : ℕ} {tail : List ℕ} :
      RecordedUpdatePrefix k tail →
      RecordedUpdatePrefix (k+1) (frameFields work G ++ [0,id,u,v] ++ tail)
  | delete (work : ℕ) (G : Graph) (id : ℕ) {k : ℕ} {tail : List ℕ} :
      RecordedUpdatePrefix k tail →
      RecordedUpdatePrefix (k+1) (frameFields work G ++ [1,id] ++ tail)

theorem RecordedUpdatePrefix.append {k l : ℕ} {xs ys : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (hy : RecordedUpdatePrefix l ys) :
    RecordedUpdatePrefix (k+l) (xs++ys) := by
  induction hx with
  | empty => simpa using hy
  | insert work G id u v _ ih =>
    simpa only [List.append_assoc,Nat.succ_add] using RecordedUpdatePrefix.insert work G id u v ih
  | delete work G id _ ih =>
    simpa only [List.append_assoc,Nat.succ_add] using RecordedUpdatePrefix.delete work G id ih

theorem RecordedUpdatePrefix.snocInsert {k : ℕ} {xs : List ℕ} (hx : RecordedUpdatePrefix k xs)
    (work : ℕ) (G : Graph) (id u v : ℕ) :
    RecordedUpdatePrefix (k+1) (xs ++ frameFields work G ++ [0,id,u,v]) := by
  simpa only [List.append_nil,List.append_assoc] using
    hx.append (RecordedUpdatePrefix.insert work G id u v RecordedUpdatePrefix.empty)

theorem RecordedUpdatePrefix.snocDelete {k : ℕ} {xs : List ℕ} (hx : RecordedUpdatePrefix k xs)
    (work : ℕ) (G : Graph) (id : ℕ) :
    RecordedUpdatePrefix (k+1) (xs ++ frameFields work G ++ [1,id]) := by
  simpa only [List.append_nil,List.append_assoc] using
    hx.append (RecordedUpdatePrefix.delete work G id RecordedUpdatePrefix.empty)

private theorem RecordedUpdatePrefix.length_ge {k : ℕ} {xs : List ℕ}
    (hx : RecordedUpdatePrefix k xs) : k ≤ xs.length := by
  induction hx with
  | empty => rfl
  | insert _ _ _ _ _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | delete _ _ _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem RecordedUpdatePrefix.count_snocFrame {k : ℕ} {xs : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (fuel work : ℕ) (G : Graph) (hfuel : k+1 ≤ fuel) :
    countRecordedYields fuel (xs ++ frameFields work G) = k+1 := by
  induction hx generalizing fuel with
  | empty =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simpa only [List.nil_append] using countRecordedYields_last f work G
  | @insert tw old id u v n tail ht ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [List.append_assoc _ tail, countRecordedYields_insert, ih f (by omega)]
    omega
  | @delete tw old id n tail ht ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [List.append_assoc _ tail, countRecordedYields_delete, ih f (by omega)]
    omega

def preYieldHistory (s : InteractionState) : History :=
  let out := readOutput s.machine
  (s.history.1 ++ [s.work+1,out.length] ++ out.flatMap (fun e => [e.id,e.u,e.v]),
    s.history.2.1 ++ out.map Edge.weight, s.history.2.2)

theorem childYieldCount_preYieldHistory {s : InteractionState}
    (h : RecordedUpdatePrefix s.outputs.length s.history.1) :
    childYieldCount (preYieldHistory s) = s.outputs.length+1 := by
  have hFrame : (preYieldHistory s).1 = s.history.1 ++ frameFields (s.work+1) (readOutput s.machine) := by
    simp [preYieldHistory,frameFields,List.append_assoc]
  unfold childYieldCount
  rw [hFrame]
  apply h.count_snocFrame
  have hl := h.length_ge
  simp [frameFields]
  omega

theorem onlineStep_liveYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (horizon : s.outputs.length+1 < T+1) (G' : Graph)
    (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G') :
    let h := preYieldHistory s
    let msg := S h
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        G := G'
        message := msg
        history := (h.1 ++ msg.1,h.2.1 ++ msg.2,h.2.2)} := by
  have ht : ¬T+1 ≤ s.outputs.length+1 := Nat.not_le_of_lt horizon
  dsimp only [preYieldHistory] at hdelivered ⊢
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch,
    List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ht,hdelivered]

theorem onlineStep_finalYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (hfinal : T+1 ≤ s.outputs.length+1 ∨ deliver n m b dec s.G (S (preYieldHistory s)) = none) :
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        history := preYieldHistory s
        done := true} := by
  by_cases ht : T+1 ≤ s.outputs.length+1
  · simp [onlineStep,hd,hh,hfetch,ht,preYieldHistory]
  · have hnone := hfinal.resolve_left ht
    dsimp only [preYieldHistory] at hnone ⊢
    simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch,
      List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ht,hnone]

theorem onlineStep_yield_outputs (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield) :
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] := by
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch]
  split
  · rfl
  · split <;> rfl

theorem onlineStep_nonYield_done (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield) :
    (onlineStep P n m b T ε G dec S ω s).done = s.done := by
  by_cases hinactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,hinactive]
  · cases op <;> simp [onlineStep,hinactive,hfetch] at hny ⊢

theorem onlineStep_nonYield_fields (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield) :
    let u := onlineStep P n m b T ε G dec S ω s
    u.G = s.G ∧ u.work = s.work+1 ∧ u.outputs = s.outputs ∧
      u.message = s.message ∧ u.history.1 = s.history.1 := by
  cases op <;> simp [onlineStep,hd,hh,hfetch] at hny ⊢

theorem RecordedUpdatePrefix.after_liveYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : RecordedUpdatePrefix s.outputs.length s.history.1)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some .yield) (horizon : s.outputs.length+1 < T+1)
    (G' : Graph) (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G')
    (hshape : (∃ i u v, (S (preYieldHistory s)).1 = [0,i,u,v]) ∨
      ∃ i, (S (preYieldHistory s)).1 = [1,i]) :
    let t := onlineStep P n m b T ε G dec S ω s
    RecordedUpdatePrefix t.outputs.length t.history.1 := by
  dsimp only
  rw [onlineStep_liveYield P n m b T ε G dec S ω s hd hh hf horizon G' hdelivered]
  have hFrame : (preYieldHistory s).1 = s.history.1 ++ frameFields (s.work+1) (readOutput s.machine) := by
    simp [preYieldHistory,frameFields,List.append_assoc]
  change RecordedUpdatePrefix (s.outputs ++ [_]).length ((preYieldHistory s).1 ++ (S (preYieldHistory s)).1)
  rw [hFrame,List.length_append]
  rcases hshape with ⟨i,u,v,hm⟩ | ⟨i,hm⟩
  · rw [hm]
    exact h.snocInsert (s.work+1) (readOutput s.machine) i u v
  · rw [hm]
    exact h.snocDelete (s.work+1) (readOutput s.machine) i

def parentYieldMatches (P : OnlineProgram) (ordinal : ℕ) (s : InteractionState) : Prop :=
  s.done = false ∧ s.machine.halted = false ∧
    P[s.machine.pc]? = some .yield ∧ s.outputs.length+1 = ordinal

noncomputable def replayParent (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (h : History) (k : ℕ) : InteractionState :=
  interaction P n m b T ε G false S (replayTape h) k

/-- From the visible child transcript, inspect the matching parent yield.
The translator can use the current parent graph to reject an invalid delivery. -/
noncomputable def inducedWeightedStrategy (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (translate : Graph → EncodedUpdate → EncodedUpdate) :
    Strategy := fun h =>
  let run := replayParent P n m b T ε G S
  let k := replayIndex (fun x j => parentYieldMatches P (childYieldCount x) (run x j)) h
  let state := run h k
  translate state.G (S (preYieldHistory state))

theorem inducedWeightedStrategy_at_yield (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (translate : Graph → EncodedUpdate → EncodedUpdate)
    (h : History) (k : ℕ)
    (hit : parentYieldMatches P (childYieldCount h) (replayParent P n m b T ε G S h k))
    (unique : ∀ j, parentYieldMatches P (childYieldCount h) (replayParent P n m b T ε G S h j) →
      j = k) :
    let state := replayParent P n m b T ε G S h k
    inducedWeightedStrategy P n m b T ε G S translate h =
      translate state.G (S (preYieldHistory state)) := by
  unfold inducedWeightedStrategy
  dsimp only
  let test := fun x j => parentYieldMatches P (childYieldCount x) (replayParent P n m b T ε G S x j)
  have hk : replayIndex test h = k := unique _ (replayIndex_spec test h ⟨k, hit⟩)
  rw [hk]

theorem onlineStep_yieldCount (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let u := onlineStep P n m b T ε G dec S ω s
    s.outputs.length ≤ u.outputs.length ∧
      (parentYieldMatches P (s.outputs.length+1) s → u.outputs.length = s.outputs.length+1) := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · rcases inactive with hd | hh <;> simp [onlineStep, parentYieldMatches, *]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => simp [parentYieldMatches, he]
    | some op =>
      cases op with
      | yield =>
        dsimp only
        split
        · simp
        · split <;> simp
      | _ => simp [parentYieldMatches, he]

theorem onlineStep_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,inactive]
  · simp only [onlineStep,if_neg inactive]
    cases hf : P[s.machine.pc]? with
    | none => simp
    | some op =>
      cases op <;> simp
      split
      · simp
      · split <;> simp

theorem interaction_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    exact ih.trans (onlineStep_outputs_prefix P n m b T ε G dec S ω _)

theorem interaction_after_inactive (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true) :
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω j) = _
    rw [ih]
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω i) =
      interaction P n m b T ε G dec S ω i
    simp [onlineStep,hinactive]

theorem interaction_first_done (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (last : ℕ)
    (hdone : (interaction P n m b T ε G dec S ω last).done = true) :
    ∃ first ≤ last, (interaction P n m b T ε G dec S ω first).done = true ∧
      interaction P n m b T ε G dec S ω first = interaction P n m b T ε G dec S ω last ∧
      ∀ i < first, let s := interaction P n m b T ε G dec S ω i
        s.done = false ∧ s.machine.halted = false ∧ s.machine.pc < P.length := by
  classical
  let run := interaction P n m b T ε G dec S ω
  let witness : ∃ k, (run k).done = true := ⟨last,hdone⟩
  let first := Nat.find witness
  have hFirst : (run first).done = true := Nat.find_spec witness
  have hle : first ≤ last := Nat.find_min' witness hdone
  refine ⟨first,hle,hFirst,(interaction_after_inactive P n m b T ε G dec S ω hle (Or.inl hFirst)).symm,?_⟩
  intro i hi
  let s := run i
  have hd : s.done = false := Bool.eq_false_iff.mpr (Nat.find_min witness hi)
  have hh : s.machine.halted = false := by
    apply Bool.eq_false_iff.mpr
    intro hhalt
    have heq := interaction_after_inactive P n m b T ε G dec S ω hi.le (Or.inr hhalt)
    have hbad : (run first).done = false := (congrArg InteractionState.done heq).trans hd
    rw [hFirst] at hbad
    contradiction
  refine ⟨hd,hh,?_⟩
  change s.machine.pc < P.length
  by_contra! hout
  have hfetch : P[s.machine.pc]? = none := List.getElem?_eq_none hout
  have hNext : run (i+1) = {s with machine := {s.machine with halted := true},work := s.work+1} := by
    change (onlineStep P n m b T ε G dec S ω)^[i+1] {G := G} = _
    rw [Function.iterate_succ_apply']
    change onlineStep P n m b T ε G dec S ω s = _
    simp [onlineStep,hd,hh,hfetch]
  have hnHalt : (run (i+1)).machine.halted = true := by rw [hNext]
  have hnDone : (run (i+1)).done = false := by rw [hNext]; exact hd
  have hEnd := interaction_after_inactive P n m b T ε G dec S ω (show i+1 ≤ first by omega)
    (Or.inr hnHalt)
  have hBad : (run first).done = false := (congrArg InteractionState.done hEnd).trans hnDone
  rw [hFirst] at hBad
  contradiction

theorem interaction_work_of_active (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (ticks : ℕ)
    (h : ∀ i < ticks, let s := interaction P n m b T ε G dec S ω i
      s.done = false ∧ s.machine.halted = false) :
    (interaction P n m b T ε G dec S ω ticks).work = ticks := by
  induction ticks with
  | zero => rfl
  | succ ticks ih =>
    let s := interaction P n m b T ε G dec S ω ticks
    have hw := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _)))
    obtain ⟨hd,hh⟩ := h ticks (Nat.lt_succ_self _)
    unfold interaction
    rw [Function.iterate_succ_apply']
    change (onlineStep P n m b T ε G dec S ω s).work = _
    have hstep : (onlineStep P n m b T ε G dec S ω s).work = s.work+1 := by
      simp only [onlineStep,show s.done = false from hd,show s.machine.halted = false from hh,
        Bool.false_eq_true,or_self,if_false]
      cases he : P[s.machine.pc]? with
      | none => rfl
      | some op =>
        cases op
        all_goals try rfl
        dsimp only
        split
        · rfl
        · split <;> rfl
    rw [hstep,show s.work = ticks from hw]

theorem parentYieldMatches_unique (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (ord i j : ℕ) :
    let run := interaction P n m b T ε G dec S ω
    parentYieldMatches P ord (run i) → parentYieldMatches P ord (run j) → i = j := by
  let run := interaction P n m b T ε G dec S ω
  have step k : run (k+1) = onlineStep P n m b T ε G dec S ω (run k) := by
    simp [run, interaction, Function.iterate_succ_apply']
  have mono : Monotone (fun k => (run k).outputs.length) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [step]
    exact (onlineStep_yieldCount P n m b T ε G dec S ω (run k)).1
  have excl (a b' : ℕ) (hlt : a < b') (ha : parentYieldMatches P ord (run a))
      (hb : parentYieldMatches P ord (run b')) : False := by
    have h := (onlineStep_yieldCount P n m b T ε G dec S ω (run a)).2 (ha.2.2.2.symm ▸ ha)
    rw [← step] at h
    have hm := mono (Nat.succ_le_of_lt hlt)
    change (run (a+1)).outputs.length ≤ (run b').outputs.length at hm
    obtain ⟨_, _, _, ha'⟩ := ha
    obtain ⟨_, _, _, hb'⟩ := hb
    omega
  dsimp only
  intro hi hj
  exact le_antisymm (le_of_not_gt fun h => excl j i h hj hi)
    (le_of_not_gt fun h => excl i j h hi hj)

theorem inducedWeightedStrategy_correct (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (translate : Graph → EncodedUpdate → EncodedUpdate)
    (ω : ℕ → ℝ) (h : History) (k : ℕ) :
    let s := interaction P n m b T ε G false S ω k
    h.2.2 = s.history.2.2 → parentYieldMatches P (childYieldCount h) s →
    inducedWeightedStrategy P n m b T ε G S translate h =
      translate s.G (S (preYieldHistory s)) := by
  dsimp only
  intro hdraw hit
  have htape : replayTape h = replayTape (interaction P n m b T ε G false S ω k).history := by
    funext i
    simp [replayTape, hdraw]
  have heq : replayParent P n m b T ε G S h k = interaction P n m b T ε G false S ω k := by
    rw [replayParent, htape]
    exact (interaction_replay P n m b T ε G false S ω k).symm
  rw [← heq] at hit ⊢
  apply inducedWeightedStrategy_at_yield _ _ _ _ _ _ _ _ _ _ _ hit
  intro j hj
  exact parentYieldMatches_unique P n m b T ε G false S (replayTape h) _ j k hj hit

/-- The child strategy constructed by replay is measurable whenever the
graph-and-message translation is measurable. -/
theorem inducedWeightedStrategy_measurable (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (translate : Graph → EncodedUpdate → EncodedUpdate)
    (htranslate : Measurable (fun p : Graph × EncodedUpdate => translate p.1 p.2)) :
    Measurable (inducedWeightedStrategy P n m b T ε G S translate) := by
  let run := replayParent P n m b T ε G S
  have hrun (k : ℕ) : MeasurableOnlineState (fun h => run h k) :=
    measurable_interaction P n m b T ε G false S hS replayTape
      (measurable_pi_iff.mp measurable_replayTape) k
  let isMatch := fun h k => parentYieldMatches P (childYieldCount h) (run h k)
  have hm (k : ℕ) : MeasurableSet {h | isMatch h k} := by
    have hpc : MeasurableSet {h | P[(run h k).machine.pc]? = some .yield} :=
      (hrun k).machine.pc (MeasurableSet.of_discrete : MeasurableSet {pc : ℕ | P[pc]? = some .yield})
    change MeasurableSet {h | (run h k).done = false ∧ (run h k).machine.halted = false ∧
      P[(run h k).machine.pc]? = some .yield ∧ (run h k).outputs.length+1 = childYieldCount h}
    exact (measurableSet_eq_fun (hrun k).done measurable_const).inter
      ((measurableSet_eq_fun (hrun k).machine.halted measurable_const).inter
        (hpc.inter (measurableSet_eq_fun ((hrun k).yields.add_const 1) measurable_childYieldCount)))
  let reply := fun k h => translate (run h k).G (S (preYieldHistory (run h k)))
  have hr (k : ℕ) : Measurable (reply k) := by
    have hh : Measurable (fun h => preYieldHistory (run h k)) :=
      measurable_yieldHistory _ (hrun k).machine (hrun k).work (hrun k).history
    exact htranslate.comp ((hrun k).graph.prodMk (hS.comp hh))
  exact measurable_replayResponse isMatch reply hm hr

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-simulation.lean -/
section
set_option autoImplicit false
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.Reduction

/-- The projection onto the child machine, its two input buffers, and the
weighted output mirror at a translated child instruction boundary. -/
structure LiftedMachineReady (n m K g : ℕ) (ε lower ratio : ℝ) (G : Graph)
    (c : InteractionState) (p : ArithmeticState) : Prop where
  project : virtualState p c.machine.pc = c.machine
  layout : LiftedLayout p n m K g lower ratio
  initialInput : VirtualInitialBuffer p (n*K) m (ε/2) G
  updateInput : VirtualUpdateBuffer p c.message
  mirror : LegalRowMirror n (n*K) m (fun k => lower*ratio^k) c.machine p

theorem LiftedMachineReady.setPC {n m K g : ℕ} {ε lower ratio : ℝ} {G : Graph}
    {c : InteractionState} {p : ArithmeticState}
    (h : LiftedMachineReady n m K g ε lower ratio G c p) (pc : ℕ) :
    LiftedMachineReady n m K g ε lower ratio G c {p with pc := pc} :=
  ⟨h.project,h.layout.frame (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl),h.initialInput,h.updateInput,h.mirror⟩

theorem LiftedMachineReady.afterUpdate {n m K g : ℕ} {ε lower ratio : ℝ} {G : Graph}
    {c d : InteractionState} {p q : ArithmeticState}
    (h : LiftedMachineReady n m K g ε lower ratio G c p)
    (hChild : d.machine = {c.machine with pc := c.machine.pc+1})
    (hProject : virtualState q (c.machine.pc+1) = virtualState p (c.machine.pc+1))
    (hnr : ∀ i, i = 4 ∨ (16 ≤ i ∧ i ≤ 34 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 31) → q.nr i = p.nr i)
    (hrr : ∀ i, 6 < i → i < 64 → q.rr i = p.rr i)
    (hnm : ∀ a < p.nr 19, q.nm a = p.nm a)
    (hrm : ∀ a < p.nr 19, q.rm a = p.rm a)
    (hBuffer : VirtualUpdateBuffer q d.message) :
    LiftedMachineReady n m K g ε lower ratio G d q := by
  have hNewProjection : virtualState q d.machine.pc = d.machine := by
    rw [hChild]
    exact hProject.trans (congrArg (fun st : ArithmeticState => {st with pc := c.machine.pc+1}) h.project)
  obtain ⟨a17,a18,endN,endR,_,_,_⟩ := h.layout.memory_bounds
  have b18 := h.layout.realInputBase
  have b19 := h.layout.naturalUpdateBase
  have q17 := hnr 17 (by decide)
  have q18 := hnr 18 (by decide)
  have q21 := hnr 21 (by decide)
  have q22 := hnr 22 (by decide)
  have hf := h.layout.frame hnr hrr (fun a _ ha => hnm a (by omega)) (fun a _ ha => hrm a (by omega))
  obtain ⟨hLenN,hLenR,hInputN,hInputR⟩ := h.initialInput
  refine ⟨hNewProjection,hf,⟨q21.trans hLenN,q22.trans hLenR,?_,?_⟩,hBuffer,?_⟩
  · intro i hi
    rw [q21] at hi
    rw [q17]
    exact (hnm _ (by omega : p.nr 17+i < p.nr 19)).trans (hInputN i hi)
  · intro i hi
    rw [q22] at hi
    rw [q18]
    exact (hrm _ (by omega : p.nr 18+i < p.nr 19)).trans (hInputR i hi)
  · exact legalRowMirror_frame h.mirror (fun i _ => by rw [hChild]) (fun i _ => by rw [hChild])
      (fun i hi => hnm i (by omega)) (fun i hi => hrm i (by omega))

private theorem ready_input_frame {n m K g : ℕ} {ε lower ratio : ℝ} {G : Graph}
    {c : InteractionState} {p q : ArithmeticState}
    (h : LiftedMachineReady n m K g ε lower ratio G c p)
    (hnr : ∀ i, 17 ≤ i → i ≤ 24 → q.nr i = p.nr i)
    (hnm : ∀ a, 3*m < a → a < p.nr 16 → q.nm a = p.nm a)
    (hrm : ∀ a, m ≤ a → a < p.nr 16 → q.rm a = p.rm a)
    (hUpdateLength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1) :
    VirtualInitialBuffer q (n*K) m (ε/2) G ∧ VirtualUpdateBuffer q c.message := by
  obtain ⟨p17,p18,pN,pR,p19,p20,p16⟩ := h.layout.memory_bounds
  obtain ⟨hLenN,hLenR,hInitN,hInitR⟩ := h.initialInput
  obtain ⟨hUpdLenN,hUpdLenR,hUpdN,hUpdR⟩ := h.updateInput
  have l19 := h.layout.naturalUpdateBase
  have l20 := h.layout.realUpdateBase
  have l16 := h.layout.childBase
  have l18 := h.layout.realInputBase
  have q17 := hnr 17 (by decide) (by decide)
  have q18 := hnr 18 (by decide) (by decide)
  have q19 := hnr 19 (by decide) (by decide)
  have q20 := hnr 20 (by decide) (by decide)
  have q21 := hnr 21 (by decide) (by decide)
  have q22 := hnr 22 (by decide) (by decide)
  have q23 := hnr 23 (by decide) (by decide)
  have q24 := hnr 24 (by decide) (by decide)
  refine ⟨⟨q21.trans hLenN,q22.trans hLenR,?_,?_⟩,⟨q23.trans hUpdLenN,q24.trans hUpdLenR,?_,?_⟩⟩
  · intro i hi
    rw [q21] at hi
    rw [q17]
    exact (hnm (p.nr 17+i) (by omega) (by omega)).trans (hInitN i hi)
  · intro i hi
    rw [q22] at hi
    rw [q18]
    exact (hrm (p.nr 18+i) (by omega) (by omega)).trans (hInitR i hi)
  · intro i hi
    rw [q19]
    exact (hnm (p.nr 19+i) (by omega) (by omega)).trans (hUpdN i hi)
  · intro i hi
    rw [q20]
    exact (hrm (p.nr 20+i) (by omega) (by omega)).trans (hUpdR i hi)

private theorem LiftedMachineReady.registerStep {n m K g : ℕ} {ε lower ratio : ℝ} {G : Graph}
    {c d : InteractionState} {p q : ArithmeticState}
    (h : LiftedMachineReady n m K g ε lower ratio G c p)
    (hProject : virtualState q d.machine.pc = d.machine) (hMessage : d.message = c.message)
    (hnr : ∀ j < 64, j ≠ 31 → q.nr j = p.nr j)
    (hrr : ∀ j < 64, q.rr j = p.rr j)
    (hnm : q.nm = p.nm) (hrm : q.rm = p.rm)
    (hLengths : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1) :
    LiftedMachineReady n m K g ε lower ratio G d q := by
  have qBase := hnr 16 (by decide) (by decide)
  have cN : d.machine.nm = c.machine.nm := by
    rw [← hProject,← h.project]
    change (fun i => q.nm (q.nr 16+i)) = fun i => p.nm (p.nr 16+i)
    rw [qBase,hnm]
  have cR : d.machine.rm = c.machine.rm := by
    rw [← hProject,← h.project]
    change (fun i => q.rm (q.nr 16+i)) = fun i => p.rm (p.nr 16+i)
    rw [qBase,hrm]
  have hLayout := h.layout.frame (fun j hj => hnr j (by omega) (by omega))
    (fun j _ hj => hrr j hj) (fun j _ _ => congrFun hnm j) (fun j _ _ => congrFun hrm j)
  obtain ⟨hInitial,hUpdate⟩ := ready_input_frame h (fun j hlo hhi => hnr j (by omega) (by omega))
    (fun j _ _ => congrFun hnm j) (fun j _ _ => congrFun hrm j) hLengths
  exact ⟨hProject,hLayout,hInitial,hMessage.symm ▸ hUpdate,
    legalRowMirror_frame h.mirror (fun i _ => congrFun cN i) (fun i _ => congrFun cR i)
      (fun i _ => congrFun hnm i) (fun i _ => congrFun hrm i)⟩

structure LiftedOrdinaryStep (r n m K g : ℕ) (child : OnlineProgram) (ε lower ratio : ℝ)
    (G : Graph) (d p q : InteractionState) (ticks : ℕ) : Prop where
  pc : q.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child d.machine.pc
  work : q.work = p.work+ticks
  done : q.done = false
  ready : LiftedMachineReady n m K g ε lower ratio G d q.machine
  graph : q.G = p.G
  outputs : q.outputs = p.outputs
  message : q.message = p.message
  natHistory : q.history.1 = p.history.1
  realHistory : q.history.2.1 = p.history.2.1
  draws : q.history.2.2 = d.history.2.2

private theorem LiftedOrdinaryStep.ofRegisterStep
    {r n m K g : ℕ} {child : OnlineProgram} {ε lower ratio : ℝ} {G : Graph}
    {c d p q : InteractionState} {ticks : ℕ}
    (h : LiftedMachineReady n m K g ε lower ratio G c p.machine)
    (hpc : q.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child d.machine.pc)
    (hw : q.work = p.work+ticks) (hd : q.done = false)
    (hv : virtualState q.machine d.machine.pc = d.machine)
    (hnr : ∀ j < 64, j ≠ 31 → q.machine.nr j = p.machine.nr j)
    (hrr : ∀ j < 64, q.machine.rr j = p.machine.rr j)
    (hnm : q.machine.nm = p.machine.nm) (hrm : q.machine.rm = p.machine.rm)
    (hLengths : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1)
    (hMessage : d.message = c.message)
    (hG : q.G = p.G) (hOut : q.outputs = p.outputs) (hMsg : q.message = p.message)
    (hNatHistory : q.history.1 = p.history.1) (hRealHistory : q.history.2.1 = p.history.2.1)
    (hDraws : q.history.2.2 = d.history.2.2) :
    LiftedOrdinaryStep r n m K g child ε lower ratio G d p q ticks :=
  ⟨hpc,hw,hd,h.registerStep hv hMessage hnr hrr hnm hrm hLengths,hG,hOut,hMsg,
    hNatHistory,hRealHistory,hDraws⟩

theorem liftOrdinaryCore (r n m T K g : ℕ) (child : OnlineProgram) (ε lower ratio : ℝ)
    (original lifted : Graph) (S C : Strategy) (ω : ℕ → ℝ) (p c : InteractionState)
    (h : LiftedMachineReady n m K g ε lower ratio lifted c p.machine)
    (hpc : p.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc)
    (hpd : p.done = false) (hcd : c.done = false) (hch : c.machine.halted = false)
    (hlength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1)
    (hDraws : p.history.2.2 = c.history.2.2)
    {op physicalOp : ArithmeticInstruction} (hfetch : child[c.machine.pc]? = some (.core op))
    (hBlock : compileChildOp weightWrapperHooks (childEntry (weightLiftInit r).length weightWrapperHooks child)
      p.machine.pc (.core op) = [.core physicalOp]) :
    let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
    let q := onlineStep (weightLiftProgram r child) n m r T ε original false S ω p
    LiftedOrdinaryStep r n m K g child ε lower ratio lifted d p q 1 := by
  have hph : p.machine.halted = false := (congrArg ArithmeticState.halted h.project).trans hch
  obtain ⟨qpc,qw,qd,qProject,qn,qr,qreg,qG,qhist,qOut,qMsg⟩ :=
    compiled_core_online_step (weightLiftInit r) weightWrapperHooks child hfetch
      n m r T ε original false S ω p hpc hph hpd hBlock
  let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
  have hd : d = {c with machine := arithmeticStep (onlineCoreCode child) c.machine, work := c.work+1} :=
    onlineStep_core_fetch _ _ _ _ _ _ _ _ _ _ _ _ hcd hch hfetch
  have dMachine : d.machine = arithmeticStep (onlineCoreCode child) c.machine := by rw [hd]
  have dMessage : d.message = c.message := by rw [hd]
  have dDraws : d.history.2.2 = c.history.2.2 := by rw [hd]
  rw [h.project,← dMachine] at qpc qProject
  exact LiftedOrdinaryStep.ofRegisterStep h qpc qw qd qProject
    (fun j hj _ => (qreg j hj).1) (fun j hj => (qreg j hj).2) qn qr hlength dMessage
    qG qOut qMsg (congrArg Prod.fst qhist) (congrArg (fun h => h.2.1) qhist)
    ((congrArg (fun h => h.2.2) qhist).trans (hDraws.trans dDraws.symm))

theorem liftOrdinaryLoad (r n m T K g : ℕ) (child : OnlineProgram) (ε lower ratio : ℝ)
    (original lifted : Graph) (S C : Strategy) (ω : ℕ → ℝ) (p c : InteractionState)
    (h : LiftedMachineReady n m K g ε lower ratio lifted c p.machine)
    (hpc : p.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc)
    (hpd : p.done = false) (hcd : c.done = false) (hch : c.machine.halted = false)
    (hlength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1)
    (hDraws : p.history.2.2 = c.history.2.2)
    (field : Bool) (address dst : ℕ)
    (hfetch : child[c.machine.pc]? = some (.core (childMemoryOp field false address dst))) :
    let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
    let q := (onlineStep (weightLiftProgram r child) n m r T ε original false S ω)^[2] p
    LiftedOrdinaryStep r n m K g child ε lower ratio lifted d p q 2 := by
  have hph : p.machine.halted = false := (congrArg ArithmeticState.halted h.project).trans hch
  obtain ⟨qpc,qw,_,qd,qProj,qn,qr,qnr,qrr,qG,qhist,qout,qmsg⟩ :=
    compiled_load_step (weightLiftInit r) weightWrapperHooks child field address dst hfetch
      n m r T ε original false S ω p hpc hph hpd
  let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
  have hd : d = {c with machine := arithmeticStep (onlineCoreCode child) c.machine, work := c.work+1} :=
    onlineStep_core_fetch _ _ _ _ _ _ _ _ _ _ _ _ hcd hch hfetch
  have hCore : (onlineCoreCode child)[c.machine.pc]? = some (childMemoryOp field false address dst) := by
    simp [onlineCoreCode,hfetch]
  have dPC : d.machine.pc = c.machine.pc+1 := by
    rw [hd]
    change (arithmeticStep (onlineCoreCode child) c.machine).pc = _
    cases field <;> simp [arithmeticStep,childMemoryOp,hch,hCore]
  have dMachine : d.machine = arithmeticStep (onlineCoreCode child) c.machine := by rw [hd]
  have dMessage : d.message = c.message := by rw [hd]
  have dDraws : d.history.2.2 = c.history.2.2 := by rw [hd]
  rw [h.project,← dMachine,← dPC] at qProj
  rw [← dPC] at qpc
  exact LiftedOrdinaryStep.ofRegisterStep h qpc qw qd qProj qnr qrr qn qr hlength
    dMessage qG qout qmsg (congrArg Prod.fst qhist) (congrArg (fun h => h.2.1) qhist)
    ((congrArg (fun h => h.2.2) qhist).trans (hDraws.trans dDraws.symm))

theorem liftOrdinaryUniform (r n m T K g : ℕ) (child : OnlineProgram) (ε lower ratio : ℝ)
    (original lifted : Graph) (S C : Strategy) (ω : ℕ → ℝ) (p c : InteractionState)
    (h : LiftedMachineReady n m K g ε lower ratio lifted c p.machine)
    (hpc : p.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc)
    (hpd : p.done = false) (hcd : c.done = false) (hch : c.machine.halted = false)
    (hlength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1)
    (hDraws : p.history.2.2 = c.history.2.2)
    (dst : ℕ) (hfetch : child[c.machine.pc]? = some (.uniform dst)) :
    let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
    let q := onlineStep (weightLiftProgram r child) n m r T ε original false S ω p
    LiftedOrdinaryStep r n m K g child ε lower ratio lifted d p q 1 := by
  have hph : p.machine.halted = false := (congrArg ArithmeticState.halted h.project).trans hch
  have hd := onlineStep_uniform_fetch child (n*K) m 0 T (ε/2) lifted false C ω c dst hcd hch hfetch
  have hq := compiled_uniform_step (weightLiftInit r) weightWrapperHooks child hfetch
    n m r T ε original false S ω p hpc hpd hph
  dsimp only at hd hq ⊢
  change onlineStep (weightLiftProgram r child) n m r T ε original false S ω p = _ at hq
  rw [hd,hq]
  have hDraw : ω p.history.2.2.length = ω c.history.2.2.length := by rw [hDraws]
  refine LiftedOrdinaryStep.ofRegisterStep h rfl rfl hpd ?_ (fun _ _ _ => rfl)
    ?_ rfl rfl hlength rfl rfl rfl rfl rfl rfl ?_
  · let x := ω p.history.2.2.length
    change virtualState {p.machine with rr := Function.update p.machine.rr (childReg dst) x} (c.machine.pc+1) =
      {c.machine with pc := c.machine.pc+1, rr := Function.update c.machine.rr dst (ω c.history.2.2.length)}
    rw [virtualState_uniform_register,show x = ω c.history.2.2.length from hDraw]
    have hp' : virtualState p.machine (c.machine.pc+1) = {c.machine with pc := c.machine.pc+1} := by
      have hp0 := h.project
      exact congrArg (fun st : ArithmeticState => {st with pc := c.machine.pc+1}) hp0
    rw [hp']
  · intro j hj
    exact Function.update_of_ne (by unfold childReg; omega : j ≠ childReg dst) _ _
  · change p.history.2.2 ++ [_] = c.history.2.2 ++ [_]
    rw [hDraws]

def childReadOp (initial field : Bool) (dst address : ℕ) : OnlineInstruction :=
  if initial then
    if field then .inputReal dst address else .inputNat dst address
  else if field then .updateReal dst address else .updateNat dst address

theorem liftOrdinaryRead (r n m T K g : ℕ) (child : OnlineProgram) (ε lower ratio : ℝ)
    (original lifted : Graph) (S C : Strategy) (ω : ℕ → ℝ) (p c : InteractionState)
    (h : LiftedMachineReady n m K g ε lower ratio lifted c p.machine)
    (hpc : p.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc)
    (hpd : p.done = false) (hcd : c.done = false) (hch : c.machine.halted = false)
    (hlength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1)
    (hDraws : p.history.2.2 = c.history.2.2)
    (initial field : Bool) (dst address : ℕ)
    (hfetch : child[c.machine.pc]? = some (childReadOp initial field dst address)) :
    ∃ ticks, 1 ≤ ticks ∧ ticks ≤ 35 ∧
    let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
    let q := (onlineStep (weightLiftProgram r child) n m r T ε original false S ω)^[ticks] p
    LiftedOrdinaryStep r n m K g child ε lower ratio lifted d p q ticks := by
  let i := p.machine.nr (childReg address)
  let lim := if initial then (if field then 22 else 21) else (if field then 24 else 23)
  let ticks := if i < p.machine.nr lim then 4 else 2
  let q := (onlineStep (weightLiftProgram r child) n m r T ε original false S ω)^[ticks] p
  let nv := (if initial then initialNatInput (n*K) m lifted else c.message.1)[i]?.getD 0
  let rv := (if initial then initialRealInput (ε/2) lifted else c.message.2)[i]?.getD 0
  let pc' := c.machine.pc+1
  let v := virtualState p.machine pc'
  have hph : p.machine.halted = false := (congrArg ArithmeticState.halted h.project).trans hch
  have hQ : q.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child pc' ∧
      q.work = p.work+ticks ∧ q.machine.nm = p.machine.nm ∧ q.machine.rm = p.machine.rm ∧
      q.history = p.history ∧ q.G = p.G ∧ q.message = p.message ∧ q.outputs = p.outputs ∧
      q.done = false ∧
      (virtualState q.machine pc' = if field then {v with rr := Function.update v.rr dst rv}
        else {v with nr := Function.update v.nr dst nv}) ∧
      (∀ j < 64, j ≠ 31 → q.machine.nr j = p.machine.nr j) ∧
      (∀ j < 64, q.machine.rr j = p.machine.rr j) := by
    cases initial
    · exact compiledUpdateRead_step (weightLiftInit r) weightWrapperHooks child field dst address hfetch
        n m r T ε original false S ω p c.message h.updateInput hpc hph hpd
    · exact compiledInitialRead_step (weightLiftInit r) weightWrapperHooks child field dst address hfetch
        n m r T ε original false S ω p (n*K) (ε/2) lifted h.initialInput hpc hph hpd
  obtain ⟨qpc,qw,qn,qr,qhist,qG,qmsg,qout,qd,qProject,qnr,qrr⟩ := hQ
  have hIndex : i = c.machine.nr address := congrFun (congrArg ArithmeticState.nr h.project) address
  let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
  let a := {c.machine with pc := pc'}
  have hD : d =
      {c with
        machine := if field then {a with rr := Function.update a.rr dst rv}
          else {a with nr := Function.update a.nr dst nv}
        work := c.work+1} := by
    cases initial <;> cases field <;>
      simp only [childReadOp,Bool.false_eq_true,if_false,if_true] at hfetch <;>
      simp [d,onlineStep,hcd,hch,hfetch,a,pc',nv,rv,hIndex]
  have dPC : d.machine.pc = pc' := by rw [hD]; cases field <;> rfl
  have dMsg : d.message = c.message := by rw [hD]
  have dDraw : d.history.2.2 = c.history.2.2 := by rw [hD]
  have hV : virtualState q.machine d.machine.pc = d.machine := by
    rw [dPC,qProject,hD]
    have hva : v = a := congrArg (fun st : ArithmeticState => {st with pc := pc'}) h.project
    rw [hva]
  have hTicks : 1 ≤ ticks ∧ ticks ≤ 35 := by
    dsimp [ticks]
    split <;> decide
  refine ⟨ticks,hTicks.1,hTicks.2,?_⟩
  exact LiftedOrdinaryStep.ofRegisterStep h
    (qpc.trans (congrArg (childEntry (weightLiftInit r).length weightWrapperHooks child) dPC).symm)
    qw qd hV qnr qrr qn qr hlength dMsg qG qout qmsg
    (congrArg Prod.fst qhist) (congrArg (fun hist => hist.2.1) qhist)
    ((congrArg (fun hist => hist.2.2) qhist).trans (hDraws.trans dDraw.symm))

theorem liftOrdinaryStore (r n m T K g : ℕ) (child : OnlineProgram) (ε lower ratio : ℝ)
    (original lifted : Graph) (S C : Strategy) (ω : ℕ → ℝ) (p c : InteractionState)
    (h : LiftedMachineReady n m K g ε lower ratio lifted c p.machine)
    (hn : 0 < n)
    (hpc : p.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc)
    (hpd : p.done = false) (hcd : c.done = false) (hch : c.machine.halted = false)
    (hlength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1)
    (hDraws : p.history.2.2 = c.history.2.2)
    (field : Bool) (address value : ℕ)
    (hfetch : child[c.machine.pc]? = some (.core (childMemoryOp field true address value))) :
    ∃ ticks, 1 ≤ ticks ∧ ticks ≤ 35 ∧
    let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
    let q := (onlineStep (weightLiftProgram r child) n m r T ε original false S ω)^[ticks] p
    LiftedOrdinaryStep r n m K g child ε lower ratio lifted d p q ticks := by
  have hph : p.machine.halted = false := (congrArg ArithmeticState.halted h.project).trans hch
  have hMirror : LegalRowMirror n (n*K) m (fun k => lower*ratio^k)
      (virtualState p.machine c.machine.pc) p.machine := by rw [h.project]; exact h.mirror
  obtain ⟨ticks,hpos,hbound,hs⟩ := weightLiftProgram_store_step r n m T K g child ε lower ratio
    original S ω p field address value hn hfetch hpc hpd hph h.layout hMirror
  let q := (onlineStep (weightLiftProgram r child) n m r T ε original false S ω)^[ticks] p
  dsimp only at hs
  obtain ⟨qpc,qw,qd,_,qProj,qLayout,qMirror,qn,qr,qnr,_,qG,qout,qhist,qmsg⟩ := hs
  let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
  have hd : d = {c with machine := arithmeticStep (onlineCoreCode child) c.machine, work := c.work+1} :=
    onlineStep_core_fetch _ _ _ _ _ _ _ _ _ _ _ _ hcd hch hfetch
  have hCore : (onlineCoreCode child)[c.machine.pc]? = some (childMemoryOp field true address value) := by
    simp [onlineCoreCode,hfetch]
  have dPC : d.machine.pc = c.machine.pc+1 := by
    rw [hd]
    change (arithmeticStep (onlineCoreCode child) c.machine).pc = _
    cases field <;> simp [arithmeticStep,childMemoryOp,hch,hCore]
  have dMachine : d.machine = arithmeticStep (onlineCoreCode child) c.machine := by rw [hd]
  have hProject : virtualState q.machine d.machine.pc = d.machine := by
    rw [dPC,dMachine]
    exact qProj.trans (congrArg (arithmeticStep (onlineCoreCode child)) h.project)
  have hOutMirror : LegalRowMirror n (n*K) m (fun k => lower*ratio^k) d.machine q.machine := by
    rw [← hProject,dPC]
    exact qMirror
  obtain ⟨init,upd⟩ := ready_input_frame h (fun j hlo hhi => qnr j (by omega) (by omega) (by omega))
    qn qr hlength
  have dMessage : d.message = c.message := by rw [hd]
  have dDraws : d.history.2.2 = c.history.2.2 := by rw [hd]
  refine ⟨ticks,hpos,hbound,?_⟩
  exact ⟨qpc.trans (congrArg (childEntry (weightLiftInit r).length weightWrapperHooks child) dPC).symm,
    qw,qd,⟨hProject,qLayout,init,dMessage.symm ▸ upd,hOutMirror⟩,
    qG,qout,qmsg,congrArg Prod.fst qhist,congrArg (fun h => h.2.1) qhist,
    (congrArg (fun h => h.2.2) qhist).trans (hDraws.trans dDraws.symm)⟩

theorem liftOrdinary_step (r n m T K g : ℕ) (child : OnlineProgram) (ε lower ratio : ℝ)
    (original lifted : Graph) (S C : Strategy) (ω : ℕ → ℝ) (p c : InteractionState)
    (h : LiftedMachineReady n m K g ε lower ratio lifted c p.machine)
    (hn : 0 < n)
    (hpc : p.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc)
    (hpd : p.done = false) (hcd : c.done = false) (hch : c.machine.halted = false)
    (hlength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1)
    (hDraws : p.history.2.2 = c.history.2.2)
    {op : OnlineInstruction} (hfetch : child[c.machine.pc]? = some op) (hNotYield : op ≠ .yield) :
    ∃ ticks, 1 ≤ ticks ∧ ticks ≤ 35 ∧
    let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
    let q := (onlineStep (weightLiftProgram r child) n m r T ε original false S ω)^[ticks] p
    LiftedOrdinaryStep r n m K g child ε lower ratio lifted d p q ticks := by
  cases op with
  | yield => exact (hNotYield rfl).elim
  | inputNat dst address =>
    exact liftOrdinaryRead r n m T K g child ε lower ratio original lifted S C ω p c h
      hpc hpd hcd hch hlength hDraws true false dst address hfetch
  | inputReal dst address =>
    exact liftOrdinaryRead r n m T K g child ε lower ratio original lifted S C ω p c h
      hpc hpd hcd hch hlength hDraws true true dst address hfetch
  | updateNat dst address =>
    exact liftOrdinaryRead r n m T K g child ε lower ratio original lifted S C ω p c h
      hpc hpd hcd hch hlength hDraws false false dst address hfetch
  | updateReal dst address =>
    exact liftOrdinaryRead r n m T K g child ε lower ratio original lifted S C ω p c h
      hpc hpd hcd hch hlength hDraws false true dst address hfetch
  | uniform dst =>
    refine ⟨1,by decide,by decide,?_⟩
    simpa only [Function.iterate_one] using liftOrdinaryUniform r n m T K g child ε lower ratio
      original lifted S C ω p c h hpc hpd hcd hch hlength hDraws dst hfetch
  | core ins =>
    cases ins
    case natStore address value =>
      exact liftOrdinaryStore r n m T K g child ε lower ratio original lifted S C ω p c h
        hn hpc hpd hcd hch hlength hDraws false address value hfetch
    case realStore address value =>
      exact liftOrdinaryStore r n m T K g child ε lower ratio original lifted S C ω p c h
        hn hpc hpd hcd hch hlength hDraws true address value hfetch
    case natLoad dst address =>
      exact ⟨2,by decide,by decide,liftOrdinaryLoad r n m T K g child ε lower ratio
        original lifted S C ω p c h hpc hpd hcd hch hlength hDraws false address dst hfetch⟩
    case realLoad dst address =>
      exact ⟨2,by decide,by decide,liftOrdinaryLoad r n m T K g child ε lower ratio
        original lifted S C ω p c h hpc hpd hcd hch hlength hDraws true address dst hfetch⟩
    all_goals
      refine ⟨1,by decide,by decide,?_⟩
      simpa only [Function.iterate_one] using liftOrdinaryCore r n m T K g child ε lower ratio
        original lifted S C ω p c h hpc hpd hcd hch hlength hDraws hfetch rfl

theorem weightedOrdinary_step (r n m T K g : ℕ) (child : OnlineProgram) (ε lower ratio : ℝ)
    (original lifted : Graph) (S C : Strategy) (ω : ℕ → ℝ) (p c : InteractionState)
    (h : LiftedMachineReady n m K g ε lower ratio lifted c p.machine)
    (hn : 0 < n)
    (hpc : p.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc)
    (hpd : p.done = false) (hcd : c.done = false) (hch : c.machine.halted = false)
    (hlength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1)
    (hDraws : p.history.2.2 = c.history.2.2)
    {op : OnlineInstruction} (hfetch : child[c.machine.pc]? = some op) (hNotYield : op ≠ .yield)
    (hLive : (onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c).machine.halted = false) :
    let pLocal := {p with machine := {p.machine with pc := p.machine.pc-95}}
    ∃ ticks, 1 ≤ ticks ∧ ticks ≤ 35 ∧
    let d := onlineStep child (n*K) m 0 T (ε/2) lifted false C ω c
    let q := (onlineStep (weightLiftProgram r child) n m r T ε original false S ω)^[ticks] pLocal
    LiftedOrdinaryStep r n m K g child ε lower ratio lifted d pLocal q ticks ∧
    (onlineStep (weightedReductionProgram r child) n m r T ε original false S ω)^[ticks] p =
      relocateInteraction 95 q := by
  let pLocal := {p with machine := {p.machine with pc := p.machine.pc-95}}
  have hpcLocal : pLocal.machine.pc = childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc := by
    change p.machine.pc-95 = _
    rw [hpc,Nat.add_sub_cancel_left]
  have hStart : relocateInteraction 95 pLocal = p := by
    change {p with machine := {p.machine with pc := 95+(p.machine.pc-95)}} = p
    rw [show 95+(p.machine.pc-95) = p.machine.pc by omega]
  obtain ⟨ticks,hpos,hbound,hs⟩ := liftOrdinary_step r n m T K g child ε lower ratio
    original lifted S C ω pLocal c (h.setPC _) hn hpcLocal hpd hcd hch hlength hDraws hfetch hNotYield
  let q := (onlineStep (weightLiftProgram r child) n m r T ε original false S ω)^[ticks] pLocal
  have hq : q.machine.halted = false := (congrArg ArithmeticState.halted hs.ready.project).trans hLive
  have hRange := onlineRun_active_addresses (weightLiftProgram r child) n m r T ε original false
    S ω pLocal ticks hs.done hq
  refine ⟨ticks,hpos,hbound,hs,?_⟩
  have hRun := weightedReduction_lifted_run r n m T child ε original S ω pLocal ticks hRange
  rw [hStart] at hRun
  exact hRun

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-trace.lean -/
section
set_option autoImplicit false
namespace AdaptiveRefresh.Main.Reduction

/-- Each weighted snapshot is the decoded child snapshot at the same
ordinal. The two work counters are compared from their first snapshots. -/
structure WeightedOutputTrace (r n : ℕ) {K : ℕ} (bucket : Edge → Fin K) (scale : ℕ → ℝ)
    (startup yieldCost : ℕ) (p c : InteractionState) : Prop where
  count : p.outputs.length = c.outputs.length
  firstBudget : ∀ p₀ c₀, p.outputs[0]? = some p₀ → c.outputs[0]? = some c₀ →
    p₀.work ≤ startup+35*c₀.work
  frames : ∀ j pFrame, p.outputs[j]? = some pFrame → ∃ cFrame, c.outputs[j]? = some cFrame ∧
    cFrame.G = liftedInput n bucket pFrame.G ∧ pFrame.H = cFrame.H.map (decodeClassEdge n scale) ∧
    ValidGraph n pFrame.G ∧ PolynomialWeightRange r n pFrame.G ∧
    (∀ p₀ c₀, p.outputs[0]? = some p₀ → c.outputs[0]? = some c₀ → c₀.work ≤ cFrame.work ∧
      pFrame.work+35*c₀.work ≤ p₀.work+35*cFrame.work+yieldCost*(j+1))
  beforeFirst : c.outputs = [] → p.work ≤ startup+35*c.work
  sinceFirst : ∀ p₀ c₀, p.outputs[0]? = some p₀ → c.outputs[0]? = some c₀ →
    c₀.work ≤ c.work ∧ p.work+35*c₀.work ≤ p₀.work+35*c.work+yieldCost*c.outputs.length

theorem WeightedOutputTrace.initial {r n K startup yieldCost : ℕ}
    {bucket : Edge → Fin K} {scale : ℕ → ℝ} {p c : InteractionState}
    (hp : p.outputs = []) (hc : c.outputs = []) (hw : p.work ≤ startup) :
    WeightedOutputTrace r n bucket scale startup yieldCost p c := by
  refine ⟨by rw [hp,hc],?_,?_,fun _ => by omega,?_⟩
  · intro p₀ c₀ h _
    simp [hp] at h
  · intro j pFrame h
    simp [hp] at h
  · intro p₀ c₀ h _
    simp [hp] at h

theorem WeightedOutputTrace.ordinary {r n K startup yieldCost : ℕ}
    {bucket : Edge → Fin K} {scale : ℕ → ℝ} {p c q d : InteractionState}
    (h : WeightedOutputTrace r n bucket scale startup yieldCost p c)
    (hp : q.outputs = p.outputs) (hc : d.outputs = c.outputs)
    (hpw : q.work ≤ p.work+35) (hcw : d.work = c.work+1) :
    WeightedOutputTrace r n bucket scale startup yieldCost q d := by
  refine ⟨by rw [hp,hc,h.count],?_,?_,?_,?_⟩
  · simpa only [hp,hc] using h.firstBudget
  · simpa only [hp,hc] using h.frames
  · intro he
    have hw := h.beforeFirst (hc.symm.trans he)
    omega
  · intro p₀ c₀ hp₀ hc₀
    rw [hp] at hp₀
    rw [hc] at hc₀ ⊢
    obtain ⟨hlo,hw⟩ := h.sinceFirst p₀ c₀ hp₀ hc₀
    exact ⟨by omega,by omega⟩

theorem WeightedOutputTrace.yieldStep {r n K startup yieldCost : ℕ}
    {bucket : Edge → Fin K} {scale : ℕ → ℝ} {p c q d : InteractionState}
    (h : WeightedOutputTrace r n bucket scale startup yieldCost p c)
    (hp : q.outputs = p.outputs ++ [⟨p.G,readOutput p.machine,p.work+1⟩])
    (hc : d.outputs = c.outputs ++ [⟨c.G,readOutput c.machine,c.work+1⟩])
    (hpw : q.work ≤ p.work+yieldCost) (hcw : d.work = c.work+1)
    (hG : c.G = liftedInput n bucket p.G)
    (hOut : readOutput p.machine = (readOutput c.machine).map (decodeClassEdge n scale))
    (hValid : ValidGraph n p.G) (hBand : PolynomialWeightRange r n p.G) :
    WeightedOutputTrace r n bucket scale startup yieldCost q d := by
  let pFrame : Snapshot := ⟨p.G,readOutput p.machine,p.work+1⟩
  let cFrame : Snapshot := ⟨c.G,readOutput c.machine,c.work+1⟩
  have hpLen : q.outputs.length = p.outputs.length+1 := by rw [hp]; simp
  have hcLen : d.outputs.length = c.outputs.length+1 := by rw [hc]; simp
  have hcEmpty (he : p.outputs = []) : c.outputs = [] := by
    apply List.length_eq_zero_iff.mp
    rw [← h.count,he]
    rfl
  have hpHead (hn : 0 < p.outputs.length) : q.outputs[0]? = p.outputs[0]? := by
    rw [hp,List.getElem?_append_left hn]
  have hcHead (hn : 0 < p.outputs.length) : d.outputs[0]? = c.outputs[0]? := by
    rw [hc,List.getElem?_append_left (h.count ▸ hn)]
  have framesAreFirst (he : p.outputs = []) (p₀ c₀ : Snapshot)
      (hp₀ : q.outputs[0]? = some p₀) (hc₀ : d.outputs[0]? = some c₀) :
      p₀ = pFrame ∧ c₀ = cFrame := by
    refine ⟨?_,?_⟩
    · simpa [hp,he,pFrame,eq_comm] using hp₀
    · simpa [hc,hcEmpty he,cFrame,eq_comm] using hc₀
  have beforeP (he : p.outputs = []) : pFrame.work ≤ startup+35*cFrame.work := by
    have hwork := h.beforeFirst (hcEmpty he)
    dsimp [pFrame,cFrame]
    omega
  have oldClock (p₀ c₀ : Snapshot) (hn : 0 < p.outputs.length)
      (hp₀ : q.outputs[0]? = some p₀) (hc₀ : d.outputs[0]? = some c₀) :
      c₀.work ≤ c.work ∧ p.work+35*c₀.work ≤ p₀.work+35*c.work+yieldCost*c.outputs.length := by
    rw [hpHead hn] at hp₀
    rw [hcHead hn] at hc₀
    exact h.sinceFirst p₀ c₀ hp₀ hc₀
  refine ⟨by rw [hpLen,hcLen,h.count],?_,?_,?_,?_⟩
  · intro p₀ c₀ hp₀ hc₀
    by_cases he : p.outputs = []
    · obtain ⟨rfl,rfl⟩ := framesAreFirst he p₀ c₀ hp₀ hc₀
      exact beforeP he
    · have hn : 0 < p.outputs.length := List.length_pos_iff.mpr he
      rw [hpHead hn] at hp₀
      rw [hcHead hn] at hc₀
      exact h.firstBudget p₀ c₀ hp₀ hc₀
  · intro j frame hf
    have hj : j < q.outputs.length := (List.getElem?_eq_some_iff.mp hf).choose
    by_cases ho : j < p.outputs.length
    · rw [hp,List.getElem?_append_left ho] at hf
      obtain ⟨cOld,hGet,hGraph,hDecoded,hValid,hBand,hCost⟩ := h.frames j frame hf
      have hcOld : j < c.outputs.length := h.count ▸ ho
      have hn : 0 < p.outputs.length := by omega
      have hget' : d.outputs[j]? = some cOld := by rw [hc,List.getElem?_append_left hcOld,hGet]
      refine ⟨cOld,hget',hGraph,hDecoded,hValid,hBand,?_⟩
      intro p₀ c₀ hp₀ hc₀
      rw [hpHead hn] at hp₀
      rw [hcHead hn] at hc₀
      exact hCost p₀ c₀ hp₀ hc₀
    · have hej : j = p.outputs.length := by omega
      have hcf : d.outputs[j]? = some cFrame := by
        rw [hc,hej,h.count,List.getElem?_append_right le_rfl,Nat.sub_self] <;> rfl
      have hpf : frame = pFrame := by
        rw [hp,hej,List.getElem?_append_right le_rfl,Nat.sub_self] at hf
        exact (Option.some.inj hf).symm
      subst frame
      refine ⟨cFrame,hcf,hG,hOut,hValid,hBand,?_⟩
      intro p₀ c₀ hp₀ hc₀
      by_cases he : p.outputs = []
      · obtain ⟨rfl,rfl⟩ := framesAreFirst he p₀ c₀ hp₀ hc₀
        exact ⟨le_rfl,Nat.le_add_right _ _⟩
      · have hn : 0 < p.outputs.length := List.length_pos_iff.mpr he
        obtain ⟨hlo,hw⟩ := oldClock p₀ c₀ hn hp₀ hc₀
        dsimp [pFrame,cFrame]
        rw [hej,h.count,Nat.mul_succ yieldCost c.outputs.length]
        exact ⟨by omega,by omega⟩
  · intro he
    rw [he] at hcLen
    simp at hcLen
  · intro p₀ c₀ hp₀ hc₀
    rw [hcLen,Nat.mul_succ yieldCost c.outputs.length]
    by_cases he : p.outputs = []
    · obtain ⟨rfl,rfl⟩ := framesAreFirst he p₀ c₀ hp₀ hc₀
      dsimp [pFrame,cFrame]
      exact ⟨by omega,by omega⟩
    · have hn : 0 < p.outputs.length := List.length_pos_iff.mpr he
      obtain ⟨hlo,hw⟩ := oldClock p₀ c₀ hn hp₀ hc₀
      exact ⟨by omega,by omega⟩

end AdaptiveRefresh.Main.Reduction
end

/- weighted-reduction-theorem.lean -/
section
set_option autoImplicit false
open MeasureTheory
namespace AdaptiveRefresh.Main.Reduction

noncomputable def weightedClass (r n : ℕ) (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) :=
  runtimeBucket (((max 2 n : ℝ)^r)⁻¹) ε (runtimeClassCount_spec n r hp he).1

private def classFactor (r : ℕ) : ℝ := 8*r+2

/-- The bucket function is Borel on all edge records. Its exceptional
inputs use the same fixed fallback as the runtime bucket definition. -/
theorem measurable_runtimeBucket {K : ℕ} {lo ε : ℝ} (hK : 0 < K)
    (hlo : 0 < lo) (hε : 0 < ε) : Measurable (runtimeBucket lo ε hK) := by
  classical
  let band (i : Fin K) : Set Edge :=
    {e | bucketLower lo ε i.val ≤ e.weight ∧ e.weight < bucketLower lo ε (i.val+1)}
  have hb (i : Fin K) : MeasurableSet (band i) :=
    (measurableSet_le measurable_const measurable_edgeWeight).inter
      (measurableSet_lt measurable_edgeWeight measurable_const)
  have hall : MeasurableSet (⋃ i, band i) := MeasurableSet.iUnion hb
  apply measurable_to_countable'
  intro i
  have hset : (runtimeBucket lo ε hK) ⁻¹' {i} =
      band i ∪ ({e : Edge | (⟨0,hK⟩ : Fin K) = i} ∩ (⋃ j, band j)ᶜ) := by
    ext e
    change runtimeBucket lo ε hK e = i ↔ e ∈ band i ∨
      ((⟨0,hK⟩ : Fin K) = i ∧ e ∉ ⋃ j, band j)
    by_cases hi : e ∈ ⋃ j, band j
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
      have hclass := runtimeBucket_unique hK e hlo hε j hj.1 hj.2
      rw [hclass]
      simp only [hi, not_true_eq_false, and_false, or_false]
      constructor
      · exact fun h => h ▸ hj
      · intro h
        exact hclass.symm.trans (runtimeBucket_unique hK e hlo hε i h.1 h.2)
    · have hn : ¬ ∃ j : Fin K, bucketLower lo ε j.val ≤ e.weight ∧
        e.weight < bucketLower lo ε (j.val+1) := fun ⟨j,hj⟩ => hi (Set.mem_iUnion.mpr ⟨j,hj⟩)
      have hbi : e ∉ band i := fun h => hi (Set.mem_iUnion.mpr ⟨i,h⟩)
      simp [runtimeBucket,dif_neg hn,hbi,hi]
  rw [hset]
  exact (hb i).union ((MeasurableSet.const _).inter hall.compl)

/-- Translate accepted admissible updates and end the child game whenever
the weighted game stops or the new input leaves the promised interval. -/
noncomputable def translatedWeightedUpdate {K : ℕ} (r n m : ℕ) (bucket : Edge → Fin K)
    (G : Graph) (msg : EncodedUpdate) : EncodedUpdate := by
  classical
  exact match deliver n m r false G msg with
  | none => ([],[])
  | some H =>
    if PolynomialWeightRange r n H then
      match msg with
      | ([0,id,u,v],[w]) =>
        let lifted := liftClassEdge n ((bucket ⟨id,u,v,w⟩).val) ⟨id,u,v,w⟩
        ([0,lifted.id,lifted.u,lifted.v],[1])
      | ([1,id],[]) => ([1,id],[])
      | _ => ([],[])
    else ([],[])

theorem translatedWeightedUpdate_shape {K r n m : ℕ} (bucket : Edge → Fin K)
    (G : Graph) (msg : EncodedUpdate) :
    let reply := translatedWeightedUpdate r n m bucket G msg
    reply = ([],[]) ∨ (∃ id u v, reply = ([0,id,u,v],[1])) ∨ ∃ id, reply = ([1,id],[]) := by
  classical
  unfold translatedWeightedUpdate
  cases hd : deliver n m r false G msg with
  | none => exact Or.inl rfl
  | some H =>
    dsimp only
    by_cases hw : PolynomialWeightRange r n H
    · rw [if_pos hw]
      rcases weightedDeliver_cases hd with ⟨e,rfl,rfl⟩ | ⟨id,rfl,_,rfl⟩
      · exact Or.inr (Or.inl ⟨_,_,_,rfl⟩)
      · exact Or.inr (Or.inr ⟨id,rfl⟩)
    · rw [if_neg hw]
      exact Or.inl rfl

theorem translatedWeightedUpdate_deliver {K r n m : ℕ} (bucket : Edge → Fin K)
    (G : Graph) (msg : EncodedUpdate) :
    deliver (n*K) m 0 false (liftedInput n bucket G) (translatedWeightedUpdate r n m bucket G msg) =
      (deliver n m r false G msg).bind fun H =>
        @ite (Option Graph) (PolynomialWeightRange r n H) (Classical.propDecidable _)
          (some (liftedInput n bucket H)) none := by
  classical
  unfold translatedWeightedUpdate
  cases hd : deliver n m r false G msg with
  | none => simp [deliver]
  | some H =>
    by_cases hw : PolynomialWeightRange r n H
    · rcases weightedDeliver_cases hd with ⟨e,rfl,rfl⟩ | ⟨id,rfl,hlive,rfl⟩
      · have mid : ValidGraph n (G ++ [e]) ∧ (G ++ [e]).length ≤ m := by
          have h := hd
          simp only [deliver] at h
          split at h
          · rename_i ht
            exact ⟨ht.2.1,ht.2.2.1⟩
          · contradiction
        simpa only [Option.bind_some, if_pos hw] using
          (deliver_lifted_insert bucket G e mid.1 mid.2)
      · simpa only [Option.bind_some, if_pos hw] using (deliver_lifted_delete bucket G id hlive)
    · simp [hw, deliver]

private noncomputable def liftUpdateFields {K : ℕ} (n : ℕ) (bucket : Edge → Fin K)
    (ns : List ℕ) (rs : List ℝ) : EncodedUpdate :=
  match ns with
  | [0,id,u,v] =>
    let e : Edge := ⟨id,u,v,rs[0]?.getD 0⟩
    let f := liftClassEdge n (bucket e).val e
    ([0,f.id,f.u,f.v],[1])
  | [1,id] => ([1,id],[])
  | _ => ([],[])

private theorem measurable_liftUpdateFields {K : ℕ} (n : ℕ) (bucket : Edge → Fin K)
    (hb : Measurable bucket) :
    Measurable (fun msg : EncodedUpdate => liftUpdateFields n bucket msg.1 msg.2) := by
  apply measurable_from_prod_countable_right
  intro ns
  unfold liftUpdateFields
  dsimp only
  split
  · rename_i id u v
    let edge := fun rs : List ℝ => (⟨id,u,v,rs[0]?.getD 0⟩ : Edge)
    have he : Measurable edge :=
      measurable_edgeMake.comp (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_realListRead (fun rs : List ℝ => rs)
          (fun _ => 0) measurable_id measurable_const))))
    let encode : Fin K → EncodedUpdate := fun i => ([0,id,n*i.val+u,n*i.val+v],[1])
    have hen : Measurable encode := measurable_from_top
    exact hen.comp (hb.comp he)
  · exact measurable_const
  · exact measurable_const

theorem translatedWeightedUpdate_measurable {K r n m : ℕ} (bucket : Edge → Fin K)
    (hbucket : Measurable bucket) :
    Measurable (fun p : Graph × EncodedUpdate => translatedWeightedUpdate r n m bucket p.1 p.2) := by
  classical
  let reply := fun p : Graph × EncodedUpdate => deliveryOutcome n m r false p.1 p.2
  have hr : Measurable reply := measurable_deliveryOutcome n m r false
  have hweight : MeasurableSet {G : Graph | PolynomialWeightRange r n G} := by
    apply measurableSet_allGraphEdges
    exact (measurableSet_le measurable_const measurable_edgeWeight).inter
      (measurableSet_le measurable_edgeWeight measurable_const)
  have hguard : MeasurableSet {p : Graph × EncodedUpdate |
      (reply p).1 = true ∧ PolynomialWeightRange r n (reply p).2} :=
    (measurableSet_eq_fun (measurable_fst.comp hr) measurable_const).inter
      ((measurable_snd.comp hr) hweight)
  have hmeas : Measurable (fun p : Graph × EncodedUpdate =>
      if (reply p).1 = true ∧ PolynomialWeightRange r n (reply p).2
      then liftUpdateFields n bucket p.2.1 p.2.2 else ([],[])) :=
    ((measurable_liftUpdateFields n bucket hbucket).comp measurable_snd).ite hguard measurable_const
  have heq (p : Graph × EncodedUpdate) :
      translatedWeightedUpdate r n m bucket p.1 p.2 =
        if (reply p).1 = true ∧ PolynomialWeightRange r n (reply p).2
        then liftUpdateFields n bucket p.2.1 p.2.2 else ([],[]) := by
    rcases p with ⟨g,msg⟩
    cases hd : deliver n m r false g msg with
    | none => simp [translatedWeightedUpdate,reply,deliveryOutcome,hd]
    | some H =>
      rcases weightedDeliver_cases hd with ⟨e,rfl,rfl⟩ | ⟨id,rfl,_,rfl⟩ <;>
        simp [translatedWeightedUpdate,reply,deliveryOutcome,hd,liftUpdateFields]
  have he : (fun p : Graph × EncodedUpdate => translatedWeightedUpdate r n m bucket p.1 p.2) =
      (fun p => if (reply p).1 = true ∧ PolynomialWeightRange r n (reply p).2
        then liftUpdateFields n bucket p.2.1 p.2.2 else ([],[])) := funext heq
  rw [he]
  exact hmeas

/-- The strategy passed to the unweighted assumption replays the compiled
weighted program on the draws visible in the child history. -/
noncomputable def liftedWeightedStrategy (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) (G : Graph) (S : Strategy) : Strategy :=
  inducedWeightedStrategy (weightedReductionProgram r child) n m r T ε G S
    (translatedWeightedUpdate r n m (weightedClass r n ε hp he))

private theorem liftStrategy_unit_weights (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) (G : Graph) (S : Strategy) (hist : History) :
    ∀ w ∈ (liftedWeightedStrategy r n m T child ε hp he G S hist).2, w = 1 := by
  have allReplies (H : Graph) (msg : EncodedUpdate) :
      ∀ w ∈ (translatedWeightedUpdate r n m (weightedClass r n ε hp he) H msg).2, w = 1 := by
    rcases translatedWeightedUpdate_shape (r := r) (n := n) (m := m)
      (weightedClass r n ε hp he) H msg with h | ⟨i,u,v,h⟩ | ⟨i,h⟩ <;> simp [h]
  unfold liftedWeightedStrategy inducedWeightedStrategy
  exact allReplies _ _

private theorem deliver_preserves_unit_weights {n m b : ℕ} {G H : Graph} {msg : EncodedUpdate}
    (hG : UnweightedInput G) (hMsg : ∀ w ∈ msg.2, w = 1)
    (hd : deliver n m b false G msg = some H) : UnweightedInput H := by
  rcases weightedDeliver_cases hd with ⟨e,rfl,rfl⟩ | ⟨id,rfl,_,rfl⟩
  · intro f hf
    rcases List.mem_append.mp hf with hmem | hmem
    · exact hG f hmem
    · have he : f = e := List.mem_singleton.mp hmem
      rw [he]
      exact hMsg _ (by simp)
  · exact fun e he => hG e (List.mem_of_mem_filter he)

private theorem interaction_preserves_unit_weights (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hG : UnweightedInput G)
    (hS : ∀ hist w, w ∈ (S hist).2 → w = 1) (i : ℕ) :
    UnweightedInput (interaction P n m b T ε G false S ω i).G := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    let s := interaction P n m b T ε G false S ω i
    change UnweightedInput (onlineStep P n m b T ε G false S ω s).G
    have hs : UnweightedInput s.G := ih
    by_cases inactive : s.done = true ∨ s.machine.halted = true
    · simpa only [onlineStep,if_pos inactive] using hs
    · simp only [onlineStep,if_neg inactive]
      cases hf : P[s.machine.pc]? with
      | none => exact hs
      | some op =>
        cases op
        all_goals try exact hs
        dsimp only
        split
        · exact hs
        · split
          · exact hs
          · rename_i H hD
            exact deliver_preserves_unit_weights hs (hS _ ) hD

theorem liftedWeightedInteraction_unit_weights (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (i : ℕ) :
    let K := runtimeClassCount n r ε hp he
    let G' := liftedInput n (weightedClass r n ε hp he) G
    UnweightedInput
      (interaction child (n*K) m 0 T (ε/2) G' false (liftedWeightedStrategy r n m T child ε hp he G S) ω i).G := by
  dsimp only
  refine interaction_preserves_unit_weights _ _ _ _ _ _ _ _ _ ?_
    (liftStrategy_unit_weights r n m T child ε hp he G S) i
  intro e heMem
  obtain ⟨edge,_,rfl⟩ := List.mem_map.mp heMem
  rfl

theorem liftedWeightedStrategy_measurable (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) (G : Graph) (S : Strategy) (hS : Measurable S) :
    Measurable (liftedWeightedStrategy r n m T child ε hp he G S) := by
  apply inducedWeightedStrategy_measurable _ _ _ _ _ _ _ _ hS
  apply translatedWeightedUpdate_measurable
  unfold weightedClass
  apply measurable_runtimeBucket _ _ hp
  positivity

theorem liftedWeightedStrategy_deliver (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (history : History) (step : ℕ) :
    let P := weightedReductionProgram r child
    let s := interaction P n m r T ε G false S ω step
    let K := runtimeClassCount n r ε hp he
    let bucket := weightedClass r n ε hp he
    history.2.2 = s.history.2.2 → parentYieldMatches P (childYieldCount history) s →
    deliver (n*K) m 0 false (liftedInput n bucket s.G)
        (liftedWeightedStrategy r n m T child ε hp he G S history) =
      (deliver n m r false s.G (S (preYieldHistory s))).bind fun H =>
        @ite (Option Graph) (PolynomialWeightRange r n H) (Classical.propDecidable _)
          (some (liftedInput n bucket H)) none := by
  dsimp only
  intro ht hy
  have h := inducedWeightedStrategy_correct (weightedReductionProgram r child)
    n m r T ε G S (translatedWeightedUpdate r n m (weightedClass r n ε hp he)) ω history step ht hy
  unfold liftedWeightedStrategy
  rw [h]
  exact translatedWeightedUpdate_deliver _ _ _

theorem weightedClass_band (r n : ℕ) (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1)
    (G : Graph) (hWeights : PolynomialWeightRange r n G) :
    let lower := (((max 2 (n : ℝ))^r)⁻¹)
    ∀ e ∈ G, lower*(1+ε/2)^(weightedClass r n ε hp he e).val ≤ e.weight ∧
      e.weight < lower*(1+ε/2)^((weightedClass r n ε hp he e).val+1) := by
  intro lower e heG
  have hu := (runtimeClassCount_spec n r hp he).2.2.2
  have hBand : lower ≤ e.weight ∧ e.weight ≤ (max 2 (n : ℝ))^r := by
    simpa only [lower,Nat.cast_max,Nat.cast_ofNat] using hWeights e heG
  simpa only [weightedClass,bucketLower,lower] using
    runtimeBucket_band (runtimeClassCount_spec n r hp he).1 e hBand.1 (hBand.2.trans_lt hu)

theorem weightedReduction_initializes (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (hn : 0 < n) (hm : n < m) (hg : G.length ≤ m) (hWeights : PolynomialWeightRange r n G) :
    let K := runtimeClassCount n r ε hp he
    let lower := (((max 2 (n : ℝ))^r)⁻¹)
    ∃ ticks ≤ 100*(r+1)*(n+m+1)*K,
      let u := interaction (weightedReductionProgram r child) n m r T ε G false S ω ticks
      u.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child 0 ∧
      u.work = ticks ∧ u.done = false ∧ u.G = G ∧ u.outputs = [] ∧
      u.history = ([],[],[]) ∧ u.message = ([],[]) ∧
      virtualState u.machine 0 = ({} : VehicleRoutingSurvey.Routing.ArithmeticState) ∧
      LiftedLayout u.machine n m K G.length lower (1+ε/2) ∧
      VirtualInitialBuffer u.machine (n*K) m (ε/2) (liftedInput n (weightedClass r n ε hp he) G) ∧
      VirtualUpdateBuffer u.machine ([],[]) ∧
      LegalRowMirror n (n*K) m (fun k => lower*(1+ε/2)^k) (virtualState u.machine 0) u.machine := by
  let K := runtimeClassCount n r ε hp he
  obtain ⟨hK,_,hlo,hhi⟩ := runtimeClassCount_spec n r hp he
  obtain ⟨ticks,hWork,hState⟩ := weightedReduction_dense_startup r n m T K child ε G S ω
    (weightedClass r n ε hp he) hn hm hp hK
    (by simpa only [bucketLower,Nat.cast_max,Nat.cast_ofNat] using hlo)
    (by simpa only [bucketLower,Nat.cast_max,Nat.cast_ofNat] using hhi)
    (weightedClass_band r n ε hp he G hWeights)
  exact ⟨ticks,hWork.trans (weighted_init_overhead r n m K G.length hK hg),hState⟩

theorem liftedWeightedStrategy_deliver_at_yield (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (c : InteractionState) (step : ℕ) :
    let P := weightedReductionProgram r child
    let p := interaction P n m r T ε G false S ω step
    let K := runtimeClassCount n r ε hp he
    let bucket := weightedClass r n ε hp he
    RecordedUpdatePrefix c.outputs.length c.history.1 →
    p.done = false → p.machine.halted = false → P[p.machine.pc]? = some .yield →
    c.outputs.length = p.outputs.length → c.history.2.2 = p.history.2.2 →
    c.G = liftedInput n bucket p.G →
    deliver (n*K) m 0 false c.G
      (liftedWeightedStrategy r n m T child ε hp he G S (preYieldHistory c)) =
      (deliver n m r false p.G (S (preYieldHistory p))).bind fun H =>
        @ite (Option Graph) (PolynomialWeightRange r n H) (Classical.propDecidable _)
          (some (liftedInput n bucket H)) none := by
  dsimp only
  intro hPrefix hdone hhalt hfetch hCount hDraws hGraph
  rw [hGraph]
  apply liftedWeightedStrategy_deliver r n m T child ε hp he G S ω (preYieldHistory c) step
  · exact hDraws
  · exact ⟨hdone,hhalt,hfetch,by rw [childYieldCount_preYieldHistory hPrefix,hCount]⟩

theorem liftedWeightedStrategy_reply_at_yield (r n m T : ℕ) (child : OnlineProgram)
    (ε : ℝ) (hp : 0 < ε) (he : ε ≤ 1) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (c : InteractionState) (step : ℕ) :
    let P := weightedReductionProgram r child
    let p := interaction P n m r T ε G false S ω step
    RecordedUpdatePrefix c.outputs.length c.history.1 →
    p.done = false → p.machine.halted = false → P[p.machine.pc]? = some .yield →
    c.outputs.length = p.outputs.length → c.history.2.2 = p.history.2.2 →
    liftedWeightedStrategy r n m T child ε hp he G S (preYieldHistory c) =
      translatedWeightedUpdate r n m (weightedClass r n ε hp he) p.G (S (preYieldHistory p)) := by
  dsimp only
  intro hPrefix hdone hhalt hfetch hCount hDraws
  unfold liftedWeightedStrategy
  apply inducedWeightedStrategy_correct
    (weightedReductionProgram r child) n m r T ε G S _ ω (preYieldHistory c) step
  · exact hDraws
  · exact ⟨hdone,hhalt,hfetch,by rw [childYieldCount_preYieldHistory hPrefix,hCount]⟩

set_option maxHeartbeats 900000 in
theorem weightedReduction_live_yield (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (he₀ : 0 < ε) (he₁ : ε ≤ 1) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (step : ℕ) (c : InteractionState) (H : Graph) :
    let P := weightedReductionProgram r child
    let p := interaction P n m r T ε G false S ω step
    let K := runtimeClassCount n r ε he₀ he₁
    let bucket := weightedClass r n ε he₀ he₁
    let lower := (((max 2 (n : ℝ))^r)⁻¹)
    let G' := liftedInput n bucket G
    LiftedMachineReady n m K G.length ε lower (1+ε/2) G' c p.machine →
    p.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc →
    p.done = false → c.done = false → c.machine.halted = false →
    child[c.machine.pc]? = some .yield →
    RecordedUpdatePrefix c.outputs.length c.history.1 →
    c.outputs.length = p.outputs.length → c.history.2.2 = p.history.2.2 →
    c.G = liftedInput n bucket p.G →
    p.outputs.length+1 < T+1 →
    deliver n m r false p.G (S (preYieldHistory p)) = some H → PolynomialWeightRange r n H →
    ∃ ticks, 1 ≤ ticks ∧ ticks ≤ 37+5*K ∧
      let d := onlineStep child (n*K) m 0 T (ε/2) G' false
        (liftedWeightedStrategy r n m T child ε he₀ he₁ G S) ω c
      let q := interaction P n m r T ε G false S ω (step+ticks)
      q.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child d.machine.pc ∧
      q.work = p.work+ticks ∧ q.done = false ∧ d.done = false ∧
      LiftedMachineReady n m K G.length ε lower (1+ε/2) G' d q.machine ∧
      q.G = H ∧ d.G = liftedInput n bucket H ∧
      q.outputs = p.outputs ++ [⟨p.G,readOutput p.machine,p.work+1⟩] ∧
      d.outputs = c.outputs ++ [⟨c.G,readOutput c.machine,c.work+1⟩] ∧
      d.history.2.2 = q.history.2.2 ∧ RecordedUpdatePrefix d.outputs.length d.history.1 ∧
      d.message.1.length ≤ 4 ∧ d.message.2.length ≤ 1 := by
  classical
  let P := weightedReductionProgram r child
  let p := interaction P n m r T ε G false S ω step
  let K := runtimeClassCount n r ε he₀ he₁
  let bucket := weightedClass r n ε he₀ he₁
  let lower := (((max 2 (n : ℝ))^r)⁻¹)
  let ratio := 1+ε/2
  let G' := liftedInput n bucket G
  let C := liftedWeightedStrategy r n m T child ε he₀ he₁ G S
  dsimp only
  intro hReady hPC hPD hCD hCH hFetch hPrefix hCount hDraws hGraph hHorizon hDeliver hBand
  change LiftedMachineReady n m K G.length ε lower ratio G' c p.machine at hReady
  have pH : p.machine.halted = false :=
    (congrArg VehicleRoutingSurvey.Routing.ArithmeticState.halted hReady.project).trans hCH
  have pFetch : P[p.machine.pc]? = some .yield := by
    rw [show p.machine.pc = _ from hPC]
    exact weightedReduction_yield_fetch r child hFetch
  let d := onlineStep child (n*K) m 0 T (ε/2) G' false C ω c
  let msg := S (preYieldHistory p)
  let msgC := C (preYieldHistory c)
  have childHorizon : c.outputs.length+1 < T+1 := by rw [hCount]; exact hHorizon
  have childDeliver' := liftedWeightedStrategy_deliver_at_yield r n m T child ε he₀ he₁ G S ω c step
  dsimp only at childDeliver'
  have childDelivery : deliver (n*K) m 0 false c.G msgC = some (liftedInput n bucket H) := by
    have hRel : deliver (n*K) m 0 false c.G msgC =
        (deliver n m r false p.G msg).bind (fun next =>
          if PolynomialWeightRange r n next then some (liftedInput n bucket next) else none) :=
      childDeliver' hPrefix hPD pH pFetch hCount hDraws hGraph
    have hD : deliver n m r false p.G msg = some H := hDeliver
    rw [hRel,hD]
    simp [hBand]
  have childReply : msgC = translatedWeightedUpdate r n m bucket p.G msg :=
    liftedWeightedStrategy_reply_at_yield r n m T child ε he₀ he₁ G S ω c step
      hPrefix hPD pH pFetch hCount hDraws
  have hd := onlineStep_liveYield child (n*K) m 0 T (ε/2) G' false C ω c hCD hCH hFetch
    childHorizon (liftedInput n bucket H) childDelivery
  let p1 := onlineStep P n m r T ε G false S ω p
  have hp1 := onlineStep_liveYield P n m r T ε G false S ω p hPD pH pFetch hHorizon H hDeliver
  have p1Machine : p1.machine = {p.machine with pc := p.machine.pc+1} :=
    congrArg InteractionState.machine hp1
  have dMachine : d.machine = {c.machine with pc := c.machine.pc+1} :=
    congrArg InteractionState.machine hd
  have dDone : d.done = false := (congrArg InteractionState.done hd).trans hCD
  have p1Done : p1.done = false := (congrArg InteractionState.done hp1).trans hPD
  have p1Halt : p1.machine.halted = false := (congrArg (fun t => t.machine.halted) hp1).trans pH
  have p1PC : p1.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc+1 := by
    rw [p1Machine]
    change p.machine.pc+1 = _
    rw [show p.machine.pc = _ from hPC]
  have p1Msg : p1.message = msg := congrArg InteractionState.message hp1
  have dMsg : d.message = msgC := congrArg InteractionState.message hd
  have p1Ready : LiftedMachineReady n m K G.length ε lower ratio G' c p1.machine := by
    rw [p1Machine]
    exact hReady.setPC _
  let f := onlineStep P n m r T ε G false S ω
  let run := interaction P n m r T ε G false S ω
  have pOne : run (step+1) = p1 := Function.iterate_succ_apply' f step _
  have finish (t : ℕ) (ht : t ≤ 36+5*K) (q : InteractionState)
      (hqRun : f^[t] p1 = q)
      (hqPC : q.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child (c.machine.pc+1))
      (hqWork : q.work = p1.work+t) (hqDone : q.done = false)
      (hqG : q.G = p1.G) (hqOut : q.outputs = p1.outputs) (hqHist : q.history = p1.history)
      (hProjection : virtualState q.machine (c.machine.pc+1) = virtualState p1.machine (c.machine.pc+1))
      (hRegs : ∀ i, i = 4 ∨ (16 ≤ i ∧ i ≤ 34 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 31) →
        q.machine.nr i = p1.machine.nr i)
      (hReals : ∀ i, 6 < i → i < 64 → q.machine.rr i = p1.machine.rr i)
      (hNMs : ∀ a < p1.machine.nr 19, q.machine.nm a = p1.machine.nm a)
      (hRMs : ∀ a < p1.machine.nr 19, q.machine.rm a = p1.machine.rm a)
      (hUpdate : VirtualUpdateBuffer q.machine msgC)
      (hShape : (∃ i u v, msgC.1 = [0,i,u,v]) ∨ ∃ i, msgC.1 = [1,i])
      (hSizes : msgC.1.length ≤ 4 ∧ msgC.2.length ≤ 1) :
      let ticks := 1+t
      run (step+ticks) = q ∧ 1 ≤ ticks ∧ ticks ≤ 37+5*K ∧
      q.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child d.machine.pc ∧
      q.work = p.work+ticks ∧ q.done = false ∧ d.done = false ∧
      LiftedMachineReady n m K G.length ε lower ratio G' d q.machine ∧
      q.G = H ∧ d.G = liftedInput n bucket H ∧
      q.outputs = p.outputs ++ [⟨p.G,readOutput p.machine,p.work+1⟩] ∧
      d.outputs = c.outputs ++ [⟨c.G,readOutput c.machine,c.work+1⟩] ∧
      d.history.2.2 = q.history.2.2 ∧ RecordedUpdatePrefix d.outputs.length d.history.1 ∧
      d.message.1.length ≤ 4 ∧ d.message.2.length ≤ 1 := by
    dsimp only
    refine ⟨?_,by omega,by omega,?_,?_,hqDone,dDone,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change f^[step+(1+t)] {G := G} = q
      rw [show step+(1+t) = t+(step+1) by omega,Function.iterate_add_apply]
      change f^[t] (run (step+1)) = q
      rw [pOne,hqRun]
    · rw [dMachine]
      exact hqPC
    · have p1work : p1.work = p.work+1 := congrArg InteractionState.work hp1
      rw [hqWork,p1work,Nat.add_assoc]
    · exact p1Ready.afterUpdate dMachine hProjection hRegs hReals hNMs hRMs (dMsg.symm ▸ hUpdate)
    · exact hqG.trans (congrArg InteractionState.G hp1)
    · exact congrArg InteractionState.G hd
    · exact hqOut.trans (congrArg InteractionState.outputs hp1)
    · exact congrArg InteractionState.outputs hd
    · have dDraw : d.history.2.2 = c.history.2.2 := congrArg (fun t => t.history.2.2) hd
      have pDraw : p1.history.2.2 = p.history.2.2 := congrArg (fun t => t.history.2.2) hp1
      exact dDraw.trans (hDraws.trans ((congrArg (fun hist => hist.2.2) hqHist).trans pDraw).symm)
    · exact RecordedUpdatePrefix.after_liveYield child (n*K) m 0 T (ε/2) G' false C ω c
        hPrefix hCD hCH hFetch childHorizon (liftedInput n bucket H) childDelivery hShape
    · rw [dMsg]; exact hSizes
  have p1Band := p1Ready.layout
  obtain ⟨_,_,_,_,bufNat,bufReal,_⟩ := p1Band.memory_bounds
  rcases weightedDeliver_cases hDeliver with ⟨e,hm,he⟩ | ⟨id,hm,_,he⟩
  · have hem : e ∈ H := by rw [he]; simp
    let k := (bucket e).val
    have hk : k < K := (bucket e).isLt
    have hClass := weightedClass_band r n ε he₀ he₁ H hBand e hem
    have hLower : p1.machine.rr 40 * p1.machine.rr 36^k ≤ e.weight := by
      rw [p1Band.lowReg,p1Band.ratioReg]
      exact hClass.1
    have hUpper : e.weight < p1.machine.rr 40 * p1.machine.rr 36^(k+1) := by
      rw [p1Band.lowReg,p1Band.ratioReg]
      exact hClass.2
    have hDir : p1.machine.nm (p1.machine.nr 34+k) = n*k := (p1Band.directory k hk).trans (Nat.mul_comm _ _)
    have hm' : msg = ([0,e.id,e.u,e.v],[e.weight]) := hm
    have hmsg : p1.message = ([0,e.id,e.u,e.v],[e.weight]) := p1Msg.trans hm'
    have hReply : msgC = ([0,e.id,n*k+e.u,n*k+e.v],[1]) := by
      rw [childReply]
      change translatedWeightedUpdate r n m bucket p.G msg = _
      have hd' : deliver n m r false p.G msg = some H := hDeliver
      rw [hm'] at hd' ⊢
      simp [translatedWeightedUpdate,hd',hBand,liftClassEdge,k]
    let t := 36+5*k
    let q := f^[t] p1
    obtain ⟨qPC,qWork,qDone,_,qUpdate,qMemN,qMemR,qRegs,qReals,qG,qOut,qHist,_,qProj⟩ :=
      weightedReduction_adapter_insert r n m T child ε G S ω p1 hFetch p1PC p1Halt p1Done e k hmsg
        (by rw [p1Band.lowReg]; dsimp [lower]; positivity)
        (by rw [p1Band.ratioReg]; dsimp [ratio]; linarith)
        hLower hUpper hDir
    have hFinish := finish t (by dsimp [t]; omega) q rfl qPC qWork qDone qG qOut qHist
      (qProj (by omega) (by omega))
      (fun j hj => qRegs j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun j hj _ => qReals j hj)
      (fun a ha => by rw [qMemN]; simp only [Function.update_of_ne (by omega : a ≠ p1.machine.nr 19),
        Function.update_of_ne (by omega : a ≠ p1.machine.nr 19+1),
        Function.update_of_ne (by omega : a ≠ p1.machine.nr 19+2),
        Function.update_of_ne (by omega : a ≠ p1.machine.nr 19+3)])
      (fun a ha => by rw [qMemR,Function.update_of_ne (by have := p1Band.realUpdateBase; omega)])
      (hReply.symm ▸ qUpdate) (Or.inl ⟨_,_,_,congrArg Prod.fst hReply⟩) (by simp [hReply])
    dsimp only at hFinish
    obtain ⟨hq,hl,hu,rest⟩ := hFinish
    refine ⟨1+t,hl,hu,?_⟩
    rwa [show interaction (weightedReductionProgram r child) n m r T ε G false S ω (step+(1+t)) = q from hq]
  · have hm' : msg = ([1,id],[]) := hm
    have hmsg : p1.message = ([1,id],[]) := p1Msg.trans hm'
    have hReply : msgC = ([1,id],[]) := by
      rw [childReply]
      change translatedWeightedUpdate r n m bucket p.G msg = _
      have hd' : deliver n m r false p.G msg = some H := hDeliver
      rw [hm'] at hd' ⊢
      simp [translatedWeightedUpdate,hd',hBand]
    let q := f^[11] p1
    obtain ⟨qPC,qWork,qDone,_,qUpdate,qMemN,qMemR,qRegs,qReals,qG,qOut,qHist,_,qProj⟩ :=
      weightedReduction_adapter_delete r n m T child ε G S ω p1 hFetch p1PC p1Halt p1Done id hmsg
    have hFinish := finish 11 (by omega) q rfl qPC qWork qDone qG qOut qHist (qProj (by omega))
      (fun j hj => qRegs j (by omega) (by omega) (by omega) (by omega))
      (fun j _ _ => congrFun qReals j)
      (fun a ha => by rw [qMemN]; simp only [Function.update_of_ne (by omega : a ≠ p1.machine.nr 19),
        Function.update_of_ne (by omega : a ≠ p1.machine.nr 19+1)])
      (fun a _ => congrFun qMemR a)
      (hReply.symm ▸ qUpdate) (Or.inr ⟨id,congrArg Prod.fst hReply⟩) (by simp [hReply])
    dsimp only at hFinish
    obtain ⟨hq,hl,hu,rest⟩ := hFinish
    refine ⟨12,hl,hu,?_⟩
    rwa [show interaction (weightedReductionProgram r child) n m r T ε G false S ω (step+12) = q from hq]

theorem weightedReduction_final_yield (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (he₀ : 0 < ε) (he₁ : ε ≤ 1) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (step : ℕ) (c : InteractionState) :
    let P := weightedReductionProgram r child
    let p := interaction P n m r T ε G false S ω step
    let K := runtimeClassCount n r ε he₀ he₁
    let bucket := weightedClass r n ε he₀ he₁
    let G' := liftedInput n bucket G
    p.done = false → p.machine.halted = false → P[p.machine.pc]? = some .yield →
    c.done = false → c.machine.halted = false → child[c.machine.pc]? = some .yield →
    RecordedUpdatePrefix c.outputs.length c.history.1 →
    c.outputs.length = p.outputs.length → c.history.2.2 = p.history.2.2 →
    c.G = liftedInput n bucket p.G →
    (¬ (p.outputs.length+1 < T+1 ∧ ∃ H,
      deliver n m r false p.G (S (preYieldHistory p)) = some H ∧ PolynomialWeightRange r n H)) →
    let d := onlineStep child (n*K) m 0 T (ε/2) G' false
      (liftedWeightedStrategy r n m T child ε he₀ he₁ G S) ω c
    let q := interaction P n m r T ε G false S ω (step+1)
    (q.done = true ∨ ¬ PolynomialWeightRange r n q.G) ∧ d.done = true ∧ q.work = p.work+1 ∧
    q.outputs = p.outputs ++ [⟨p.G,readOutput p.machine,p.work+1⟩] ∧
    d.outputs = c.outputs ++ [⟨c.G,readOutput c.machine,c.work+1⟩] := by
  classical
  let P := weightedReductionProgram r child
  let p := interaction P n m r T ε G false S ω step
  let K := runtimeClassCount n r ε he₀ he₁
  let bucket := weightedClass r n ε he₀ he₁
  let G' := liftedInput n bucket G
  let C := liftedWeightedStrategy r n m T child ε he₀ he₁ G S
  dsimp only
  intro hPD hPH hPF hCD hCH hCF hPrefix hCount hDraw hGraph hStops
  let q := onlineStep P n m r T ε G false S ω p
  let d := onlineStep child (n*K) m 0 T (ε/2) G' false C ω c
  have hq : interaction (weightedReductionProgram r child) n m r T ε G false S ω (step+1) = q :=
    Function.iterate_succ_apply' (onlineStep P n m r T ε G false S ω) step _
  rw [hq]
  change (q.done = true ∨ ¬ PolynomialWeightRange r n q.G) ∧ d.done = true ∧ q.work = p.work+1 ∧
    q.outputs = p.outputs ++ [⟨p.G,readOutput p.machine,p.work+1⟩] ∧
    d.outputs = c.outputs ++ [⟨c.G,readOutput c.machine,c.work+1⟩]
  refine ⟨?_,?_,?_,onlineStep_yield_outputs P n m r T ε G false S ω p hPD hPH hPF,
    onlineStep_yield_outputs child (n*K) m 0 T (ε/2) G' false C ω c hCD hCH hCF⟩
  · by_cases ht : T+1 ≤ p.outputs.length+1
    · exact Or.inl (congrArg InteractionState.done
        (onlineStep_finalYield P n m r T ε G false S ω p hPD hPH hPF (Or.inl ht)))
    · have ht' : p.outputs.length+1 < T+1 := Nat.lt_of_not_ge ht
      cases hnext : deliver n m r false p.G (S (preYieldHistory p)) with
      | none =>
        exact Or.inl (congrArg InteractionState.done
          (onlineStep_finalYield P n m r T ε G false S ω p hPD hPH hPF (Or.inr hnext)))
      | some H =>
        have hout : ¬ PolynomialWeightRange r n H := fun ha => hStops ⟨ht',H,hnext,ha⟩
        have hGq : q.G = H := congrArg InteractionState.G
          (onlineStep_liveYield P n m r T ε G false S ω p hPD hPH hPF ht' H hnext)
        exact Or.inr (hGq.symm ▸ hout)
  · have hFinal : T+1 ≤ c.outputs.length+1 ∨ deliver (n*K) m 0 false c.G (C (preYieldHistory c)) = none := by
      by_cases ht : T+1 ≤ p.outputs.length+1
      · exact Or.inl (by rw [hCount]; exact ht)
      · right
        have ht' : p.outputs.length+1 < T+1 := Nat.lt_of_not_ge ht
        have rel := liftedWeightedStrategy_deliver_at_yield r n m T child ε he₀ he₁ G S ω c step
        dsimp only at rel
        refine (rel hPrefix hPD hPH hPF hCount hDraw hGraph).trans ?_
        change (deliver n m r false p.G (S (preYieldHistory p))).bind _ = none
        cases hnext : deliver n m r false p.G (S (preYieldHistory p)) with
        | none => rfl
        | some H =>
          have hout : ¬ PolynomialWeightRange r n H := fun ha => hStops ⟨ht',H,hnext,ha⟩
          simp [hout]
    exact congrArg InteractionState.done
      (onlineStep_finalYield child (n*K) m 0 T (ε/2) G' false C ω c hCD hCH hCF hFinal)
  · change (onlineStep P n m r T ε G false S ω p).work = p.work+1
    have hd' : p.done = false := hPD
    have hh' : p.machine.halted = false := hPH
    have hf' : P[p.machine.pc]? = some .yield := hPF
    simp only [onlineStep,hd',hh',Bool.false_eq_true,or_self,if_false,hf']
    split
    · rfl
    · split <;> rfl

/-- Turn the compiled simulation's output and cost relations into the
weighted success predicate. The child uses the same edge capacity and tape. -/
theorem dense_success_of_lifted_trace (r n m T : ℕ) (P : OnlineProgram) (B : ResourceBounds)
    (A ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hB : PositiveBounds B)
    (hA : 0 ≤ A) (hp : 0 < ε) (he : ε ≤ 1) (hn : 0 < n) (hm : n ≤ m)
    (k : ℕ) (first childFirst : Snapshot) (rest childRest : List Snapshot) :
    let s := interaction P n m r T ε G false S ω k
    let K := runtimeClassCount n r ε hp he
    let bucket := weightedClass r n ε hp he
    let decode := decodeClassEdge n (bucketLower (((max 2 n : ℝ)^r)⁻¹) ε)
    (s.done = true ∨ ¬ PolynomialWeightRange r n s.G) →
    s.outputs = first::rest →
    (childFirst.work : ℝ) ≤ initBudget B (n*K) m (ε/2) →
    (first.work : ℝ) ≤ A*((childFirst.work : ℝ)+((n : ℝ)+m+1)*K) →
    (∀ (j : ℕ) (frame : Snapshot), s.outputs[j]? = some frame →
      ∃ childFrame : Snapshot, (childFirst::childRest)[j]? = some childFrame ∧
        childFrame.G = liftedInput n bucket frame.G ∧ frame.H = childFrame.H.map decode ∧
        ValidGraph n frame.G ∧ PolynomialWeightRange r n frame.G ∧
        (frame.work : ℝ)-first.work ≤
          A*((childFrame.work : ℝ)-childFirst.work+((j : ℝ)+1)*K)) →
    (∀ (j : ℕ) (frame : Snapshot), (childFirst::childRest)[j]? = some frame →
      ReweightedSubgraph (n*K) frame.G frame.H ∧ SpectralApprox (n*K) (ε/2) frame.G frame.H ∧
      (frame.H.length : ℝ) ≤ sizeBudget B (n*K) m (ε/2) ∧
      (frame.work : ℝ)-childFirst.work ≤ updateBudget B m j (ε/2)) →
    SuccessfulOnInputs P (weightedBounds B A (classFactor r))
      n m r T ε G false S (PolynomialWeightRange r n) ω := by
  dsimp only
  intro done outputs childInit parentInit hsim hchild
  have hD : 1 ≤ classFactor r := by unfold classFactor; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hK : (runtimeClassCount n r ε hp he : ℝ) ≤ classFactor r*logCapacity m*ε⁻¹ :=
    (Nat.cast_le.mpr (runtimeClassCount_spec n r hp he).2.1).trans
      (polynomialBucketCount_le_logCapacity hm hp he)
  refine ⟨k,done,first,rest,outputs,?_,?_⟩
  · refine parentInit.trans ((mul_le_mul_of_nonneg_left (add_le_add childInit ?_) hA).trans
      (weighted_initBudget B hB n m _ hA hD hp he hK))
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hK (show 0 ≤ (n : ℝ)+m+1 by positivity)
  · intro j p hframe
    obtain ⟨c, hc, hgraph, hout, hv, hweights, hcost⟩ := hsim j p hframe
    obtain ⟨hsup, hspec, hsize, hupdate⟩ := hchild j c hc
    rw [hgraph] at hsup hspec
    have hband : ∀ e ∈ p.G, ((max 2 n : ℝ)^r)⁻¹ ≤ e.weight ∧ e.weight ≤ (max 2 n : ℝ)^r := by
      intro e he'
      simpa only [Nat.cast_max, Nat.cast_ofNat] using hweights e he'
    obtain ⟨hPSup, hPSpec, hLen⟩ := runtime_weighted_sparsifier n r hn hp he p.G c.H hv hband hsup hspec
    rw [hout]
    refine ⟨hPSup,hPSpec,?_,?_⟩
    · rw [hLen]
      exact hsize.trans (lifted_sizeBudget B hB n m _ hp hK)
    · refine hcost.trans ((mul_le_mul_of_nonneg_left (add_le_add hupdate ?_) hA).trans
        (weighted_updateBudget B hB m j hA hD hp he))
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hK (show 0 ≤ (j : ℝ)+1 by positivity)

/-- Discharge the mission's snapshot and budget predicates from the exact
packed-array run. This also covers a zero-vertex input with positive capacity. -/
theorem sparse_success_of_exact_trace (r n m T : ℕ) (child : OnlineProgram) (B : ResourceBounds)
    (A ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hB : PositiveBounds B)
    (hA : 100*(r+1 : ℝ) ≤ A) (hp : 0 < ε) (he : ε < 1/2) (hs : n = 0 ∨ m ≤ n)
    (k : ℕ) (first : Snapshot) (rest : List Snapshot) :
    let s := interaction (weightedReductionProgram r child) n m r T ε G false S ω k
    s.done = true → s.outputs = first::rest → first.work ≤ 100*(n+m+1) →
    (∀ j (o : Snapshot), s.outputs[j]? = some o →
      ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧ o.work ≤ first.work+100*(j+1)) →
    SuccessfulOnInputs (weightedReductionProgram r child) (weightedBounds B A (classFactor r))
      n m r T ε G false S (PolynomialWeightRange r n) ω := by
  dsimp only
  intro hd ho hi frames
  have ha100 : 100 ≤ A := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hd1 : 1 ≤ classFactor r := by unfold classFactor; linarith [Nat.cast_nonneg (α := ℝ) r]
  have budgets := fun j => weighted_exact_budgets B hB n m j (by linarith : 1 ≤ A) hd1 hp (by linarith)
  refine ⟨k, Or.inl hd, first, rest, ho, ?_, ?_⟩
  · apply le_trans _ (budgets 0).2.1
    have hinit : (first.work : ℝ) ≤ 100*((n : ℝ)+m+1) := by exact_mod_cast hi
    exact hinit.trans (mul_le_mul_of_nonneg_right ha100 (by positivity))
  · intro j o hj
    obtain ⟨hg, hlen, hperm, hw⟩ := frames j o hj
    obtain ⟨hsub, hspec, heq⟩ := exact_weighted_sparsifier hp.le hg hperm
    have hglen : o.G.length ≤ n := by
      rcases hs with hzero | hmn
      · cases hlist : o.G with
        | nil => simp
        | cons e es =>
          have hv := (hg.2 e (by simp [hlist])).1
          omega
      · exact hlen.trans hmn
    refine ⟨hsub, hspec, (show (o.H.length : ℝ) ≤ n by exact_mod_cast heq ▸ hglen).trans
      (budgets j).1, ?_⟩
    have hwork : (o.work : ℝ) ≤ first.work+100*((j : ℝ)+1) := by exact_mod_cast hw
    exact (sub_le_iff_le_add'.mpr hwork).trans
      ((mul_le_mul_of_nonneg_right ha100 (by positivity)).trans (budgets j).2.2)

private structure DenseReach (r n m K g startup : ℕ) (child : OnlineProgram) (ε lower : ℝ)
    (bucket : Edge → Fin K) (G' : Graph) (p c : InteractionState) : Prop where
  pc : p.machine.pc = 95+childEntry (weightLiftInit r).length weightWrapperHooks child c.machine.pc
  live : p.done = false
  ready : LiftedMachineReady n m K g ε lower (1+ε/2) G' c p.machine
  graph : c.G = liftedInput n bucket p.G
  valid : ValidGraph n p.G
  capacity : p.G.length ≤ m
  admissible : PolynomialWeightRange r n p.G
  draws : c.history.2.2 = p.history.2.2
  transcript : RecordedUpdatePrefix c.outputs.length c.history.1
  messageLength : c.message.1.length ≤ 4 ∧ c.message.2.length ≤ 1
  outputs : WeightedOutputTrace r n bucket (bucketLower lower ε) startup (37+5*K) p c

set_option maxHeartbeats 2200000 in
theorem weightedReduction_dense_correct
    (r : ℕ) (child : OnlineProgram) (B : ResourceBounds) (A : ℝ)
    (hB : PositiveBounds B) (hA : 100*(r+1 : ℝ) ≤ A)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hp : 0 < ε) (he : ε < 1/2)
    (hn : 0 < n) (hm : n < m) (hg : ValidGraph n G) (hcap : G.length ≤ m)
    (hrange : PolynomialWeightRange r n G) (_hS : Measurable S) :
    let he₁ : ε ≤ 1 := by linarith
    let K := runtimeClassCount n r ε hp he₁
    let U := liftedInput n (weightedClass r n ε hp he₁) G
    let C := liftedWeightedStrategy r n m T child ε hp he₁ G S
    ∀ ω, SuccessfulOnInputs child B (n*K) m 0 T (ε/2) U false C UnweightedInput ω →
      SuccessfulOnInputs (weightedReductionProgram r child) (weightedBounds B A (classFactor r))
        n m r T ε G false S (PolynomialWeightRange r n) ω := by
  classical
  dsimp only
  let he₁ : ε ≤ 1 := by linarith
  let K := runtimeClassCount n r ε hp he₁
  let bucket := weightedClass r n ε hp he₁
  let U := liftedInput n bucket G
  let C := liftedWeightedStrategy r n m T child ε hp he₁ G S
  let P := weightedReductionProgram r child
  let lower := (((max 2 (n : ℝ))^r)⁻¹)
  let fscale := bucketLower lower ε
  let Y := 37+5*K
  intro ω hSuccess
  let cRun := interaction child (n*K) m 0 T (ε/2) U false C ω
  let pRun := interaction P n m r T ε G false S ω
  let childStep := onlineStep child (n*K) m 0 T (ε/2) U false C ω
  have cStep (i : ℕ) : cRun (i+1) = childStep (cRun i) :=
    Function.iterate_succ_apply' childStep i _
  obtain ⟨last,hLast,cFirst,cRest,hChildOut,hChildInit,hChildGood⟩ := hSuccess
  have hDone : (cRun last).done = true :=
    hLast.resolve_right (fun hu => hu (liftedWeightedInteraction_unit_weights r n m T child ε hp he₁ G S ω last))
  obtain ⟨last',hLastLe,hDone',hLastEq,hActive⟩ :=
    interaction_first_done child (n*K) m 0 T (ε/2) U false C ω last hDone
  have hdEnd : (cRun last').done = true := hDone'
  have hEqEnd : cRun last' = cRun last := hLastEq
  have hOutEnd : (cRun last').outputs = cFirst::cRest :=
    (congrArg InteractionState.outputs hEqEnd).trans hChildOut
  have hEndPos : 0 < last' := by
    by_contra! hbad
    have hz : last' = 0 := by omega
    rw [hz] at hdEnd
    change false = true at hdEnd
    contradiction
  obtain ⟨startup,hInitBound,h0PC,h0W,h0Done,h0G,h0Out,h0Hist,h0Msg,h0Virt,h0Layout,h0Input,h0Update,h0Mirror⟩ :=
    weightedReduction_initializes r n m T child ε hp he₁ G S ω hn hm hcap hrange
  have atZero : DenseReach r n m K G.length startup child ε lower bucket U (pRun startup) (cRun 0) := by
    have hLayout : LiftedLayout (pRun startup).machine n m K G.length lower (1+ε/2) := h0Layout
    refine ⟨h0PC,h0Done,⟨h0Virt,hLayout,h0Input,h0Update,?_⟩,?_,
      ?_,?_,?_,?_,RecordedUpdatePrefix.empty,(by change 0 ≤ 4 ∧ 0 ≤ 1; decide),?_⟩
    · have hv : virtualState (pRun startup).machine 0 = (cRun 0).machine := h0Virt
      rw [← hv]
      exact h0Mirror
    · change U = liftedInput n bucket (pRun startup).G
      rw [show (pRun startup).G = G from h0G]
    · rw [show (pRun startup).G = G from h0G]; exact hg
    · rw [show (pRun startup).G = G from h0G]; exact hcap
    · rw [show (pRun startup).G = G from h0G]; exact hrange
    · change [] = (pRun startup).history.2.2
      rw [show (pRun startup).history = _ from h0Hist]
    · exact WeightedOutputTrace.initial h0Out rfl h0W.le
  have decodeYield (i j : ℕ) (hi : i < last')
      (h : DenseReach r n m K G.length startup child ε lower bucket U (pRun j) (cRun i))
      (hf : child[(cRun i).machine.pc]? = some .yield) :
      readOutput (pRun j).machine = (readOutput (cRun i).machine).map (decodeClassEdge n fscale) := by
    let c := cRun i
    let snap : Snapshot := ⟨c.G,readOutput c.machine,c.work+1⟩
    obtain ⟨hcd,hch,_⟩ := hActive i hi
    have hNextOut : (cRun (i+1)).outputs = c.outputs ++ [snap] := by
      rw [cStep]
      exact onlineStep_yield_outputs child (n*K) m 0 T (ε/2) U false C ω c hcd hch hf
    have hGet : (cRun (i+1)).outputs[c.outputs.length]? = some snap := by
      rw [hNextOut,List.getElem?_append_right le_rfl,Nat.sub_self] <;> rfl
    have hiLen : c.outputs.length < (cRun (i+1)).outputs.length :=
      (List.getElem?_eq_some_iff.mp hGet).choose
    obtain ⟨tail,hTail⟩ := interaction_outputs_prefix child (n*K) m 0 T (ε/2) U false C ω hi
    have hEndGet : (cRun last').outputs[c.outputs.length]? = some snap := by
      rw [← hTail,List.getElem?_append_left hiLen]
      exact hGet
    have hSub : ReweightedSubgraph (n*K) c.G (readOutput c.machine) :=
      (hChildGood c.outputs.length snap (by rw [hEqEnd] at hEndGet; exact hEndGet)).1
    have hCap' : c.G.length ≤ m := by rw [h.graph]; simpa [liftedInput] using h.capacity
    exact legalRowMirror_successfulYield h.ready.mirror hCap' hSub
  have reach : ∀ i < last', ∃ j,
      DenseReach r n m K G.length startup child ε lower bucket U (pRun j) (cRun i) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨startup,atZero⟩
    | succ i ih =>
      intro hi
      have hi' : i < last' := by omega
      obtain ⟨j,h⟩ := ih hi'
      let p := pRun j
      let c := cRun i
      let d := cRun (i+1)
      obtain ⟨hCD,hCH,hCP⟩ := hActive i hi'
      obtain ⟨hDD,hDH,_⟩ := hActive (i+1) hi
      have hFetch : child[c.machine.pc]? = some (child[c.machine.pc]'hCP) := List.getElem?_eq_getElem hCP
      by_cases hy : child[c.machine.pc] = .yield
      · have hCY : child[c.machine.pc]? = some .yield := hFetch.trans (congrArg some hy)
        have ph : p.machine.halted = false :=
          (congrArg VehicleRoutingSurvey.Routing.ArithmeticState.halted h.ready.project).trans hCH
        have pf : P[p.machine.pc]? = some .yield := by
          rw [h.pc]
          exact weightedReduction_yield_fetch r child hCY
        have hLive : p.outputs.length+1 < T+1 ∧ ∃ H,
            deliver n m r false p.G (S (preYieldHistory p)) = some H ∧ PolynomialWeightRange r n H := by
          by_contra hStop
          have hStopped := weightedReduction_final_yield r n m T child ε hp he₁ G S ω j c
            h.live ph pf hCD hCH hCY h.transcript h.outputs.count.symm h.draws h.graph hStop
          have hNextDone : (childStep c).done = false := by rw [← cStep i]; exact hDD
          exact Bool.noConfusion (hStopped.2.1.symm.trans hNextDone)
        obtain ⟨hHorizon,H,hDeliver,hAdmiss⟩ := hLive
        obtain ⟨cost,_,hCost,hs⟩ := weightedReduction_live_yield r n m T child ε hp he₁ G S ω j c H
          h.ready h.pc h.live hCD hCH hCY h.transcript h.outputs.count.symm h.draws h.graph hHorizon hDeliver hAdmiss
        dsimp only at hs
        rw [show onlineStep child (n*K) m 0 T (ε/2) U false C ω c = d from (cStep i).symm] at hs
        obtain ⟨qPC,qWork,qDone,_,qReady,qG,dG,qOut,dOut,dDraw,dPrefix,dLenN,dLenR⟩ := hs
        have hNew := weightedDeliver_valid h.valid h.capacity hDeliver
        have dWork : d.work = c.work+1 := by
          have hw := interaction_work_of_active child (n*K) m 0 T (ε/2) U false C ω (i+1)
            (fun a ha => ⟨(hActive a (ha.trans hi)).1,(hActive a (ha.trans hi)).2.1⟩)
          have hw' := interaction_work_of_active child (n*K) m 0 T (ε/2) U false C ω i
            (fun a ha => ⟨(hActive a (ha.trans hi')).1,(hActive a (ha.trans hi')).2.1⟩)
          exact hw.trans (congrArg (·+1) hw').symm
        have qBound : (pRun (j+cost)).work ≤ p.work+Y := qWork.trans_le (Nat.add_le_add_left hCost _)
        have hTrace := h.outputs.yieldStep qOut dOut qBound dWork h.graph (decodeYield i j hi' h hCY) h.valid h.admissible
        refine ⟨j+cost,qPC,qDone,qReady,?_,?_,?_,?_,dDraw,dPrefix,⟨dLenN,dLenR⟩,hTrace⟩
        · rw [qG]; exact dG
        · rw [qG]; exact hNew.1
        · rw [qG]; exact hNew.2
        · rw [qG]; exact hAdmiss
      · have hdLive : (childStep c).machine.halted = false := by rw [← cStep i]; exact hDH
        obtain ⟨cost,_,hCost,hs⟩ := weightedOrdinary_step r n m T K G.length child ε lower (1+ε/2)
          G U S C ω p c h.ready hn h.pc h.live hCD hCH h.messageLength h.draws.symm hFetch hy hdLive
        let pLocal := {p with machine := {p.machine with pc := p.machine.pc-95}}
        let q := (onlineStep (weightLiftProgram r child) n m r T ε G false S ω)^[cost] pLocal
        obtain ⟨hQuiet,hGlobal⟩ := hs
        have qRun : pRun (j+cost) = relocateInteraction 95 q := by
          change (onlineStep P n m r T ε G false S ω)^[j+cost] {G := G} = _
          rw [Nat.add_comm j cost, Function.iterate_add_apply]
          exact hGlobal
        obtain ⟨dcG,dcW,dcOut,dcMsg,dcHist⟩ := onlineStep_nonYield_fields child (n*K) m 0 T (ε/2)
          U false C ω c hCD hCH hFetch hy
        have d' : d = childStep c := cStep i
        have hQuiet' : LiftedOrdinaryStep r n m K G.length child ε lower (1+ε/2) U d pLocal q cost := by
          rw [d']; exact hQuiet
        change (childStep c).G = c.G at dcG
        change (childStep c).work = c.work+1 at dcW
        change (childStep c).outputs = c.outputs at dcOut
        change (childStep c).message = c.message at dcMsg
        change (childStep c).history.1 = c.history.1 at dcHist
        rw [← d'] at dcG dcW dcOut dcMsg dcHist
        have qG : (pRun (j+cost)).G = p.G := by rw [qRun]; exact hQuiet'.graph
        have qOut : (pRun (j+cost)).outputs = p.outputs := by rw [qRun]; exact hQuiet'.outputs
        have qWork : (pRun (j+cost)).work ≤ p.work+35 := by
          rw [qRun]
          exact hQuiet'.work.trans_le (Nat.add_le_add_left hCost _)
        have qDraw : d.history.2.2 = (pRun (j+cost)).history.2.2 := by rw [qRun]; exact hQuiet'.draws.symm
        refine ⟨j+cost,?_,?_,?_,?_,?_,?_,?_,qDraw,?_,?_,h.outputs.ordinary qOut dcOut qWork dcW⟩
        · rw [qRun]
          change 95+q.machine.pc = _
          rw [hQuiet'.pc]
        · rw [qRun]; exact hQuiet'.done
        · rw [qRun]
          exact hQuiet'.ready.setPC _
        · rw [qG,dcG]; exact h.graph
        · rw [qG]; exact h.valid
        · rw [qG]; exact h.capacity
        · rw [qG]; exact h.admissible
        · rw [dcOut,dcHist]; exact h.transcript
        · rw [dcMsg]; exact h.messageLength
  let i := last'-1
  have hi : i < last' := by dsimp [i]; omega
  have hiEnd : i+1 = last' := by dsimp [i]; omega
  obtain ⟨j,h⟩ := reach i hi
  let p := pRun j
  let c := cRun i
  let q := pRun (j+1)
  obtain ⟨hCD,hCH,hCP⟩ := hActive i hi
  have hdDone : (childStep c).done = true := by rw [← cStep i,hiEnd]; exact hdEnd
  have hFetch : child[c.machine.pc]? = some (child[c.machine.pc]'hCP) := List.getElem?_eq_getElem hCP
  have hCY : child[c.machine.pc]? = some .yield := by
    by_contra! hbad
    have hny : child[c.machine.pc] ≠ .yield := fun heq => hbad (hFetch.trans (congrArg some heq))
    have hs := onlineStep_nonYield_done child (n*K) m 0 T (ε/2) U false C ω c hFetch hny
    change (childStep c).done = c.done at hs
    rw [hdDone,hCD] at hs
    contradiction
  have ph : p.machine.halted = false :=
    (congrArg VehicleRoutingSurvey.Routing.ArithmeticState.halted h.ready.project).trans hCH
  have pf : P[p.machine.pc]? = some .yield := by
    rw [h.pc]
    exact weightedReduction_yield_fetch r child hCY
  have hTerminate : ¬(p.outputs.length+1 < T+1 ∧ ∃ H,
      deliver n m r false p.G (S (preYieldHistory p)) = some H ∧ PolynomialWeightRange r n H) := by
    intro hLive
    obtain ⟨hHorizon,H,hDeliver,hAdmiss⟩ := hLive
    obtain ⟨cost,_,_,hs⟩ := weightedReduction_live_yield r n m T child ε hp he₁ G S ω j c H
      h.ready h.pc h.live hCD hCH hCY h.transcript h.outputs.count.symm h.draws h.graph hHorizon hDeliver hAdmiss
    exact Bool.noConfusion (hs.2.2.2.1.symm.trans hdDone)
  obtain ⟨qDone,_,qWork,qOut,dOut⟩ := weightedReduction_final_yield r n m T child ε hp he₁ G S ω j c
    h.live ph pf hCD hCH hCY h.transcript h.outputs.count.symm h.draws h.graph hTerminate
  change (childStep c).outputs = _ at dOut
  rw [← cStep i,hiEnd] at dOut
  have dWork : (cRun last').work = c.work+1 := by
    have hw := interaction_work_of_active child (n*K) m 0 T (ε/2) U false C ω last'
      (fun k hk => ⟨(hActive k hk).1,(hActive k hk).2.1⟩)
    have hw' := interaction_work_of_active child (n*K) m 0 T (ε/2) U false C ω i
      (fun k hk => ⟨(hActive k (hk.trans hi)).1,(hActive k (hk.trans hi)).2.1⟩)
    rw [hw,show c.work = i from hw',hiEnd]
  have qBound : q.work ≤ p.work+Y := qWork.trans_le (Nat.add_le_add_left (by dsimp [Y]; omega) _)
  have hTrace := h.outputs.yieldStep qOut dOut qBound dWork h.graph (decodeYield i j hi h hCY) h.valid h.admissible
  cases hQOut : q.outputs with
  | nil =>
    have hNum := hTrace.count
    rw [hQOut,hOutEnd] at hNum
    simp at hNum
  | cons pFirst pRest =>
    have hpFront : q.outputs[0]? = some pFirst := by rw [hQOut]; rfl
    have hcFront : (cRun last').outputs[0]? = some cFirst := by rw [hOutEnd]; rfl
    have h35 : (35 : ℝ) ≤ A := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hStartR : (startup : ℝ) ≤ A*((n : ℝ)+m+1)*K := by
      have hR : (startup : ℝ) ≤ (100*(r+1 : ℝ))*((n : ℝ)+m+1)*K := by exact_mod_cast hInitBound
      exact hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity))
    have hParentInit : (pFirst.work : ℝ) ≤ A*((cFirst.work : ℝ)+((n : ℝ)+m+1)*K) := by
      have hR : (pFirst.work : ℝ) ≤ startup+35*(cFirst.work : ℝ) := by
        exact_mod_cast hTrace.firstBudget pFirst cFirst hpFront hcFront
      have hTerm := mul_le_mul_of_nonneg_right h35 (show 0 ≤ (cFirst.work : ℝ) by positivity)
      calc
        _ ≤ A*((n : ℝ)+m+1)*K+A*(cFirst.work : ℝ) := hR.trans (add_le_add hStartR hTerm)
        _ = _ := by ring
    have hYR : (Y : ℝ) ≤ A*K := by
      have hk : (1 : ℝ) ≤ K := by exact_mod_cast (runtimeClassCount_spec n r hp he₁).1
      have ha : (100 : ℝ) ≤ A := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
      calc
        (Y : ℝ) = 37+5*(K : ℝ) := by simp [Y]
        _ ≤ 42*(K : ℝ) := by linarith
        _ ≤ A*K := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine dense_success_of_lifted_trace r n m T P B A ε G S ω hB
      ((show 0 ≤ 100*(r+1 : ℝ) by positivity).trans hA) hp he₁ hn hm.le
      (j+1) pFirst cFirst pRest cRest qDone hQOut hChildInit hParentInit ?_ ?_
    · intro k frame hFrame
      obtain ⟨cFrame,hCFrame,hGraph,hOut,hValid,hBand,hTime⟩ := hTrace.frames k frame hFrame
      obtain ⟨hTimeNonneg,hTimeNat⟩ := hTime pFirst cFirst hpFront hcFront
      have hTimeR : (frame.work : ℝ)+35*(cFirst.work : ℝ) ≤
          pFirst.work+35*(cFrame.work : ℝ)+(Y : ℝ)*((k : ℝ)+1) := by exact_mod_cast hTimeNat
      have hd : 0 ≤ (cFrame.work : ℝ)-cFirst.work := sub_nonneg.mpr (Nat.cast_le.mpr hTimeNonneg)
      refine ⟨cFrame,by rwa [hOutEnd] at hCFrame,hGraph,hOut,hValid,hBand,?_⟩
      calc
        (frame.work : ℝ)-pFirst.work ≤ 35*((cFrame.work : ℝ)-cFirst.work)+(Y : ℝ)*((k : ℝ)+1) := by linarith
        _ ≤ A*((cFrame.work : ℝ)-cFirst.work)+(A*K)*((k : ℝ)+1) :=
          add_le_add (mul_le_mul_of_nonneg_right h35 hd)
            (mul_le_mul_of_nonneg_right hYR (by positivity))
        _ = A*((cFrame.work : ℝ)-cFirst.work+((k : ℝ)+1)*K) := by ring
    · intro k cFrame hcFrame
      apply hChildGood k cFrame
      rwa [hChildOut]

/-- Exact outer quantifiers of Theorem 5.2 after establishing the
execution of the exact-storage branch. -/
theorem weighted52_of_simulation
    (dense : ∀ (r : ℕ) (child : OnlineProgram) (B : ResourceBounds)
      (A : ℝ), PositiveBounds B → 100*(r+1 : ℝ) ≤ A →
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hp : 0 < ε) (he : ε < 1/2),
        0 < n → n < m → ValidGraph n G → G.length ≤ m → PolynomialWeightRange r n G →
        Measurable S →
        let he1 : ε ≤ 1 := by linarith
        let K := runtimeClassCount n r ε hp he1
        let U := liftedInput n (weightedClass r n ε hp he1) G
        let S' := liftedWeightedStrategy r n m T child ε hp he1 G S
        ∀ ω, SuccessfulOnInputs child B (n*K) m 0 T (ε/2) U false S' UnweightedInput ω →
          SuccessfulOnInputs (weightedReductionProgram r child) (weightedBounds B A (classFactor r))
            n m r T ε G false S (PolynomialWeightRange r n) ω) :
    bernsteinTheorem52 := by
  intro unweighted r h c hc
  obtain ⟨child,B,hB,childSpec⟩ := unweighted h c hc
  let A : ℝ := 100*(r+1 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < classFactor r := by dsimp [classFactor]; positivity
  refine ⟨weightedReductionProgram r child, weightedBounds B A (classFactor r),
    weightedBounds_pos B hB hA hD, ?_⟩
  intro n m T ε G S hp he hg hm _ hr hT hS
  by_cases hsmall : n = 0 ∨ m ≤ n
  · have hall : {ω | SuccessfulOnInputs (weightedReductionProgram r child)
        (weightedBounds B A (classFactor r)) n m r T ε G false S (PolynomialWeightRange r n) ω} =
        Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      obtain ⟨k, first, rest, hd, ho, hi, frames⟩ :=
        weighted_exact_trace r n m T child ε G S ω hsmall hg hm
      exact sparse_success_of_exact_trace r n m T child B A ε G S ω hB le_rfl hp he hsmall
        k first rest hd ho hi frames
    rw [hall, measure_univ]
    unfold successLowerBound
    apply ENNReal.ofReal_le_one.mpr
    exact sub_le_self _ (Real.rpow_nonneg (by positivity) _)
  · have he1 : ε ≤ 1 := by linarith
    let K := runtimeClassCount n r ε hp he1
    let bucket := weightedClass r n ε hp he1
    let U := liftedInput n bucket G
    let S' := liftedWeightedStrategy r n m T child ε hp he1 G S
    have hs' : Measurable S' := liftedWeightedStrategy_measurable r n m T child ε hp he1 G S hS
    have hsim := dense r child B A hB le_rfl n m T ε G S hp he
      (by omega) (by omega) hg hm hr hS
    have hK : 1 ≤ K := (runtimeClassCount_spec n r hp he1).1
    have horder : n ≤ n*K := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hK
    have ht' : T ≤ (n*K+m+2)^h := hT.trans (Nat.pow_le_pow_left (by omega) _)
    have hU : UnweightedInput U := by
      intro e he'
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp he'
      rfl
    exact (childSpec (n*K) m T (ε/2) U S' (by linarith) (by linarith)
      (liftedInput_valid bucket hg) (by simpa [U, liftedInput] using hm)
      (liftedInput_weightBound n bucket G) hU ht' hs').trans (measure_mono hsim)

theorem weightedReductionTheorem52 : bernsteinTheorem52 :=
  weighted52_of_simulation weightedReduction_dense_correct

end AdaptiveRefresh.Main.Reduction
end

open AdaptiveRefresh.Main.Reduction in
theorem solution : FullyDynamicUnweighted → FullyDynamicPolynomialWeightRange :=
  weightedReductionTheorem52
