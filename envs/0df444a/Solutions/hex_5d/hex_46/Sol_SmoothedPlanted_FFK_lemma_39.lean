-- Prove2me | solution 1 for SmoothedPlanted.FFK.lemma_39
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T03:01:01.19915+00:00
-- url     : https://prove2.me/submissions/93b9fc9a-c86e-4d8f-91ab-d4163e4320da

import Definitions.hex_2d.hex_78.Def_SmoothedPlanted_FFK_Theta
import Definitions.hex_a6.hex_8c.Def_SmoothedPlanted_FFK_Incompatibility
import Definitions.hex_1c.hex_63.Def_SmoothedPlanted_FFK_Consistent

open scoped BigOperators
noncomputable section
open SmoothedPlanted.FFK



lemma allows_symm {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q) (i j : V) (a b : Fin q) :
    allows Y i j a b = allows Y j i b a := by
  unfold allows
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_pos h, dif_neg (not_lt.mpr h.le), dif_pos h]
  · simp
  · rw [dif_neg (not_lt.mpr h.le), dif_pos h, dif_pos h]

lemma allows_restrict {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n)) (s t : S) (h : s < t)
    (a b : Fin q) : allows (restrictCSP Y S) s t a b = allows Y s.val t.val a b := by
  unfold allows
  rw [dif_pos h, dif_pos (show s.val < t.val from h)]
  rfl

theorem c33_iff {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n))
    (σ : S → Fin q) (Δ : ℝ) :
    Consistent Y S σ Δ ↔
      (spannedEdges (incompatibility Y) (literalSet S σ) : ℝ) ≤ Δ := by
  classical
  unfold Consistent
  suffices hc : (violations Y S σ).card = spannedEdges (incompatibility Y) (literalSet S σ) by
    rw [hc]
  unfold violations spannedEdges literalSet
  have hadj : ∀ s t : S, s < t → ((incompatibility Y).Adj (s.val, σ s) (t.val, σ t) ↔
      allows (restrictCSP Y S) s t (σ s) (σ t) = false) := by
    intro s t hst
    have hne : s.val ≠ t.val := ne_of_lt (show s.val < t.val from hst)
    unfold incompatibility
    rw [SimpleGraph.fromRel_adj, allows_restrict Y S s t hst]
    constructor
    · rintro ⟨_, h | h⟩
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hne
        · exact h2
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hne
        · rw [allows_symm]; exact h2
    · intro h
      refine ⟨fun h' => hne (congrArg Prod.fst h'), Or.inl (Or.inr ⟨hne, h⟩)⟩
  refine Finset.card_bij (fun e _ => s((e.val.1.val, σ e.val.1), (e.val.2.val, σ e.val.2))) ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.mk_mem_sym2_iff]
    refine ⟨(hadj _ _ e.property).mpr he', ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨e.val.1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨e.val.2, Finset.mem_univ _, rfl⟩
  · intro e _ e' _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 : e.val.1 = e'.val.1 := Subtype.ext (congrArg Prod.fst h1)
      have a2 : e.val.2 = e'.val.2 := Subtype.ext (congrArg Prod.fst h2)
      exact Subtype.ext (Prod.ext a1 a2)
    · have a1 : e.val.1 = e'.val.2 := Subtype.ext (congrArg Prod.fst h1)
      have a2 : e.val.2 = e'.val.1 := Subtype.ext (congrArg Prod.fst h2)
      have := e.property; have := e'.property
      exfalso
      have : e.val.1 < e.val.1 := by
        calc e.val.1 < e.val.2 := e.property
          _ = e'.val.1 := a2
          _ < e'.val.2 := e'.property
          _ = e.val.1 := a1.symm
      exact lt_irrefl _ this
  · intro z hz
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hz
    obtain ⟨hzE, hzL⟩ := hz
    induction z using Sym2.ind with
    | h a b =>
      rw [Finset.mk_mem_sym2_iff] at hzL
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hzL.1
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hzL.2
      rw [SimpleGraph.mem_edgeSet] at hzE
      rcases lt_trichotomy s t with hst | rfl | hst
      · refine ⟨⟨(s, t), hst⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj s t hst).mp hzE⟩
      · exact absurd hzE (SimpleGraph.irrefl _)
      · refine ⟨⟨(t, s), hst⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj t s hst).mp hzE.symm⟩
        · exact Sym2.eq_swap

lemma sum_split_diag {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (v : V) :
    ∑ w, M v w = (∑ w, if v ≠ w then M v w else 0) + M v v := by
  have h : ∀ w, M v w = (if v ≠ w then M v w else 0) + (if v = w then M v w else 0) := by
    intro w; by_cases h : v = w <;> simp [h]
  conv_lhs => rw [Finset.sum_congr rfl (fun w _ => h w)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp

lemma mass_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (Δ : ℝ)
    (hk : 1 ≤ k) (M : Gram V) (hM : thetaFeasible G k Δ M) : mass M ≤ k := by
  classical
  obtain ⟨hP, h1, hdiag, hnn, hoff, -⟩ := hM
  set s := mass M with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg (fun v _ => hnn v v)
  let u : Option V → ℝ := fun o => match o with | none => -s | some _ => 1
  have hq := hP.dotProduct_mulVec_nonneg u
  have hsym : ∀ v, M (some v) none = M none (some v) := by
    intro v; have := hP.1.apply none (some v); simpa using this
  have hexp : star u ⬝ᵥ (Matrix.mulVec M u) = s^2 - 2*s*s + (s + ∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, star_trivial, u]
    have e1 : ∑ v, M none (some v) = s := by rw [hs, mass]; exact Finset.sum_congr rfl (fun v _ => hdiag v)
    have e2 : ∑ v : V, (M (some v) none * -s + ∑ w, M (some v) (some w) * 1) =
        -s*s + (s + ∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) := by
      rw [Finset.sum_add_distrib]
      simp only [hsym, mul_one]
      rw [← Finset.sum_mul, e1]
      have : ∑ v : V, ∑ w, M (some v) (some w) = ∑ v, ((∑ w, if v ≠ w then M (some v) (some w) else 0) + M (some v) (some v)) :=
        Finset.sum_congr rfl (fun v _ => sum_split_diag (fun a b => M (some a) (some b)) v)
      rw [this, Finset.sum_add_distrib, hs, mass]; ring
    simp only [mul_one, one_mul] at e2 ⊢
    rw [e2, h1]
    rw [e1]; ring
  rw [hexp] at hq
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma card_lit {n q : ℕ} (S : Finset (Fin n)) (σ : S → Fin q) : (literalSet S σ).card = S.card := by
  classical
  unfold literalSet
  rw [Finset.card_image_of_injective _ (fun s t h => Subtype.ext (congrArg Prod.fst h))]
  simp

lemma mem_lit {n q : ℕ} (S : Finset (Fin n)) (σ : S → Fin q) (x : Fin n × Fin q) :
    x ∈ literalSet S σ ↔ ∃ s : S, (s.val, σ s) = x := by
  classical
  unfold literalSet; simp

theorem solution {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n))
    (σ : S → Fin q) (k : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hk : 1 ≤ k)
    (hS : S.card = k) (hσ : Consistent Y S σ Δ) :
    theta (incompatibility Y) k Δ = (k : ℝ) := by
  classical
  set L := literalSet S σ with hL
  set G := incompatibility Y with hG
  have hsp : (spannedEdges G L : ℝ) ≤ Δ := (c33_iff Y S σ Δ).mp hσ
  have hcard : L.card = k := by rw [hL, card_lit, hS]
  let w : Option (Fin n × Fin q) → ℝ := fun o => Option.elim o 1 (fun x => if x ∈ L then 1 else 0)
  let M : Gram (Fin n × Fin q) := Matrix.vecMulVec w w
  have hMe : ∀ i j, M i j = w i * w j := fun i j => rfl
  have wsq : ∀ v, w (some v) * w (some v) = w (some v) := by
    intro v; simp only [w, Option.elim]; split_ifs <;> simp
  have wnn : ∀ o, 0 ≤ w o := by
    intro o; cases o with
    | none => simp [w]
    | some v => simp only [w, Option.elim]; split_ifs <;> simp
  have wsum : ∑ v, w (some v) = k := by
    simp only [w, Option.elim]; rw [Finset.sum_boole]; simp [hcard]
  have hmass : mass M = k := by
    unfold mass; simp only [hMe, wsq]; exact wsum
  -- graph restricted to L
  let G' : SimpleGraph (Fin n × Fin q) :=
    { Adj := fun v u => G.Adj v u ∧ v ∈ L ∧ u ∈ L
      symm := ⟨fun v u h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun v h => G.irrefl h.1⟩ }
  have hE : G'.edgeFinset = G.edgeFinset.filter (fun e => e ∈ L.sym2) := by
    ext e; induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
        Finset.mk_mem_sym2_iff]
      show (G.Adj a b ∧ a ∈ L ∧ b ∈ L) ↔ _
      tauto
  have hedge : (∑ v, ∑ u, if G.Adj v u then M (some v) (some u) else 0) = 2 * (spannedEdges G L : ℝ) := by
    have h1 : ∀ v, (∑ u, if G.Adj v u then M (some v) (some u) else 0) = (G'.degree v : ℝ) := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [hMe, w, Option.elim]
      show _ = if (G.Adj v u ∧ v ∈ L ∧ u ∈ L) then (1:ℝ) else 0
      by_cases ha : G.Adj v u <;> by_cases hv : v ∈ L <;> by_cases hu : u ∈ L <;> simp [ha, hv, hu]
    simp only [h1]
    rw [← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges, hE]
    unfold spannedEdges
    push_cast
    congr 2
  have hoff : (∑ v, ∑ u, if v ≠ u then M (some v) (some u) else 0) = (k:ℝ) * ((k:ℝ) - 1) := by
    have hall : ∑ v, ∑ u, M (some v) (some u) = (k:ℝ)^2 := by
      simp only [hMe]; rw [← Finset.sum_mul_sum, wsum]; ring
    have : ∑ v : Fin n × Fin q, ∑ u, M (some v) (some u) =
        ∑ v, ((∑ u, if v ≠ u then M (some v) (some u) else 0) + M (some v) (some v)) :=
      Finset.sum_congr rfl (fun v _ => sum_split_diag (fun a b => M (some a) (some b)) v)
    rw [this, Finset.sum_add_distrib] at hall
    have hd : ∑ v, M (some v) (some v) = k := hmass
    rw [hd] at hall; linarith
  have hfeas : liftedFeasible G k Δ M := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have := Matrix.posSemidef_vecMulVec_self_star w
      simpa using this
    · simp [hMe, w]
    · intro v; rw [hMe, hMe, wsq]; simp [w]
    · intro v u; rw [hMe]; exact mul_nonneg (wnn _) (wnn _)
    · rw [hoff]
    · convert (show (2 * (spannedEdges G L : ℝ)) / 2 ≤ Δ by linarith) using 2
    · intro i
      unfold variableMass
      simp only [hMe, wsq]
      simp only [w, Option.elim]
      rw [Finset.sum_boole]
      have : (Finset.univ.filter (fun a : Fin q => (i, a) ∈ L)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL, mem_lit] at ha hb
        obtain ⟨s, hs⟩ := ha; obtain ⟨t, ht⟩ := hb
        have : s = t := Subtype.ext ((congrArg Prod.fst hs).trans (congrArg Prod.fst ht).symm)
        subst this
        exact (congrArg Prod.snd hs).symm.trans (congrArg Prod.snd ht)
      exact_mod_cast this
  apply IsGreatest.csSup_eq
  refine ⟨⟨M, hfeas, hmass.symm⟩, ?_⟩
  rintro z ⟨N, hN, rfl⟩
  exact mass_le G k Δ hk N hN.1
