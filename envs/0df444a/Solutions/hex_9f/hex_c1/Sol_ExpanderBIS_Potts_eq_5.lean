-- Prove2me | solution 1 for ExpanderBIS.Potts.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:36:16.35779+00:00
-- url     : https://prove2.me/submissions/bf0fb422-9e4c-41eb-86a8-a0867adfe499

import Definitions.hex_ac.hex_bf.Def_ExpanderBIS_Potts_Setting

open Finset ExpanderBIS.Potts

namespace ExpanderBIS.Potts

/-- Splice a two-step excursion into a walk at a visited vertex. -/
private lemma exists_walk_insert_support {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v a b : V} (p : G.Walk v v)
    (ha : a ∈ p.support) (hab : G.Adj a b) :
    ∃ p' : G.Walk v v, p'.length = p.length + 2 ∧
      p'.support.toFinset = insert b p.support.toFinset := by
  obtain ⟨l, r, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp ha
  refine ⟨l.append (r.cons hab.symm |>.cons hab), ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
    omega
  · ext x
    simp only [List.mem_toFinset, Finset.mem_insert, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_cons, List.mem_cons]
    have hal : a ∈ l.support := l.end_mem_support
    grind

/-- A connected set of size `n + 1` is the support of a closed walk of length `2 * n`. -/
private lemma exists_walk_of_connected_set {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {s : Finset V} (hv : v ∈ s)
    (hs : (G.induce (s : Set V)).Connected) (n : ℕ) (hn : #s = n + 1) :
    ∃ p : G.Walk v v, p.length = 2 * n ∧ p.support.toFinset = s := by
  have grow (m : ℕ) (hm : m < #s) :
      ∃ p : G.Walk v v, p.length = 2 * m ∧ #p.support.toFinset = m + 1 ∧
        p.support.toFinset ⊆ s := by
    induction m with
    | zero => exact ⟨.nil, rfl, by simp, by simpa using hv⟩
    | succ m ih =>
      obtain ⟨p, hlen, hcard, hsub⟩ := ih (by omega)
      obtain ⟨w, hws, hwp⟩ := exists_mem_notMem_of_card_lt_card (show #p.support.toFinset < #s by omega)
      obtain ⟨path⟩ := hs ⟨v, hv⟩ ⟨w, hws⟩
      let visited : Set (s : Set V) := {x | x.val ∈ p.support.toFinset}
      have hvp : (⟨v, hv⟩ : (s : Set V)) ∈ visited := List.mem_toFinset.mpr p.start_mem_support
      obtain ⟨d, _, hdp, hdnew⟩ := path.exists_boundary_dart visited hvp hwp
      have hadj : G.Adj d.fst.val d.snd.val := d.adj
      obtain ⟨p', hp'len, hp'support⟩ :=
        exists_walk_insert_support p (List.mem_toFinset.mp hdp) hadj
      have hnew : d.snd.val ∉ p.support.toFinset := hdnew
      refine ⟨p', by omega, ?_, ?_⟩
      · rw [hp'support, card_insert_of_notMem hnew, hcard]
      · rw [hp'support, insert_subset_iff]
        exact ⟨d.snd.property, hsub⟩
  obtain ⟨p, hlen, hcard, hsub⟩ := grow n (by omega)
  exact ⟨p, hlen, eq_of_subset_of_card_le hsub (by omega)⟩

/-- There are at most `Δ ^ n` walks of length `n` between fixed endpoints. -/
private lemma card_walks_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (n : ℕ) (u v : V) : #(G.finsetWalkLength n u v) ≤ Δ ^ n := by
  induction n generalizing u with
  | zero =>
    by_cases h : u = v
    · subst u
      simp [SimpleGraph.finsetWalkLength]
    · simp [SimpleGraph.finsetWalkLength, h]
  | succ n ih =>
    rw [SimpleGraph.finsetWalkLength]
    refine card_biUnion_le.trans ?_
    simp only [card_map]
    calc
      (∑ w : G.neighborSet u, #(G.finsetWalkLength n w v)) ≤
          ∑ _w : G.neighborSet u, Δ ^ n := sum_le_sum (fun w _ => ih w)
      _ = G.degree u * Δ ^ n := by
        rw [sum_const_nat (fun _ _ => rfl)]
        change Fintype.card (G.neighborSet u) * Δ ^ n = _
        rw [G.card_neighborSet_eq_degree]
      _ ≤ Δ ^ (n + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (hdeg u)

/-- Walk supports cover every size slice of the polymers through `v`. -/
private lemma card_polymer_slice_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (v : V) (n : ℕ) :
    #(((polymers G).filter (fun γ => v ∈ γ)).filter (fun γ => #γ - 1 = n)) ≤
      Δ ^ (2 * n) := by
  let walks := G.finsetWalkLength (2 * n) v v
  let support (p : G.Walk v v) := p.support.toFinset
  refine (card_le_card (t := walks.image support) ?_).trans
    ((card_image_le (s := walks) (f := support)).trans (card_walks_le G Δ hdeg _ _ _))
  intro s hs
  obtain ⟨⟨hpoly, hv⟩, hindex⟩ := mem_filter.mp hs |>.imp_left mem_filter.mp
  have hconn : (G.induce (s : Set V)).Connected := by
    classical
    exact (mem_filter.mp (show s ∈ univ.filter _ from hpoly)).2.1
  have hcard : #s = n + 1 := by
    have := card_pos.mpr ⟨v, hv⟩
    omega
  obtain ⟨p, hlen, hsupport⟩ := exists_walk_of_connected_set hv hconn n hcard
  exact mem_image.mpr ⟨p, SimpleGraph.mem_finsetWalkLength_iff.mpr hlen, hsupport⟩

private lemma potts_base_le (α β : ℝ) (Δ q : ℕ)
    (hα : 0 < α) (hΔ : 3 ≤ Δ) (hq : 2 ≤ q)
    (hβ : (4 + 2 * Real.log ((q * Δ : ℕ) : ℝ)) / α ≤ β) :
    Real.exp (2 - α * β + Real.log (((q - 1 : ℕ) : ℝ))) ≤ 1 / (2 * (Δ : ℝ)^2) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hqsub : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have hlog : Real.log (((q - 1 : ℕ) : ℝ)) ≤ Real.log q :=
    Real.log_le_log hqsub (by exact_mod_cast (Nat.sub_le q 1))
  have htemp := (div_le_iff₀ hα).mp hβ
  rw [Nat.cast_mul, Real.log_mul hqpos.ne' hΔpos.ne', mul_comm β α] at htemp
  calc
    _ ≤ Real.exp (- Real.log q - (Real.log Δ + Real.log Δ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = 1 / ((q : ℝ) * (Δ : ℝ)^2) := by
      rw [sub_eq_add_neg, ← neg_add, Real.exp_neg, Real.exp_add, Real.exp_add,
        Real.exp_log hqpos, Real.exp_log hΔpos, ← pow_two, one_div]
    _ ≤ 1 / (2 * (Δ : ℝ)^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr

end ExpanderBIS.Potts

/-- Inequality (5) in Jenssen, Keevash and Perkins, §3.2. -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) (Δ q : ℕ)
    (hα : 0 < α) (hΔ : 3 ≤ Δ) (hq : 2 ≤ q)
    (hdeg : ∀ v, G.degree v ≤ Δ) (_hG : IsExpander G α)
    (hβ : (4 + 2 * Real.log ((q * Δ : ℕ) : ℝ)) / α ≤ β)
    (v : V) :
    (∑ γ ∈ (polymers G).filter (fun γ => v ∈ γ),
      Real.exp ((2 - α * β + Real.log (((q - 1 : ℕ) : ℝ))) * (#γ : ℝ))) ≤
      (1 : ℝ) / (Δ + 1) := by
  let P := (polymers G).filter (fun γ => v ∈ γ)
  let d : ℝ := Δ
  let x : ℝ := 1 / (2 * d ^ 2)
  have hd : 3 ≤ d := by
    dsimp [d]
    exact_mod_cast hΔ
  have hd0 : 0 < d := by linarith
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hbase := potts_base_le α β Δ q hα hΔ hq hβ
  have hmem (γ : Finset V) (hγ : γ ∈ P) : 0 < #γ :=
    card_pos.mpr ⟨v, (mem_filter.mp hγ).2⟩
  have hmaps (γ : Finset V) (hγ : γ ∈ P) : #γ - 1 ∈ range (Fintype.card V) := by
    have := card_le_univ γ
    have := hmem γ hγ
    exact mem_range.mpr (by omega)
  have hratio : d ^ 2 * x = 1 / 2 := by
    dsimp [x]
    field_simp
  calc
    _ ≤ ∑ γ ∈ P, x ^ #γ := by
      apply sum_le_sum
      intro γ _
      rw [mul_comm _ (#γ : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hbase _
    _ = ∑ n ∈ range (Fintype.card V), ∑ γ ∈ P.filter (fun γ => #γ - 1 = n), x ^ #γ :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ n ∈ range (Fintype.card V), x * (1 / 2 : ℝ) ^ n := by
      refine sum_le_sum fun n _ => ?_
      let slice := P.filter (fun γ => #γ - 1 = n)
      change (∑ γ ∈ slice, x ^ #γ) ≤ _
      have hc : (#slice : ℝ) ≤ d ^ (2 * n) := by
        dsimp only [d]
        exact_mod_cast (card_polymer_slice_le G Δ hdeg v n)
      calc
        _ = ∑ _γ ∈ slice, x ^ (n + 1) := by
          refine sum_congr rfl fun γ hγ => ?_
          obtain ⟨hP, hindex⟩ := mem_filter.mp hγ
          have := hmem γ hP
          rw [show #γ = n + 1 by omega]
        _ = (#slice : ℝ) * x ^ (n + 1) := by simp
        _ ≤ d ^ (2 * n) * x ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hx0 _)
        _ = x * (1 / 2 : ℝ) ^ n := by
          rw [pow_mul, pow_succ', ← hratio, mul_pow]
          ring
    _ = x * ∑ n ∈ range (Fintype.card V), (1 / 2 : ℝ) ^ n := by rw [mul_sum]
    _ ≤ x * 2 := by
      apply mul_le_mul_of_nonneg_left _ hx0
      have hgeom := geom_sum_mul_neg (1 / 2 : ℝ) (Fintype.card V)
      have htail : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card V := by positivity
      linarith
    _ = 1 / d ^ 2 := by
      dsimp [x]
      field_simp
    _ ≤ 1 / (d + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hd0)]
