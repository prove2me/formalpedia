-- Prove2me | solution 1 for IncApproxVC.Oblivious.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:50.218196+00:00
-- url     : https://prove2.me/submissions/0e446071-9196-4d63-bcdc-3d0564766c6a

import Definitions.hex_e1.hex_55.Def_IncApproxVC_Oblivious_Digraph
import Definitions.hex_eb.hex_a8.Def_IncApproxVC_Oblivious_Cuts
import Definitions.hex_b0.hex_89.Def_IncApproxVC_Oblivious_Flow
import Definitions.hex_f2.hex_b2.Def_IncApproxVC_Oblivious_VertexConnectivity

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.L51

open IncApproxVC.Oblivious

theorem vol_univ {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.Loopless) :
    G.vol Finset.univ = G.numEdges := by
  unfold Digraph.vol Digraph.numEdges
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Digraph.outDeg Digraph.outBoundary Digraph.edgesBetween
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_compl]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun h3 => hG e h1 (h2.trans h3.symm)⟩

end IncApproxVC.Oblivious.Dev.L51

namespace IncApproxVC.Oblivious

end IncApproxVC.Oblivious
end

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.L66

open IncApproxVC.Oblivious

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem outDeg_le (G : Digraph V) (v : V) : G.outDeg v ≤ Fintype.card V - 1 := by
  unfold Digraph.outDeg Digraph.outBoundary Digraph.edgesBetween
  have : (G.edges.filter fun e => e.1 ∈ ({v} : Finset V) ∧ e.2 ∈ ({v} : Finset V)ᶜ).card ≤
      (Finset.univ.erase v).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro e he
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_singleton, Finset.mem_compl] at he
      simp [he.2.2]
    · intro a ha b hb h
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_singleton] at ha hb
      exact Prod.ext (ha.2.1.trans hb.2.1.symm) h
  simpa [Finset.card_erase_of_mem] using this

end IncApproxVC.Oblivious.Dev.L66

namespace IncApproxVC.Oblivious

open Dev.L66 Dev.L51 in
theorem chk_lemma_6_6 {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.Loopless)
    (δ : ℝ) (hδ : 1 ≤ δ) (hdeg : ∀ v, δ ≤ (G.outDeg v : ℝ)) (L S R : Finset V)
    (hpart : Digraph.IsPartition3 L S R) (hL : L.Nonempty) (hLR : G.edgesBetween L R = ∅)
    (hk : 0 < S.card)
    (hν : (G.vol L : ℝ) ≤ ((Fintype.card V : ℝ) - S.card) /
      ((Fintype.card V : ℝ) * (1 + (S.card : ℝ) / δ)) * (G.numEdges : ℝ)) :
    R.Nonempty ∧ G.IsSeparationTriple L S R := by
  suffices hR : R.Nonempty from ⟨hR, hpart, hL, hR, hLR⟩
  by_contra hR
  rw [Finset.not_nonempty_iff_eq_empty] at hR
  subst hR
  obtain ⟨hu, hLS, -, -⟩ := hpart
  simp only [Finset.union_empty] at hu
  have hm : (G.numEdges : ℝ) = (G.vol L : ℝ) + (G.vol S : ℝ) := by
    rw [← vol_univ G hG, ← hu, Digraph.vol, Digraph.vol, Digraph.vol, Finset.sum_union hLS]
    push_cast; rfl
  have hn : (Fintype.card V : ℝ) = L.card + S.card := by
    have := Finset.card_union_of_disjoint hLS
    rw [hu, Finset.card_univ] at this
    exact_mod_cast this
  have hvS : (G.vol S : ℝ) ≤ S.card * ((Fintype.card V : ℝ) - 1) := by
    have := Finset.sum_le_card_nsmul S (fun v => G.outDeg v) (Fintype.card V - 1)
      (fun v _ => outDeg_le G v)
    have h1 : (1 : ℕ) ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨hL.choose⟩
    have h2 : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub h1]; simp
    have h3 : (G.vol S : ℝ) ≤ ((S.card • (Fintype.card V - 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [nsmul_eq_mul, Nat.cast_mul, h2] at h3
    simpa using h3
  have hV : (δ : ℝ) * L.card ≤ (G.vol L : ℝ) := by
    have := Finset.card_nsmul_le_sum L (fun v => (G.outDeg v : ℝ)) δ (fun v _ => hdeg v)
    have h2 : (G.vol L : ℝ) = ∑ v ∈ L, (G.outDeg v : ℝ) := by simp [Digraph.vol]
    rw [h2]; simpa [mul_comm] using this
  have hl : (1 : ℝ) ≤ L.card := by exact_mod_cast Finset.card_pos.2 hL
  have hkr : (1 : ℝ) ≤ S.card := by exact_mod_cast hk
  have hδ0 : (0 : ℝ) < δ := by linarith
  set l : ℝ := (L.card : ℝ)
  set k : ℝ := (S.card : ℝ)
  set D : ℝ := (G.vol L : ℝ)
  set vs : ℝ := (G.vol S : ℝ)
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by rw [hn]; linarith
  rw [hm, hn] at hν
  have hden : (0 : ℝ) < (l + k) * (1 + k / δ) := by positivity
  have hnk : l + k - k = l := by ring
  rw [hnk, div_mul_eq_mul_div, le_div_iff₀ hden] at hν
  have e1 : D * ((l + k) * (1 + k / δ)) * δ = D * (l + k) * (δ + k) := by field_simp
  have h1 : D * (l + k) * (δ + k) ≤ l * (D + vs) * δ := by
    have := mul_le_mul_of_nonneg_right hν hδ0.le
    calc D * (l + k) * (δ + k) = D * ((l + k) * (1 + k / δ)) * δ := e1.symm
      _ ≤ l * (D + vs) * δ := this
  rw [hn] at hvS
  have ha : δ * l * (k * (δ + (l + k))) ≤ D * (k * (δ + (l + k))) :=
    mul_le_mul_of_nonneg_right hV (by positivity)
  have hb : δ * l * vs ≤ δ * l * (k * ((l + k) - 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hc : δ * l * (k * ((l + k) - 1)) < δ * l * (k * (δ + (l + k))) := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith
  nlinarith

end IncApproxVC.Oblivious
end

theorem solution : type_of% @IncApproxVC.Oblivious.chk_lemma_6_6 := @IncApproxVC.Oblivious.chk_lemma_6_6
