-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.fully_dynamic_with_polynomial_insertions
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T00:37:20.777412+00:00
-- url     : https://prove2.me/submissions/a227ccc9-60c8-43c0-af0f-8021e1aedd81

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification

set_option autoImplicit false
open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

/-- Restrict the adversary to valid delivered transitions within the band.
This is independent of the tape or the program that produces the history. -/
def PreservesPolynomialRange (r n m : ℕ) (S : Strategy) : Prop :=
  ∀ (G H : Graph) (hist : History), PolynomialWeightRange r n G →
    deliver n m r false G (S hist) = some H → PolynomialWeightRange r n H

private theorem interaction_preserves_polynomial_range
    (P : OnlineProgram) (r n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (hG : PolynomialWeightRange r n G)
    (hS : PreservesPolynomialRange r n m S) (i : ℕ) :
    PolynomialWeightRange r n (interaction P n m r T ε G false S ω i).G := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    let s := interaction P n m r T ε G false S ω i
    change PolynomialWeightRange r n (onlineStep P n m r T ε G false S ω s).G
    have hs : PolynomialWeightRange r n s.G := ih
    by_cases inactive : s.done = true ∨ s.machine.halted = true
    · simpa only [onlineStep, if_pos inactive] using hs
    · simp only [onlineStep, if_neg inactive]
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
          · rename_i H hd
            exact hS _ H _ hs hd

private theorem successful_of_poly_range
    (P : OnlineProgram) (B : ResourceBounds) (r n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (hG : PolynomialWeightRange r n G)
    (hS : PreservesPolynomialRange r n m S)
    (h : SuccessfulOnInputs P B n m r T ε G false S (PolynomialWeightRange r n) ω) :
    Successful P B n m r T ε G false S (SpectralApprox n ε) ω := by
  obtain ⟨k,hStopped,first,rest,hOutputs,hInit,hFrames⟩ := h
  refine ⟨k,hStopped.resolve_right (fun hBad =>
      hBad (interaction_preserves_polynomial_range P r n m T ε G S ω hG hS k)),
    first,rest,hOutputs,hInit,?_⟩
  intro j frame hj
  have hframe := hFrames j frame hj
  tauto

/-- On a run whose delivered updates preserve the weight band, the
polynomial-range machinery gives full success rather than prefix success. -/
private theorem fully_dynamic_with_preserved_weight_band
    (hPoly : FullyDynamicPolynomialWeightRange) (h r : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → WeightBound r n G →
        PolynomialWeightRange r n G → T ≤ (n + m + 2) ^ h → Measurable S →
        PreservesPolynomialRange r n m S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | Successful P B n m r T ε G false S (SpectralApprox n ε) ω} := by
  obtain ⟨P,B,hB,hs⟩ := hPoly r h c hc
  refine ⟨P,B,hB,?_⟩
  intro n m T ε G S hε hε₁ hG hm hWeight hRange hT hmS hS
  refine (hs n m T ε G S hε hε₁ hG hm hWeight hRange hT hmS).trans ?_
  exact measure_mono fun ω hω => successful_of_poly_range P B r n m T ε G S ω hRange hS hω

private theorem delivered_edit_shape {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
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

private theorem range_preserved_by_insertions (r n m : ℕ) (S : Strategy)
    (hInsert : ∀ (hist : History) (id u v : ℕ) (w : ℝ),
      S hist = ([0,id,u,v],[w]) →
      (((max 2 n : ℕ) : ℝ) ^ r)⁻¹ ≤ w ∧ w ≤ ((max 2 n : ℕ) : ℝ) ^ r) :
    PreservesPolynomialRange r n m S := by
  intro G H hist hG hd
  rcases delivered_edit_shape hd with ⟨e,he,rfl⟩ | ⟨id,_,_,rfl⟩
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hG f h
    · obtain rfl := List.mem_singleton.mp h
      exact hInsert hist f.id f.u f.v f.weight he
  · exact fun e he => hG e (List.mem_of_mem_filter he)

/-- The polynomial-range reduction gives full online success when each
insertion stays in the fixed weight interval. -/
theorem _root_.solution (hPoly : FullyDynamicPolynomialWeightRange) (h r : ℕ)
    (c : ℝ) (hc : 0 < c) :
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → WeightBound r n G →
        PolynomialWeightRange r n G → T ≤ (n + m + 2) ^ h → Measurable S →
        (∀ (hist : History) (id u v : ℕ) (w : ℝ),
          S hist = ([0,id,u,v],[w]) →
          (((max 2 n : ℕ) : ℝ) ^ r)⁻¹ ≤ w ∧ w ≤ ((max 2 n : ℕ) : ℝ) ^ r) →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | Successful P B n m r T ε G false S (SpectralApprox n ε) ω} := by
  obtain ⟨P,B,hB,hs⟩ := fully_dynamic_with_preserved_weight_band hPoly h r c hc
  refine ⟨P,B,hB,?_⟩
  intro n m T ε G S hε hε₁ hG hm hWeight hRange hT hmS hInsert
  exact hs n m T ε G S hε hε₁ hG hm hWeight hRange hT hmS
    (range_preserved_by_insertions r n m S hInsert)

end AdaptiveRefresh.Main.Reduction


