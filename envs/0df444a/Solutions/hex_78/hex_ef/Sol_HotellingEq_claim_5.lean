-- Prove2me | solution 1 for HotellingEq.claim_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:41.211893+00:00
-- url     : https://prove2.me/submissions/54805fd5-a291-48fa-be7d-477823758c43

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

open HotellingEq MeasureTheory

theorem solution (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) (s : ℝ) (hs : s ∈ S) (hsA : s ∉ barrierRight I.Pv S s) (x : ℝ)
    (hx : x ∈ I.Pc) (hsx : s < x) (hxr : (x : WithTop ℝ) < rightNbr S s)
    (hA : Disjoint (barrierRight I.Pv S s) (Set.Icc s x))
    (k : ℝ) (hk : k ∈ S) (hks : k ≠ s)
    (hkl : (k : WithBot ℝ) ≠ leftNbr S s) (y : ℝ) (hy : y ∈ I.Pc)
    (hyl : leftNbr S s < (y : WithBot ℝ)) (hyx : y < x) (hyS : y ∉ moveTo S s x)
    (hdev : utilSet I.μ (moveTo S s x) k < utilSet I.μ (insert y ((moveTo S s x).erase k)) y) :
    ∀ b ∈ reflBot I.Pv (leftNbr S s), ∀ z ∈ {q : ℝ | q ∈ reflSet I.Pv s ∧ y ≤ q ∧ q ≤ y + (x - s)}, ¬ (y ≤ b ∧ b ≤ z) := by
  intro b hb z hz h
  obtain ⟨⟨q, hq, ez⟩, hyz, hzx⟩ := hz
  obtain ⟨hyb, hbz⟩ := h
  unfold fr at ez
  have hqs : (q : ℝ) < s := by
    by_contra! he
    exact Set.disjoint_left.mp hA (show (q : ℝ) ∈ barrierRight I.Pv S s from
      Or.inr ⟨q, hq, rfl⟩) ⟨he, by linarith⟩
  cases hl : leftNbr S s using WithBot.recBotCoe with
  | bot => rw [hl] at hb; exact (show b ∈ (∅ : Set ℝ) from hb)
  | coe l =>
    rw [hl] at hb hyl
    change b ∈ reflSet I.Pv l at hb
    obtain ⟨p, hp, eb⟩ := hb
    have hly := WithBot.coe_lt_coe.mp hyl
    unfold fr at eb
    refine (Set.disjoint_left.mp hA) (a := fr (fr l p) q) ?_ ?_
    · left; left; right
      rw [hl]
      change _ ∈ refl2Finset I.Pv l
      apply Finset.mem_image.mpr
      refine ⟨(p,q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩, Or.inl ?_⟩, rfl⟩
      change l < (p : ℝ) ∧ fr l p < (q : ℝ)
      unfold fr; constructor <;> linarith
    · unfold fr; constructor <;> linarith
