-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.atomic_protocol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:07:05.283826+00:00
-- url     : https://prove2.me/submissions/1aca472d-d021-40f5-97fe-9e3b8387e883

import Definitions.hex_b5.hex_e9.Def_PauliMixedness_Randomized_Protocol
import Definitions.hex_59.hex_ab.Def_PauliMixedness_Randomized_KrawtCheck

open PauliMixedness.Randomized

namespace PMAux.PCa

lemma sum_mass {Ω : Type*} [Fintype Ω] (p : PMF Ω) : ∑ x, mass p x = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x)]
  have := p.tsum_coe
  rw [tsum_fintype] at this
  rw [this]; simp

lemma sum_map_mass {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) (p : PMF α)
    (G : β → ℝ) : ∑ b, mass (p.map f) b * G b = ∑ a, mass p a * G (f a) := by
  have hm : ∀ b, mass (p.map f) b = ∑ a, if b = f a then mass p a else 0 := by
    intro b
    unfold mass
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [p.apply_ne_top])]
    apply Finset.sum_congr rfl; intro a _
    split_ifs <;> simp
  simp_rw [hm, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  simp

variable (N k : ℕ) (Δ β δ : ℝ)

/-- index equivalence for the sample array. -/
noncomputable def idx : Fin (krawtSamples N k Δ β δ) ≃
    Fin (krawtRepetitions δ) × (Fin (krawtBatchSize N k Δ β) ⊕ Fin (krawtBatchSize N k Δ β)) :=
  (finCongr (by unfold krawtSamples; ring)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) ((finCongr (two_mul _)).trans finSumFinEquiv.symm))))

noncomputable def reshape : (Fin (krawtSamples N k Δ β δ) → Cube N) ≃ KrawtData N k Δ β δ :=
  ((idx N k Δ β δ).arrowCongr (Equiv.refl (Cube N))).trans
    ((Equiv.curry _ _ _).trans
      (Equiv.arrowCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _)))

lemma reshape_fst (x : Fin (krawtSamples N k Δ β δ) → Cube N) (r a) :
    (reshape N k Δ β δ x r).1 a = x ((idx N k Δ β δ).symm (r, Sum.inl a)) := rfl

lemma reshape_snd (x : Fin (krawtSamples N k Δ β δ) → Cube N) (r a) :
    (reshape N k Δ β δ x r).2 a = x ((idx N k Δ β δ).symm (r, Sum.inr a)) := rfl

lemma prod_reshape (w : Cube N → ℝ) (x : Fin (krawtSamples N k Δ β δ) → Cube N) :
    ∏ j, w (x j) = ∏ r, (∏ a, w ((reshape N k Δ β δ x r).1 a)) *
      (∏ b, w ((reshape N k Δ β δ x r).2 b)) := by
  rw [← Fintype.prod_equiv (idx N k Δ β δ).symm (fun i => w (x ((idx N k Δ β δ).symm i)))
    (fun j => w (x j)) (fun _ => rfl)]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro r _
  rw [Fintype.prod_sum_type]
  rfl

lemma decision_mem (z : KrawtData N k Δ β δ) :
    0 ≤ krawtDecision N k Δ β δ z ∧ krawtDecision N k Δ β δ z ≤ 1 := by
  unfold krawtDecision
  split_ifs <;> norm_num

lemma sum_reshape (p : PMF (Cube N)) :
    ∑ x : Fin (krawtSamples N k Δ β δ) → Cube N, (∏ j, mass p (x j)) *
      krawtDecision N k Δ β δ (reshape N k Δ β δ x) = krawtYesProbability p k Δ β δ := by
  unfold krawtYesProbability
  apply Fintype.sum_equiv (reshape N k Δ β δ)
  intro x
  rw [prod_reshape N k Δ β δ (fun y => mass p y) x]

lemma sum_prod_one {n : ℕ} (p : PMF (Cube N)) :
    ∑ x : Fin n → Cube N, ∏ j, mass p (x j) = 1 := by
  rw [← Fintype.prod_sum (fun _ y => mass p y)]
  simp [sum_mass]

end PMAux.PCa

open PMAux.PCa in
theorem solution (N k : ℕ) (Δ β δ : ℝ) :
    ∃ U : PauliProtocol N (krawtSamples N k Δ β δ), ∀ ρ : Operator N,
      ∀ p : Setting N → PMF (Cube N), (∀ P x, mass (p P) x = outcomeMass ρ P x) →
        acceptProbability U ρ =
          1 - ((3 : ℝ)^N)⁻¹ * ∑ P : Setting N, krawtYesProbability (p P) k Δ β δ := by
  classical
  let U : PauliProtocol N (krawtSamples N k Δ β δ) :=
    { scheduleLaw := PMF.map (fun P : Setting N => fun _ => P) (PMF.uniformOfFintype (Setting N))
      accept := fun _ x => ⟨1 - krawtDecision N k Δ β δ (reshape N k Δ β δ x),
        by linarith [(decision_mem N k Δ β δ (reshape N k Δ β δ x)).2],
        by linarith [(decision_mem N k Δ β δ (reshape N k Δ β δ x)).1]⟩ }
  refine ⟨U, ?_⟩
  intro ρ p hp
  unfold acceptProbability
  rw [sum_map_mass]
  have hu : ∀ P : Setting N, mass (PMF.uniformOfFintype (Setting N)) P = ((3 : ℝ)^N)⁻¹ := by
    intro P
    simp [mass, PMF.uniformOfFintype_apply, Setting]
  have hin : ∀ P : Setting N, ∑ x : Fin (krawtSamples N k Δ β δ) → Cube N,
      (∏ j, outcomeMass ρ P (x j)) *
        ((⟨1 - krawtDecision N k Δ β δ (reshape N k Δ β δ x), by
          linarith [(decision_mem N k Δ β δ (reshape N k Δ β δ x)).2],
        by linarith [(decision_mem N k Δ β δ (reshape N k Δ β δ x)).1]⟩ : Set.Icc (0:ℝ) 1) : ℝ) =
      1 - krawtYesProbability (p P) k Δ β δ := by
    intro P
    simp_rw [← hp P]
    have e1 := sum_prod_one N (n := krawtSamples N k Δ β δ) (p P)
    rw [← sum_reshape N k Δ β δ (p P)]
    calc _ = ∑ x : Fin (krawtSamples N k Δ β δ) → Cube N, ((∏ j, mass (p P) (x j)) -
          (∏ j, mass (p P) (x j)) * krawtDecision N k Δ β δ (reshape N k Δ β δ x)) := by
          apply Finset.sum_congr rfl; intro x _
          show _ * (1 - _) = _
          ring
      _ = _ := by rw [Finset.sum_sub_distrib, e1]
  simp_rw [hu]
  have : ∀ P : Setting N, ((3 : ℝ)^N)⁻¹ * ∑ x : Fin (krawtSamples N k Δ β δ) → Cube N,
      (∏ j, outcomeMass ρ ((fun P : Setting N => fun _ : Fin (krawtSamples N k Δ β δ) => P) P j) (x j)) *
        ((U.accept ((fun P : Setting N => fun _ => P) P) x : ℝ)) =
      ((3 : ℝ)^N)⁻¹ * (1 - krawtYesProbability (p P) k Δ β δ) := by
    intro P; rw [← hin P]
  rw [Finset.sum_congr rfl (fun P _ => this P), ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Setting, mul_sub]
