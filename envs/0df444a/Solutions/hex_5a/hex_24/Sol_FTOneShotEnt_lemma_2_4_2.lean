-- Prove2me | solution 1 for FTOneShotEnt.lemma_2_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:14:14.540859+00:00
-- url     : https://prove2.me/submissions/9acc3407-5e23-44d0-9d10-f71fe5242010

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves

open MeasureTheory
open FTOneShotEnt

namespace A8LocalStoch

lemma mem_supp_iff {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (F : Fault D V)
    (w : Fin D × V) : w ∈ F.supp ↔ F w.1 w.2 ≠ Pauli.I := by
  simp [Fault.supp]

lemma pauliI_eq_zero : Pauli.I = (0 : Pauli) := rfl

end A8LocalStoch

open A8LocalStoch in
/-- Lemma 2.4.2 (arXiv:2604.05870v1, p. 17), properties of local stochastic Pauli noise on a
depth-`D` circuit on the qubits `V`, with wires `Fin D × V`: (i) noise whose support is contained
in that of local stochastic noise of strength `p` is local stochastic of strength `p`; (ii) local
stochastic noise composed with a permutation of the wires is local stochastic of the same strength;
(iii) the product of `r ≥ 1` possibly dependent local stochastic noises of strengths `p_i` is local
stochastic of strength `r · max_i p_i^{1/r}`. -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (D : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∀ (F F' : Ω → Fault D V) (p : ℝ), IsLocalStochastic μ F p → Measurable F' →
        (∀ ω, (F' ω).supp ⊆ (F ω).supp) → IsLocalStochastic μ F' p) ∧
    (∀ (F : Ω → Fault D V) (p : ℝ) (π : Equiv.Perm (Fin D × V)), IsLocalStochastic μ F p →
        IsLocalStochastic μ (fun ω t v => F ω (π (t, v)).1 (π (t, v)).2) p) ∧
    (∀ (r : ℕ) (hr : 0 < r) (F : Fin r → Ω → Fault D V) (p : Fin r → ℝ),
        (∀ i, 0 ≤ p i) → (∀ i, IsLocalStochastic μ (F i) (p i)) →
        IsLocalStochastic μ (fun ω t v => ∑ i, F i ω t v)
          (r * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i => p i ^ (1 / (r : ℝ)))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- (i) monotonicity in the support
    intro F F' p hF hF' hsub
    refine ⟨hF', fun W => ?_⟩
    calc μ {ω | W ⊆ (F' ω).supp} ≤ μ {ω | W ⊆ (F ω).supp} :=
          measure_mono (fun ω hω => Finset.Subset.trans hω (hsub ω))
      _ ≤ _ := hF.2 W
  · -- (ii) permutation of the wires
    intro F p π hF
    refine ⟨?_, fun W => ?_⟩
    · exact (measurable_of_countable
        (fun (f : Fault D V) (t : Fin D) (v : V) => f (π (t, v)).1 (π (t, v)).2)).comp hF.1
    · have hset : {ω | W ⊆ (Fault.supp (fun t v => F ω (π (t, v)).1 (π (t, v)).2))} =
          {ω | W.map π.toEmbedding ⊆ (F ω).supp} := by
        ext ω
        simp only [Set.mem_setOf_eq, Finset.subset_iff, Finset.mem_map, mem_supp_iff,
          Equiv.toEmbedding_apply]
        constructor
        · rintro h _ ⟨w, hw, rfl⟩
          exact h hw
        · intro h w hw
          exact h ⟨w, hw, rfl⟩
      rw [hset]
      calc μ {ω | W.map π.toEmbedding ⊆ (F ω).supp}
          ≤ ENNReal.ofReal (p ^ (W.map π.toEmbedding).card) := hF.2 _
        _ = ENNReal.ofReal (p ^ W.card) := by rw [Finset.card_map]
  · -- (iii) products of possibly dependent local stochastic noises
    intro r hr F p hp hF
    set q := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i => p i ^ (1 / (r : ℝ))
      with hq_def
    have hq_ge : ∀ i, p i ^ (1 / (r : ℝ)) ≤ q := fun i =>
      Finset.le_sup' (fun i => p i ^ (1 / (r : ℝ))) (Finset.mem_univ i)
    have hq0 : 0 ≤ q := le_trans (Real.rpow_nonneg (hp ⟨0, hr⟩) _) (hq_ge ⟨0, hr⟩)
    refine ⟨?_, fun W => ?_⟩
    · have hm : Measurable (fun ω => fun i => F i ω) := measurable_pi_lambda _ (fun i => (hF i).1)
      exact (measurable_of_countable
        (fun (f : Fin r → Fault D V) (t : Fin D) (v : V) => ∑ i, f i t v)).comp hm
    · -- cover the event by the events `A a`, one for each assignment of wires to factors
      let A : (W → Fin r) → Set Ω := fun a => {ω | ∀ w : W, F (a w) ω w.1.1 w.1.2 ≠ Pauli.I}
      have hcover : {ω | W ⊆ Fault.supp (fun t v => ∑ i, F i ω t v)} ⊆ ⋃ a, A a := by
        intro ω hω
        have hex : ∀ w : W, ∃ i, F i ω w.1.1 w.1.2 ≠ Pauli.I := by
          intro w
          have hw := (mem_supp_iff _ _).mp (hω w.2)
          rw [pauliI_eq_zero] at hw
          obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
          exact ⟨i, by rw [pauliI_eq_zero]; exact hi⟩
        choose a ha using hex
        exact Set.mem_iUnion.mpr ⟨a, ha⟩
      have hA : ∀ a, μ (A a) ≤ ENNReal.ofReal (q ^ W.card) := by
        intro a
        by_cases hq1 : 1 ≤ q
        · calc μ (A a) ≤ 1 := prob_le_one
            _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ ≤ ENNReal.ofReal (q ^ W.card) := ENNReal.ofReal_le_ofReal (one_le_pow₀ hq1)
        · push_neg at hq1
          -- a factor that receives the largest number of wires
          obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
            (fun j : Fin r => (Finset.univ.filter fun w : W => a w = j).card)
            ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          set Wi : Finset (Fin D × V) :=
            (Finset.univ.filter fun w : W => a w = i).map (Function.Embedding.subtype _) with hWi
          have hsub : A a ⊆ {ω | Wi ⊆ (F i ω).supp} := by
            intro ω hω x hx
            rw [hWi, Finset.mem_map] at hx
            obtain ⟨w, hw, rfl⟩ := hx
            rw [Finset.mem_filter] at hw
            rw [mem_supp_iff]
            have h := hω w
            rw [hw.2] at h
            exact h
          have hcard : W.card ≤ r * Wi.card := by
            have h1 : (Finset.univ : Finset W).card =
                ∑ j : Fin r, (Finset.univ.filter fun w : W => a w = j).card :=
              Finset.card_eq_sum_card_fiberwise (fun w _ => Finset.mem_univ (a w))
            have h2 : ∑ j : Fin r, (Finset.univ.filter fun w : W => a w = j).card ≤
                ∑ _j : Fin r, (Finset.univ.filter fun w : W => a w = i).card :=
              Finset.sum_le_sum (fun j hj => hi j hj)
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
            rw [Finset.card_univ, Fintype.card_coe] at h1
            rw [hWi, Finset.card_map]
            omega
          set s := p i ^ (1 / (r : ℝ)) with hs_def
          have hs0 : 0 ≤ s := Real.rpow_nonneg (hp i) _
          have hs1 : s ≤ 1 := ((hq_ge i).trans hq1.le)
          have hps : p i = s ^ r := by
            rw [hs_def, one_div, Real.rpow_inv_natCast_pow (hp i) hr.ne']
          have hbound : p i ^ Wi.card ≤ q ^ W.card := by
            rw [hps, ← pow_mul]
            calc s ^ (r * Wi.card) ≤ s ^ W.card := pow_le_pow_of_le_one hs0 hs1 hcard
              _ ≤ q ^ W.card := pow_le_pow_left₀ hs0 (hq_ge i) _
          calc μ (A a) ≤ μ {ω | Wi ⊆ (F i ω).supp} := measure_mono hsub
            _ ≤ ENNReal.ofReal (p i ^ Wi.card) := (hF i).2 Wi
            _ ≤ ENNReal.ofReal (q ^ W.card) := ENNReal.ofReal_le_ofReal hbound
      calc μ {ω | W ⊆ Fault.supp (fun t v => ∑ i, F i ω t v)} ≤ μ (⋃ a, A a) := measure_mono hcover
        _ ≤ ∑ a, μ (A a) := measure_iUnion_fintype_le μ A
        _ ≤ ∑ _a : W → Fin r, ENNReal.ofReal (q ^ W.card) := Finset.sum_le_sum (fun a _ => hA a)
        _ = ENNReal.ofReal (((r : ℝ) * q) ^ W.card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, nsmul_eq_mul, mul_pow,
            ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg r) _), ← Nat.cast_pow,
            ENNReal.ofReal_natCast]
