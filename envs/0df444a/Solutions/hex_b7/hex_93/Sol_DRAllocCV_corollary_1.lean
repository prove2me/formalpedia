-- Prove2me | solution 1 for DRAllocCV.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:55:08.987779+00:00
-- url     : https://prove2.me/submissions/a2618383-731c-4bc7-886b-e60df0fb8c2b

import Mathlib
import Definitions.hex_a8.hex_49.Def_DRAllocCV_WeaklyParetoDominates
import Definitions.hex_f8.hex_b8.Def_DRAllocCV_IsOptimal
import Definitions.hex_06.hex_03.Def_DRAllocCV_SolvesScenarioProblem
import Definitions.hex_4c.hex_c0.Def_DRAllocCV_typeSpace

open MeasureTheory DRAllocCV

private theorem integrablePayoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {tlo thi c : ι → ℝ} (htlo : ∀ i, 0 ≤ tlo i) (hc : ∀ i, 0 < c i)
    {p q : ι → (ι → ℝ) → ℝ} (hfeas : Feasible tlo thi p q)
    {P : Measure (ι → ℝ)} [IsFiniteMeasure P] (hP : P (typeSpace tlo thi)ᶜ = 0) :
    Integrable (payoff c p q) P := by
  unfold payoff
  refine integrable_finsetSum Finset.univ fun i _ => ?_
  have hp := (hfeas.1 i).1
  have hq := (hfeas.1 i).2
  have hmeas : Measurable (fun t => p i t * t i - q i t * c i) :=
    (hp.mul (measurable_pi_apply i)).sub (hq.mul_const (c i))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (thi i + c i) ?_
  filter_upwards [mem_ae_iff.mpr hP] with t ht
  have htcoord := Set.mem_pi.mp ht i (Set.mem_univ i)
  have ht0 : 0 ≤ t i := (htlo i).trans htcoord.1
  obtain ⟨hp0, hp1, hq0, hq1⟩ := hfeas.2.1 t ht i
  calc
    ‖p i t * t i - q i t * c i‖ ≤ ‖p i t * t i‖ + ‖q i t * c i‖ := norm_sub_le _ _
    _ = p i t * t i + q i t * c i := by
      rw [Real.norm_of_nonneg (mul_nonneg hp0 ht0), Real.norm_of_nonneg (mul_nonneg hq0 (hc i).le)]
    _ ≤ thi i + c i := add_le_add
      ((mul_le_of_le_one_left ht0 hp1).trans htcoord.2) (mul_le_of_le_one_left (hc i).le hq1)

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (_hI : 2 ≤ Fintype.card ι)
    (tlo thi c : ι → ℝ) (htlo : ∀ i, 0 ≤ tlo i) (_htt : ∀ i, tlo i < thi i) (hc : ∀ i, 0 < c i)
    (Pset : Set (Measure (ι → ℝ)))
    (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P ∧ P (typeSpace tlo thi)ᶜ = 0)
    (pstar qstar : ι → (ι → ℝ) → ℝ) (_hopt : IsOptimal tlo thi Pset c pstar qstar)
    {m : ℕ} (S : Fin m → Set (ι → ℝ)) (_hdisj : Pairwise fun k l => Disjoint (S k) (S l))
    (hcover : ⋃ k, S k = typeSpace tlo thi)
    (hcond_i : ∀ k, ∀ t ∈ S k, ∃ P ∈ Pset, P (⋃ l, ⋃ (_ : l ≤ k), S l)ᶜ = 0 ∧ 0 < P {t})
    (hcond_ii : ∀ k, ∀ t ∈ S k, SolvesScenarioProblem tlo thi c S pstar qstar k t)
    (p q : ι → (ι → ℝ) → ℝ) (hdom : WeaklyParetoDominates tlo thi Pset c p q pstar qstar) :
    ∀ t ∈ typeSpace tlo thi, payoff c p q t = payoff c pstar qstar t := by
  obtain ⟨hfeas, hfeasStar, hdom⟩ := hdom
  have hcells : ∀ k, ∀ t ∈ S k, payoff c p q t = payoff c pstar qstar t := by
    intro k
    refine (wellFounded_lt (α := Fin m)).induction
      (C := fun l => ∀ t ∈ S l, payoff c p q t = payoff c pstar qstar t) k ?_
    intro k ih
    have hcell_le : ∀ t ∈ S k, payoff c p q t ≤ payoff c pstar qstar t :=
      fun t ht => (hcond_ii k t ht).2 p q hfeas ih
    intro t ht
    obtain ⟨P, hP, hprefix, hatom⟩ := hcond_i k t ht
    obtain ⟨hprob, hsupp⟩ := hPset P hP
    let : IsProbabilityMeasure P := hprob
    have hi := integrablePayoff htlo hc hfeas hsupp
    have hiStar := integrablePayoff htlo hc hfeasStar hsupp
    have hae_le : payoff c p q ≤ᵐ[P] payoff c pstar qstar := by
      filter_upwards [mem_ae_iff.mpr hprefix] with u hu
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hu
      obtain ⟨hle, hul⟩ := Set.mem_iUnion.mp hl
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact (ih l hlt u hul).le
      · exact hcell_le u hul
    have hExpect : expectedPayoff P c p q = expectedPayoff P c pstar qstar :=
      le_antisymm (integral_mono_ae hi hiStar hae_le) (hdom P hP)
    have hae_eq := (integral_eq_iff_of_ae_le hi hiStar hae_le).mp hExpect
    by_contra hne
    have hnull : P ({t} : Set (ι → ℝ)) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_eq)
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      exact hne
    exact hatom.ne' hnull
  intro t ht
  rw [← hcover] at ht
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
  exact hcells k t hk
