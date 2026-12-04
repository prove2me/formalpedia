-- Prove2me | solution 1 for YoungConventions.Perturbed.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:18:56.834308+00:00
-- url     : https://prove2.me/submissions/911d508c-039b-4905-a247-f21ae31d1314

import Mathlib
import Definitions.hex_db.hex_83.Def_YoungConventions_Perturbed_FiniteChain
import Definitions.hex_77.hex_ad.Def_YoungConventions_Perturbed_InTree
import Definitions.hex_14.hex_ee.Def_YoungConventions_Perturbed_RegularPerturbation
import Definitions.hex_33.hex_49.Def_YoungConventions_Perturbed_StochasticPotential
import Theorems.hex_f6.hex_aa.Thm_YoungConventions_Perturbed_lemma_1
import Theorems.hex_ec.hex_c0.Thm_YoungConventions_Perturbed_lemma_2
import Theorems.hex_16.hex_03.Thm_YoungConventions_Perturbed_stationary_vanishes_off_recurrent

open Filter Topology Finset YoungConventions.Perturbed

theorem yc_t4_recClass_of_recurrent {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (x : X) (hx : IsRecurrentState A x) :
    commClass A x ∈ recurrentClasses A ∧ x ∈ commClass A x := by
  refine ⟨?_, ?_⟩
  · unfold recurrentClasses
    exact Finset.mem_image.2 ⟨x, by simpa using hx, rfl⟩
  · have hr : Reaches A x x := ⟨0, by simp⟩
    unfold commClass
    simp [hr]

theorem yc_t4_recClass_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (j : RecClass A) : ∃ y, y ∈ j.1 := by
  obtain ⟨C, hC⟩ := j
  unfold recurrentClasses at hC
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hC
  exact ⟨y, (yc_t4_recClass_of_recurrent A y (by simpa using hy)).2⟩

theorem solution {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (P0 : Matrix X X ℝ) (hP0 : P0 ∈ Matrix.rowStochastic ℝ X)
    (P : ℝ → Matrix X X ℝ) (a : ℝ) (hP : IsRegularPerturbation P0 P a)
    (μ : ℝ → X → ℝ) (hμ : ∀ ε ∈ Set.Ioc 0 a, IsStationaryDist (P ε) (μ ε)) :
    ∃ μ0 : X → ℝ,
      (∀ x, Tendsto (fun ε : ℝ => μ ε x) (𝓝[>] 0) (𝓝 (μ0 x))) ∧
      IsStationaryDist P0 μ0 ∧
      ∀ x, (0 < μ0 x ↔ ∃ j : RecClass P0, x ∈ j.1 ∧
        ∀ j' : RecClass P0, classPotential P0 P j ≤ classPotential P0 P j') := by
  obtain ⟨μ0, hlim, hst, hiff⟩ := lemma_1 P0 hP0 P a hP μ hμ
  -- a state with μ0 > 0 is recurrent, hence lies in its own recurrent class
  have hrec : ∀ z, 0 < μ0 z → ∃ j : RecClass P0, z ∈ j.1 := by
    intro z hz
    have hr : IsRecurrentState P0 z := by
      by_contra h
      have := stationary_vanishes_off_recurrent P0 hP0 μ0 hst z h
      linarith
    obtain ⟨h1, h2⟩ := yc_t4_recClass_of_recurrent P0 z hr
    exact ⟨⟨_, h1⟩, h2⟩
  refine ⟨μ0, hlim, hst, fun x => ⟨fun hx => ?_, fun ⟨j, hxj, hmin⟩ => ?_⟩⟩
  · obtain ⟨j, hxj⟩ := hrec x hx
    refine ⟨j, hxj, fun j' => ?_⟩
    obtain ⟨y, hy⟩ := yc_t4_recClass_nonempty P0 j'
    rw [← lemma_2 P0 hP0 P a hP j x hxj, ← lemma_2 P0 hP0 P a hP j' y hy]
    exact (hiff x).1 hx y
  · obtain ⟨z, -, hzmin⟩ := Finset.exists_min_image Finset.univ (statePotential P)
      Finset.univ_nonempty
    have hz : 0 < μ0 z := (hiff z).2 fun y => hzmin y (Finset.mem_univ y)
    obtain ⟨jz, hzj⟩ := hrec z hz
    refine (hiff x).2 fun y => ?_
    calc statePotential P x = classPotential P0 P j := lemma_2 P0 hP0 P a hP j x hxj
      _ ≤ classPotential P0 P jz := hmin jz
      _ = statePotential P z := (lemma_2 P0 hP0 P a hP jz z hzj).symm
      _ ≤ statePotential P y := hzmin y (Finset.mem_univ y)
