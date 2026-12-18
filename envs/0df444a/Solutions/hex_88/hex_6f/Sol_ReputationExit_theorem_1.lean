-- Prove2me | solution 1 for ReputationExit.theorem_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:26:15.317543+00:00
-- url     : https://prove2.me/submissions/0ef1aeb2-b514-4280-86da-caa43618569a

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

open Filter Set Topology ReputationExit



theorem solution : ¬ (∀ {n : ℕ} {A : Fin n → Type} {Y : Type} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar) (hconn : G.ConnectedNash cstar),
    (G.toEnv.StrictIC 1 cstar → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (G.toEnv.markovPayoffs cstar 1 p).Nonempty ∧
      (∀ σ μ, G.toEnv.IsMarkovPerfect cstar 1 p σ μ →
        ∀ h, 0 < G.toEnv.histProb σ.long σ.short h → σ.long h = PMF.pure cstar) ∧
      G.toEnv.lowerMarkov cstar 1 p = G.toEnv.lowerStackelberg 1) ∧
    (G.Monotone → G.NashZeroSingleValued → ¬ G.toEnv.WeakIC 1 cstar →
      ∃ ε > 0, ∃ᶠ p in 𝓝[<] (1 : ℝ),
        G.toEnv.markovPayoffs cstar 1 p = ∅ ∨
          ε ≤ |G.toEnv.lowerMarkov cstar 1 p - G.toEnv.lowerStackelberg 1|)) := by
  intro h
  -- one short-run player with an empty action space
  let _ : MeasurableSpace PEmpty.{1} := borel _
  have _ : BorelSpace PEmpty.{1} := ⟨rfl⟩
  let A : Fin 1 → Type := fun _ => PEmpty.{1}
  let G : StageGame 1 A PUnit.{1} :=
    { C := {0}, zero_mem := rfl, u := fun _ _ _ => 0, v := fun _ _ => 0, f := fun _ _ => 1 / 2,
      ρ := fun _ _ _ => 1 }
  have hE : IsEmpty (MixedProfile A) := by
    constructor
    intro α
    have h1 := (α 0).2.measure_univ
    have : (Set.univ : Set (A 0)) = ∅ := Set.univ_eq_empty_iff.mpr (by
      change IsEmpty PEmpty; infer_instance)
    rw [this] at h1
    simp at h1
  have hA : ∀ a : (∀ i, A i), False := fun a => (a 0).elim
  have hG : G.Standing := by
    refine ⟨⟨Set.countable_singleton _, fun i => continuous_const, ⟨0, fun i a => (hA a).elim⟩,
      continuous_const, ⟨0, fun a => (hA a).elim⟩, fun a => (hA a).elim, fun a => (hA a).elim,
      fun c _ y => measurable_const⟩, fun a => (hA a).elim, ⟨1 / 2, by norm_num, continuous_const,
      fun a => (hA a).elim⟩⟩
  have hA1 : G.Assumption1 := fun a => (hA a).elim
  let cstar : G.toEnv.C := ⟨0, rfl⟩
  have hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar := by
    intro d
    simp [Env.lowerResp, Set.eq_empty_of_isEmpty]
  have hconn : G.ConnectedNash cstar := by
    intro β _
    rw [Set.eq_empty_of_isEmpty (G.toEnv.resp (G.toEnv.binary β cstar))]
    exact isPreconnected_empty
  have hIC : G.toEnv.StrictIC 1 cstar := fun β _ r _ => (hE.false r).elim
  obtain ⟨x, σ, μ, hσ, _⟩ := ((h G hG hA1 cstar hcstar hconn).1 hIC (1 / 2) ⟨by norm_num, by norm_num⟩).1
  exact hE.false (σ.short [])
