-- Prove2me | solution 1 for DecompCommonAgency.proposition_13
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:17.685999+00:00
-- url     : https://prove2.me/submissions/6e8bc77c-fe81-4bb3-ac49-3ecefbb47f99

import Mathlib
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem solution {ι : Type uι} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [(i : ι) → Nonempty (RivalProfile O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O)
    (hpbe : IsGeneralPBE G M σ) (hpure : IsPureAgentStrategy σ)
    (hcard : ∀ i, MenuCardLE M i) :
    ∃ φstar : (i : ι) → ExtendedMechanism T O i,
      (∀ i, extendedRange (φstar i) = (M i).carrier) ∧
      ∀ i, ExtendedICOnSupport G M σ i (φstar i) ∧
        GeneralPayoffIntegrable G σ M i ∧
        ∀ ψ : ExtendedMechanism T O i,
          ExtendedICOnSupport G M σ i ψ →
          GeneralPayoffIntegrable G σ
            (replaceMenu M i (extendedRangeMenu G.type_nonempty inferInstance ψ)) i →
          generalValue G σ
              (replaceMenu M i (extendedRangeMenu G.type_nonempty inferInstance ψ)) i ≤
            generalValue G σ M i := by
  classical
  obtain ⟨t₀⟩ := G.type_nonempty
  have self (o : OutcomeProfile ι O) : o ∈ (Measure.dirac o).support := by
    refine (Measure.mem_support_iff_forall _).2 ?_
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one
  have unique (o p : OutcomeProfile ι O) (hp : p ∈ (Measure.dirac o).support) : p = o := by
    let S : MenuProfile ι O := fun j => ⟨{o j}, singleton_nonempty _⟩
    obtain ⟨q, hq⟩ := hpure S t₀
    have h := (hpbe.1 S t₀).2.2
    rw [hq] at h
    have he : q = o := funext fun j => (h q (self q)).1 j
    subst q
    exact funext fun j => (h p hp).1 j
  choose a ha using hpure M
  have opt (t : T) : InMenuProfile M (a t) ∧
      ∀ p, InMenuProfile M p → G.agentUtility p t ≤ G.agentUtility (a t) t := by
    have h := (hpbe.1 M t).2.2
    rw [ha t] at h
    exact h _ (self _)
  have rep (i : ι) : ∃ φ : ExtendedMechanism T O i, extendedRange φ = (M i).carrier ∧
      ExtendedICOnSupport G M σ i φ := by
    let B := {x // x ∈ M i}
    let v (t : T) : B := ⟨a t i, (opt t).1 i⟩
    letI : Nonempty B := ⟨v t₀⟩
    have emb : Nonempty (B ↪ RivalProfile O i) := by
      apply Cardinal.lift_mk_le'.mp
      rw [Cardinal.lift_umax.{uO, uι}, Cardinal.lift_id'.{uO, uι}]
      exact hcard i
    obtain ⟨e⟩ := emb
    let proj (o : OutcomeProfile ι O) : RivalProfile O i := fun j => o j.1
    let perm (t : T) := Equiv.swap (proj (a t)) (e (v t))
    let φ : ExtendedMechanism T O i := fun t r => (Function.invFun e (perm t r)).val
    have mem (t : T) (r : RivalProfile O i) : φ t r ∈ M i :=
      (Function.invFun e (perm t r)).property
    refine ⟨φ, ?_, ?_⟩
    · ext b
      constructor
      · rintro ⟨t, r, rfl⟩
        exact mem t r
      · intro hb
        let y : B := ⟨b, hb⟩
        refine ⟨t₀, (perm t₀).symm (e y), ?_⟩
        unfold φ
        rw [Equiv.apply_symm_apply, Function.leftInverse_invFun e.injective]
    intro t s w r hr
    have hr' : r = proj (a t) := by
      have hpr : Measurable proj := measurable_pi_lambda _ fun j => measurable_pi_apply j.1
      rw [ha t, Measure.map_dirac' hpr] at hr
      let extR (z : RivalProfile O i) : OutcomeProfile ι O :=
        fun j => if hj : j ≠ i then z ⟨j, hj⟩ else a t j
      have hcont : Continuous extR := by
        apply continuous_pi
        intro j
        by_cases hj : j = i
        · simp [extR, hj, continuous_const]
        · simpa [extR, hj] using (continuous_apply (⟨j, hj⟩ : {j // j ≠ i}) :
            Continuous (fun z : RivalProfile O i => z ⟨j, hj⟩))
      have hmeas : Measurable extR := by
        apply measurable_pi_lambda
        intro j
        by_cases hj : j = i
        · simp [extR, hj, measurable_const]
        · simpa [extR, hj] using (measurable_pi_apply (⟨j, hj⟩ : {j // j ≠ i}) :
            Measurable (fun z : RivalProfile O i => z ⟨j, hj⟩))
      have hs : extR r ∈ ((Measure.dirac (proj (a t))).map extR).support := by
        refine (Measure.mem_support_iff_forall _).2 ?_
        intro U hU
        exact ((Measure.mem_support_iff_forall _).1 hr _ (hcont.continuousAt hU)).trans_le
          (Measure.le_map_apply hmeas.aemeasurable U)
      rw [Measure.map_dirac' hmeas] at hs
      have he := unique _ _ hs
      funext j
      simpa [extR, j.property] using congrFun he j.val
    have ht : φ t r = a t i := by
      unfold φ perm
      rw [hr', Equiv.swap_apply_left, Function.leftInverse_invFun e.injective]
    rw [ht]
    let N := replaceMenu M i (⟨{φ s w}, singleton_nonempty _⟩ : Menu (O i))
    obtain ⟨p, hp⟩ := (hpbe.1 N t).2.1
    obtain ⟨hin, hbest⟩ := (hpbe.1 N t).2.2 p hp
    have he : p i = φ s w := by
      have := hin i
      unfold N replaceMenu at this
      rw [Function.update_self] at this
      exact this
    have hmem : InMenuProfile M p := by
      intro j
      by_cases hj : j = i
      · subst j
        rw [he]
        exact mem _ _
      · simpa [N, replaceMenu, hj] using hin j
    refine ⟨G.agentUtility (a t) t, G.agentUtility p t,
      ⟨a t, ⟨rfl, fun j _ => (opt t).1 j⟩, rfl, ?_⟩,
      ⟨p, ⟨he, fun j _ => hmem j⟩, rfl, ?_⟩, (opt t).2 p hmem⟩
    · intro q hq
      apply (opt t).2
      intro j
      by_cases hj : j = i
      · subst j
        rw [hq.1]
        exact (opt t).1 i
      · exact hq.2 j hj
    · intro q hq
      apply hbest
      intro j
      by_cases hj : j = i
      · subst j
        rw [hq.1, ← he]
        exact hin i
      · simpa [N, replaceMenu, hj] using hq.2 j hj
  choose φ hφ using rep
  exact ⟨φ, fun i => (hφ i).1, fun i => ⟨(hφ i).2, (hpbe.2 i (M i)).1,
    fun ψ _ _ => (hpbe.2 i (extendedRangeMenu G.type_nonempty inferInstance ψ)).2.2⟩⟩
