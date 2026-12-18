-- Prove2me | solution 1 for StationaryBipMatching.proposal_rule_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:53:21.967485+00:00
-- url     : https://prove2.me/submissions/7d3feb36-1119-4577-ad8a-8c981f1462eb

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory
open scoped ENNReal Classical

namespace StationaryBipMatching.ADMPS

variable {Ω : Type} [MeasurableSpace Ω]

/-- A state-valued map whose discrete part has measurable fibres and whose pivot value is measurable. -/
def Good (H : Ω → PSState) : Prop :=
  (∀ (C : Finset ℕ) (oi : Option ℕ),
    MeasurableSet {ω | (H ω).chosen = C ∧ (H ω).pivot.map Prod.fst = oi}) ∧
  Measurable (fun ω => ((H ω).pivot.map Prod.snd).getD 0)

def mkState (C : Finset ℕ) (oi : Option ℕ) (x : ℝ) : PSState := ⟨oi.map (fun i => (i, x)), C⟩

lemma eq_mk (s : PSState) :
    s = mkState s.chosen (s.pivot.map Prod.fst) ((s.pivot.map Prod.snd).getD 0) := by
  rcases s with ⟨piv, C⟩
  rcases piv with _ | ⟨i, x⟩ <;> rfl

lemma good_const (s : PSState) : Good (fun _ : Ω => s) :=
  ⟨fun _ _ => MeasurableSet.const _, measurable_const⟩

lemma good_ite {P : Ω → Prop} (hP : MeasurableSet {ω | P ω}) {H₁ H₂ : Ω → PSState}
    (h₁ : Good H₁) (h₂ : Good H₂) : Good (fun ω => if P ω then H₁ ω else H₂ ω) := by
  refine ⟨fun C oi => ?_, ?_⟩
  · have e : {ω | (if P ω then H₁ ω else H₂ ω).chosen = C ∧
        (if P ω then H₁ ω else H₂ ω).pivot.map Prod.fst = oi} =
        ({ω | P ω} ∩ {ω | (H₁ ω).chosen = C ∧ (H₁ ω).pivot.map Prod.fst = oi}) ∪
        ({ω | P ω}ᶜ ∩ {ω | (H₂ ω).chosen = C ∧ (H₂ ω).pivot.map Prod.fst = oi}) := by
      ext ω; by_cases h : P ω <;> simp [h]
    rw [e]; exact (hP.inter (h₁.1 C oi)).union (hP.compl.inter (h₂.1 C oi))
  · have e : (fun ω => ((if P ω then H₁ ω else H₂ ω).pivot.map Prod.snd).getD 0) =
        fun ω => if P ω then ((H₁ ω).pivot.map Prod.snd).getD 0 else ((H₂ ω).pivot.map Prod.snd).getD 0 := by
      funext ω; by_cases h : P ω <;> simp [h]
    rw [e]; exact Measurable.ite hP h₁.2 h₂.2

lemma good_piv (C : Finset ℕ) (i : ℕ) {a : Ω → ℝ} (ha : Measurable a) :
    Good (fun ω => (⟨some (i, a ω), C⟩ : PSState)) := by
  refine ⟨fun C' oi => ?_, by simpa using ha⟩
  by_cases h : C = C' ∧ some i = oi
  · simp [h.1, h.2]
  · have : {ω : Ω | (⟨some (i, a ω), C⟩ : PSState).chosen = C' ∧
        (⟨some (i, a ω), C⟩ : PSState).pivot.map Prod.fst = oi} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Option.map_some, Set.mem_empty_iff_false, iff_false]
      tauto
    rw [this]; exact MeasurableSet.empty

lemma good_settle (C : Finset ℕ) (i : ℕ) {a : Ω → ℝ} (ha : Measurable a) :
    Good (fun ω => psSettle C i (a ω)) := by
  unfold psSettle
  exact good_ite (measurableSet_eq_fun ha measurable_const) (good_const _)
    (good_ite (measurableSet_eq_fun ha measurable_const) (good_const _) (good_piv C i ha))

lemma good_glue {G : Ω → PSState} (F : Ω → PSState) (hF : Good F)
    (H : Finset ℕ → Option ℕ → Ω → PSState) (hH : ∀ C oi, Good (H C oi))
    (hG : ∀ ω, G ω = H (F ω).chosen ((F ω).pivot.map Prod.fst) ω) : Good G := by
  refine ⟨fun C' oi' => ?_, ?_⟩
  · have e : {ω | (G ω).chosen = C' ∧ (G ω).pivot.map Prod.fst = oi'} =
        ⋃ p : Finset ℕ × Option ℕ, {ω | (F ω).chosen = p.1 ∧ (F ω).pivot.map Prod.fst = p.2} ∩
          {ω | (H p.1 p.2 ω).chosen = C' ∧ (H p.1 p.2 ω).pivot.map Prod.fst = oi'} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hG ω]
      constructor
      · intro h; exact ⟨((F ω).chosen, (F ω).pivot.map Prod.fst), ⟨rfl, rfl⟩, h⟩
      · rintro ⟨p, ⟨h1, h2⟩, h⟩; rw [h1, h2]; exact h
    rw [e]; exact MeasurableSet.iUnion fun p => (hF.1 p.1 p.2).inter ((hH p.1 p.2).1 C' oi')
  · intro B hB
    have e : (fun ω => ((G ω).pivot.map Prod.snd).getD 0) ⁻¹' B =
        ⋃ p : Finset ℕ × Option ℕ, {ω | (F ω).chosen = p.1 ∧ (F ω).pivot.map Prod.fst = p.2} ∩
          ((fun ω => ((H p.1 p.2 ω).pivot.map Prod.snd).getD 0) ⁻¹' B) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, hG ω]
      constructor
      · intro h; exact ⟨((F ω).chosen, (F ω).pivot.map Prod.fst), ⟨rfl, rfl⟩, h⟩
      · rintro ⟨p, ⟨h1, h2⟩, h⟩; rw [h1, h2]; exact h
    rw [e]; exact MeasurableSet.iUnion fun p => (hF.1 p.1 p.2).inter ((hH p.1 p.2).2 hB)

lemma good_step {F : Ω → PSState} (hF : Good F) (idx : ℕ) (v : ℝ) {y : Ω → ℝ}
    (hy : Measurable y) : Good (fun ω => psStep (F ω) idx v (y ω)) := by
  set a := fun ω => ((F ω).pivot.map Prod.snd).getD 0 with ha_def
  have ha : Measurable a := hF.2
  refine good_glue F hF (fun C oi ω => psStep (mkState C oi (a ω)) idx v (y ω)) ?_ ?_
  · intro C oi
    cases oi with
    | none => exact good_const (Ω := Ω) (psSettle C idx v)
    | some i =>
      simp only [mkState, Option.map_some, psStep]
      have m1 : Measurable fun ω => a ω + v := ha.add_const v
      have m2 : Measurable fun ω => a ω + v - 1 := m1.sub_const 1
      refine good_ite (measurableSet_le m1 measurable_const) ?_ ?_
      · exact good_ite (measurableSet_lt hy (ha.div m1)) (good_settle C i m1) (good_settle C idx m1)
      · exact good_ite (measurableSet_lt hy ((measurable_const.sub_const v).div
          ((measurable_const.sub ha).sub_const v))) (good_settle _ idx m2) (good_settle _ i m2)
  · intro ω
    conv_lhs => rw [eq_mk (F ω)]

lemma good_fold (l : List (ℝ × ℕ)) (u : Ω → ℕ → ℝ) (hu : ∀ n, Measurable fun ω => u ω n) :
    ∀ F : Ω → PSState, Good F →
      Good (fun ω => l.foldl (fun s vi => psStep s vi.2 vi.1 (u ω vi.2)) (F ω)) := by
  induction l with
  | nil => intro F hF; simpa using hF
  | cons vi l ih =>
    intro F hF
    simp only [List.foldl_cons]
    exact ih _ (good_step hF vi.2 vi.1 (hu vi.2))

lemma pivotal_fibre (p : List ℝ) (S : Finset ℕ) :
    MeasurableSet {u : ℕ → ℝ | pivotalSample p u = S} := by
  have hu : ∀ n, Measurable fun u : ℕ → ℝ => u n := fun n => measurable_pi_apply n
  have hG := good_fold p.zipIdx (fun u => u) hu (fun _ => (⟨none, ∅⟩ : PSState)) (good_const _)
  set F := fun u : ℕ → ℝ => p.zipIdx.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2))
    (⟨none, ∅⟩ : PSState) with hF
  have hps : ∀ u, pivotalSample p u = (match (F u).pivot with
      | none => (F u).chosen
      | some (i, a) => if u p.length < a then insert i (F u).chosen else (F u).chosen) := fun u => rfl
  have e : {u : ℕ → ℝ | pivotalSample p u = S} =
      ⋃ q : Finset ℕ × Option ℕ, {u | (F u).chosen = q.1 ∧ (F u).pivot.map Prod.fst = q.2} ∩
        {u | (match q.2 with
              | none => q.1
              | some i => if u p.length < ((F u).pivot.map Prod.snd).getD 0 then insert i q.1 else q.1)
              = S} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hps u]
    constructor
    · intro h
      refine ⟨((F u).chosen, (F u).pivot.map Prod.fst), ⟨rfl, rfl⟩, ?_⟩
      rw [← h]
      rcases hp : (F u).pivot with _ | ⟨i, x⟩ <;> simp
    · rintro ⟨q, ⟨h1, h2⟩, h⟩
      rcases hp : (F u).pivot with _ | ⟨i, x⟩
      · rw [hp] at h2; rw [← h2] at h; simpa [← h1] using h
      · rw [hp] at h2; rw [← h2] at h; simpa [← h1, hp] using h
  rw [e]
  refine MeasurableSet.iUnion fun q => (hG.1 q.1 q.2).inter ?_
  rcases q with ⟨C, _ | i⟩
  · simp only; exact MeasurableSet.const _
  · simp only
    have hlt : MeasurableSet {u : ℕ → ℝ | u p.length < ((F u).pivot.map Prod.snd).getD 0} :=
      measurableSet_lt (hu _) hG.2
    have e2 : {u : ℕ → ℝ | (if u p.length < ((F u).pivot.map Prod.snd).getD 0 then insert i C else C) = S} =
        ({u | u p.length < ((F u).pivot.map Prod.snd).getD 0} ∩ {_u | insert i C = S}) ∪
        ({u | u p.length < ((F u).pivot.map Prod.snd).getD 0}ᶜ ∩ {_u | C = S}) := by
      ext u; by_cases h : u p.length < ((F u).pivot.map Prod.snd).getD 0 <;> simp [h]
    rw [e2]; exact (hlt.inter (MeasurableSet.const _)).union (hlt.compl.inter (MeasurableSet.const _))

end StationaryBipMatching.ADMPS

open StationaryBipMatching

theorem solution {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (j : Fin k) (L : List (ℕ × Fin m)) (o : Option ℕ) :
    MeasurableSet {u : ℕ → ℝ | M.proposalRule p j L u = o} := by
  set L' := M.proposalOrder j L
  set P := L'.map fun a => p a.2 j
  let g : Finset ℕ → Option ℕ := fun S => (if h : S.Nonempty then L'[S.min' h]? else none).map Prod.fst
  have hshift : Measurable fun u : ℕ → ℝ => fun l => u (L.length + l) :=
    measurable_pi_lambda _ fun l => measurable_pi_apply _
  have e : {u : ℕ → ℝ | M.proposalRule p j L u = o} =
      (fun u : ℕ → ℝ => fun l => u (L.length + l)) ⁻¹'
        ⋃ S : {S : Finset ℕ // g S = o}, {u' | pivotalSample P u' = S.1} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro h; exact ⟨⟨pivotalSample P _, h⟩, rfl⟩
    · rintro ⟨⟨S, hS⟩, h⟩
      rw [← hS]; show g (pivotalSample P _) = g S; rw [h]
  rw [e]
  exact hshift (MeasurableSet.iUnion fun S => ADMPS.pivotal_fibre P S.1)
