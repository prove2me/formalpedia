-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_decrypt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T03:02:17.719278+00:00
-- url     : https://prove2.me/submissions/0f00921a-6ce6-4993-8dff-643309a67521

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_35.hex_56.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_gmult_v8
import Theorems.hex_35.hex_ed.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_ghash_v8
import Theorems.hex_7c.hex_c2.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_encrypt

section
/-! # Two runs in lock step: the rules behind every constant-time proof of this mission

`Leakage.ObsEquiv prog arity stop₁ stop₂ s₁ s₂` says the runs from `s₁` and `s₂` reveal the same
observations and stop together. It is proved backwards, one step of both runs at a time:

* `oe_stop`: both runs have stopped;
* `oe_exec`: both runs fetch the same instruction at the same `pc`, it reveals the same values in
  both (`leakedValues`), and the successors are again observationally equivalent;
* `oe_hook`: both runs enter the same hooked function with the same revealed arguments, and the
  hook's results are observationally equivalent;
* `ct_of_rel`: a lemma of the shape "for every pair of related entry states and every continuation
  that is fine on related return states, the pair is fine" gives `ct_subroutine_ok`.

Stop conditions only need to agree on states with equal `pc`, `sp` and status (`StopCompat`);
`SubroutineStop a₁`, `SubroutineStop a₂` do when `a₁`, `a₂` agree on `lr` and `sp`
(`stopCompat_sub`). Loops are plain induction over the iteration index, and a call to a function of
the library is the callee's relational lemma applied with the caller's continuation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Leakage

export AesGcmDebianCt (StopCompat)

/-! ## Determinism of a step -/

theorem externAt_none_of_fetch {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : p.fetchMem m pc = some i) : p.externAt? pc = none := by
  unfold Program.fetchMem at h
  cases hx : p.externAt? pc with
  | none => rfl
  | some f => simp [hx] at h

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

/-! ## The observation of one step -/

theorem hookName_none {p : Program} {pc : BitVec 64} (h : p.externAt? pc = none) :
    hookName? p pc = none := by
  unfold Program.externAt? Program.hookAtOff? at h
  rw [Option.or_eq_none_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.findSome?_eq_none_iff] at h1 h2
  unfold hookName?
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro ⟨n, o⟩ hx
    have := h1 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all
  · rintro ⟨n, o⟩ hx
    have := h2 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all

theorem stepObs_exec {p : Program} {ar : String → Nat} {s : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) : stepObs p ar s = (s.pc, leakedValues i s) := by
  unfold stepObs
  rw [hookName_none (externAt_none_of_fetch hf), hf]

/-! ## Stop conditions -/

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


/-- One step of the simulation: the stops agree, the observations agree, and each step of the
first run is matched by a step of the second to states again included. -/
theorem obsIncluded_of_step {s₁ s₂ : State} (hstop : stop₁ s₁ ↔ stop₂ s₂)
    (hobs : stepObs p ar s₁ = stepObs p ar s₂)
    (hstep : ∀ s₁', Step p s₁ s₁' → ∃ s₂', Step p s₂ s₂' ∧ ObsIncluded p ar stop₁ stop₂ s₁' s₂') :
    ObsIncluded p ar stop₁ stop₂ s₁ s₂ := by
  intro t f₁ hr
  cases hr with
  | refl => exact ⟨s₂, ObsUntil.refl s₂, hstop⟩
  | @step _ s₁' _ t' hc hs hrest =>
    obtain ⟨s₂', hs₂, hinc⟩ := hstep s₁' hs
    obtain ⟨f₂, hr₂, hiff⟩ := hinc t' f₁ hrest
    refine ⟨f₂, ?_, hiff⟩
    rw [hobs]
    exact ObsUntil.step (fun h => hc (hstop.mpr h)) hs₂ hr₂

/-- Both runs execute instruction `i`, fetched at the same `pc`, revealing the same values. -/
theorem oe_exec (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {i : Instr}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (hf1 : p.fetchMem s₁.mem s₁.pc = some i) (hf2 : p.fetchMem s₂.mem s₂.pc = some i)
    (hl : leakedValues i s₁ = leakedValues i s₂)
    (h : ObsEquiv p ar stop₁ stop₂ (p.evalInst i s₁) (p.evalInst i s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := by
    rw [stepObs_exec hf1, stepObs_exec hf2, hpc, hl]
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_exec_eq hf1 hs]
    exact ⟨_, Step.exec hr2 hf2, h.1⟩
  · intro s₂' hs
    rw [step_exec_eq hf2 hs]
    exact ⟨_, Step.exec hr1 hf1, h.2⟩

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesGcmCtFw
end

section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Entails.of_eq {P Q : SepProp} (heq : P = Q := by ac_rfl) : P ⊢ Q :=
  heq ▸ Entails.refl P

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = (a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs) := rfl
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytesRO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

theorem pointsTo64_eq_bytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) := by
  simp only [pointsTo64, unpack64, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7]

end Arm64
end

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem concat8_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

theorem sat64_byte {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo64_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  rwa [unpack64_getElem v i hi] at this

theorem sat64_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat64_byte hs i hi).2.1)⟩
  · have h0 := (sat64_byte hs 0 (by omega)).1
    have h1 := (sat64_byte hs 1 (by omega)).1
    have h2 := (sat64_byte hs 2 (by omega)).1
    have h3 := (sat64_byte hs 3 (by omega)).1
    have h4 := (sat64_byte hs 4 (by omega)).1
    have h5 := (sat64_byte hs 5 (by omega)).1
    have h6 := (sat64_byte hs 6 (by omega)).1
    have h7 := (sat64_byte hs 7 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [Memory.read64]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact concat8_extract v
  · have := sat64_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

theorem sat64_write {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (w : BitVec 64) : m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  rw [pointsTo64_eq_bytes] at hs ⊢
  have e : ∀ i : Nat, a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 i := fun _ => rfl
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp) (w.extractLsb' 56 8)
  clear e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  convert s7 using 3
  simp [unpack64]

end Arm64
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmCtFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

end AesGcmCtFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmCtFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmCtLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmCtLib.program pl ex

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

theorem text_code : opensslDebianAesGcmCtText.code = opensslDebianAesGcmCtPlacedCode := by
  unfold opensslDebianAesGcmCtText; rfl

theorem code_length : opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmCtText.align = 32 := by unfold opensslDebianAesGcmCtText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmCtLib.text.patched pl).length = 67272 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmCtLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmCtLib.Placeable pl := h.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    opensslDebianAesGcmCtText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat + 67272 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) : 67272 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmCtText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmCtText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 67272) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmCtLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 67272 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmCtLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmCtLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmCtText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 67272 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmCtText.relocAt? off = none) :
    opensslDebianAesGcmCtText.patchedWord pl off = opensslDebianAesGcmCtText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmCtText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmCtText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmCtFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_stp64_pre_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps
        ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (r n + off) (r a)).write64 (r n + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead (sp + off) 8 = true)
    (hr2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (sp + off))) b (m.read64 (sp + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + r k) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

theorem ex_strb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + off) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_orr_imm_xzr (d : BitVec 5) (hd : d ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ORR (.gpr d) .xzr mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d mask) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_str64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ha,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (sp + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega
theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega
theorem hi_cmp (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h]; omega
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

theorem al16_iff (x : BitVec 64) : (x &&& 0b1111#64 = 0#64) ↔ x.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem al16_sub (x : BitVec 64) (k : Nat) (hk : k % 16 = 0) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  rw [al16_iff] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

end AesGcmCtFw
end

section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AesGcmCtFw
end

section
/-! # Contracts, calls and hooks on two runs

The mission's judgment is `ctCallOk` / `ctPublicCallOk` (bundle `AesGcmDebianCt_Calls`).

**Proving one**: `publicCallOk_intro name off` / `callOk_intro` leave `CallCT` at the address
`pl.base + off`, with `EnvOk`; then `intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hpub hp₁ hp₂ hk`,
rewrite each state as `mkS …` (`mkS_self`) and step both runs (`rstep`, `rstepS`, `rstepC`,
`oe_chain`); at the return use `ret_of` and `hk`.

**Using one** (a call site): `call_of h name off` turns the callee's published theorem into `CallCT`
at its offset; `rstep` the `bl` (or `b`, a tail call) with `fetch_bl` / `fetch_b`, and apply the
`CallCT` with the caller's frames: its continuation receives `Ret` and the callee's post.

**`memcpy` / `memset`**: `oe_extern` runs both states through the hook, which reveals only its
three arguments. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj Leakage AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (MemcpyOk MemsetOk)

/-! ## Contracts -/

theorem symbol_mem {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    name ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst := by
  unfold lookup at h
  cases e : opensslDebianAesGcmCtText.symbols.find? (fun p => p.1 == name) with
  | none =>
    first
    | (simp [e] at h; done)
    | exact absurd h (by simp_all)
  | some p =>
    have h1 := List.mem_of_find?_eq_some e
    have h2 := List.find?_some e
    exact List.mem_map.mpr ⟨p, h1, by simpa using h2⟩

/-- To prove an internal contract: prove `CallCT` at the function's offset. -/
theorem callOk_intro {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctCallOk name n pre Pub Post := by
  refine ⟨symbol_mem hsym, fun pl ex hE => ?_⟩
  rw [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym]
  exact h pl ex hE

/-- To prove an exported function's contract. -/
theorem publicCallOk_intro {α : Type} {name : String} {n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (off : Nat) (hx : name ∈ lib.exports)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctPublicCallOk name n pre Pub Post :=
  ⟨hx, callOk_intro off hsym h⟩

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- Both runs execute instruction `i` at the same `pc`, revealing the same values. -/
theorem rstep (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hf1 : (P pl ex).fetchMem m1 pc = some i) (hf2 : (P pl ex).fetchMem m2 pc = some i)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 pc r1 sp ps1 m1 v1) (mkS s2 pc r2 sp ps2 m2 v2) :=
  oe_exec (i := i) hc rfl rfl h1 h2 hf1 hf2 hl h

/-! ## Hooked external functions -/

end step

end AesGcmCtFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem memRegion_split (a : BitVec 64) (n k : Nat) (hnk : n + k < 2 ^ 64) :
    memRegion a (n + k) ⊢ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a (n + k) hnk h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  rw [pointsToBytes_split a bs n (by omega)] at hb
  have e1 : (bs.take n).length = n := by simp [hl]
  have e2 : (bs.drop n).length = k := by simp [hl]
  have m1 := bytes_entails_memRegion a (bs.take n)
  have m2 := bytes_entails_memRegion (a + BitVec.ofNat 64 n) (bs.drop n)
  rw [e1] at m1
  rw [e2] at m2
  exact sepConj_mono m1 m2 h hb

theorem memRegion_merge (a b : BitVec 64) (n k : Nat) (hb : b = a + BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    memRegion a n ∗ memRegion b k ⊢ memRegion a (n + k) := by
  subst hb
  intro h hh
  have h2 := sepConj_mono (memRegion_entails_bytes a n hn)
    (memRegion_entails_bytes (a + BitVec.ofNat 64 n) k hk) h hh
  rw [sepExists_sepConj] at h2
  obtain ⟨bs1, h2⟩ := h2
  dsimp only at h2
  rw [sepConj_comm, sepExists_sepConj] at h2
  obtain ⟨bs2, h2⟩ := h2
  dsimp only at h2
  have h3 : (⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2)).holds h := by
    have := Entails.of_eq (P := (⌜bs2.length = k⌝ ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs2)) ∗
      (⌜bs1.length = n⌝ ∗ (a ↦ₛ bs1)))
      (Q := ⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2))
    exact this h h2
  obtain ⟨hl1, h3⟩ := pure_sepConj_holds.mp h3
  obtain ⟨hl2, h3⟩ := pure_sepConj_holds.mp h3
  have := bytes_entails_memRegion a (bs1 ++ bs2)
  rw [pointsToBytes_append, hl1, List.length_append, hl1, hl2] at this
  exact this h h3

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ AesGcmDebian.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

theorem read32_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (j : Nat) (hj : j < 4) :
    (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  have e : (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 =
      m.read8 (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    simp only [Memory.read32]
    rw [show ∀ b : BitVec 64, b + 0#64 = b + BitVec.ofNat 64 0 by intro b; rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp
  rw [e, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

/-- A 64-bit store at offset `off` of owned bytes. -/
theorem sat_write64' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 8 ≤ bs.length) (w : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 off) 8 = true ∧
    m.write64 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack64 w)) ∗ F := by
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 8) ∗
        ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 8 (by simp; omega), List.drop_drop, add_add_ofNat]
  have lmid : ((bs.drop off).take 8).length = 8 := by simp; omega
  have conv : ∀ l : List (BitVec 8), l.length = 8 → ∃ v : BitVec 64, unpack64 v = l := by
    intro l hl
    match l, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨old, hold⟩ := conv _ lmid
  rw [e1, ← hold, ← pointsTo64_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ old) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  refine ⟨(sat64_read hs').2.2, ?_⟩
  have hw := sat64_write hs' w
  have e : splice bs off (unpack64 w) = bs.take off ++ (unpack64 w ++ bs.drop (off + 8)) := by
    simp [splice]
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes]
  have l1 : (bs.take off).length = off := by simp; omega
  rw [l1, add_add_ofNat, show off + (unpack64 w).length = off + 8 by simp]
  exact Satisfies.of_eq hw (by ac_rfl)

end AesGcmCtFw
end

section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's data objects (`dataInit`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmCtFw
end

section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmCtFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmCtFw
end

section
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Stack frames -/

theorem bytes8_word (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

theorem eq_of_bytes64 {x y : BitVec 64}
    (h : ∀ j, j < 8 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod] using this

theorem eq_of_bytes32 {x y : BitVec 32}
    (h : ∀ j, j < 4 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod] using this

theorem read64_word {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 64) (hn : off + 8 ≤ bs.length) (e : (bs.drop off).take 8 = leBytes 8 w) :
    m.read64 (a + BitVec.ofNat 64 off) = w := by
  apply eq_of_bytes64; intro j hj
  rw [read64_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [leBytes_length]; omega),
    Option.some.injEq, leBytes_getElem] at this
  exact this

theorem read32_word {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 32) (hn : off + 4 ≤ bs.length) (e : (bs.drop off).take 4 = leBytes 4 w) :
    m.read32 (a + BitVec.ofNat 64 off) = w := by
  apply eq_of_bytes32; intro j hj
  rw [read32_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [leBytes_length]; omega),
    Option.some.injEq, leBytes_getElem] at this
  exact this

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrb (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_movz32' (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  rw [ex_movz32 _ hd]
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge imm i (by omega)]

end exec

end AesGcmCtFw

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem cmp32_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have : (AddWithCarry32 x (~~~y) true).2.z =
      ((1#33 + ((~~~y).zeroExtend 33 + x.zeroExtend 33)).truncate 32 == 0#32) := rfl
  rw [this, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_csinc32 (d : BitVec 5) (hd : d ≠ 31#5) (c : CondCode) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then 0#64 else 1#64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, execCondSelect, State.readReg, State.writeReg, State.readReg32, hd, h]

theorem ex_cbz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + off else pc + 4#64) r sp ps m v := by
  have e : ((r t).truncate 32).zeroExtend 64 = 0#64 ↔ (r t).truncate 32 = 0#32 := by
    generalize (r t).truncate 32 = x
    simp only [← BitVec.toNat_inj, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    have := x.isLt; omega
  by_cases h : (r t).truncate 32 = 0#32
  · have h' := e.mpr h
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
  · have h' : ¬ ((r t).truncate 32).zeroExtend 64 = 0#64 := fun hc => h (e.mp hc)
    simp_all [execInstWithSvc, State.readReg, State.readReg32]

end exec

/-! ## Relocation pairs, through the words -/

/-! ## The engine of the provider context -/

theorem uAt_congr (n : Nat) (a b : List (BitVec 8)) (i j : Nat)
    (h : ∀ k, k < n → a.getD (i + k) 0 = b.getD (j + k) 0) : uAt n a i = uAt n b j := by
  unfold uAt
  suffices ∀ l : List Nat, (∀ k ∈ l, k < n) →
      l.foldr (fun i_1 acc => acc * 256 + (a.getD (i + i_1) 0).toNat) 0 =
      l.foldr (fun i_1 acc => acc * 256 + (b.getD (j + i_1) 0).toNat) 0 from
    this _ (fun k hk => List.mem_range.mp hk)
  intro l hl
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)), h x (hl x (by simp))]


theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

theorem uAt_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  simp only [uAt, unpack64, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
    Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-- The 8 bytes of `bs` at `off` as the word a load there returns. -/
theorem load64_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat = uAt 8 bs off := by
  obtain ⟨v, hv⟩ := bytes8_word ((bs.drop off).take 8) (by simp; omega)
  rw [read64_word h off v hn (by rw [← hv, unpack64_eq_leBytes]), ← uAt_unpack v]
  apply uAt_congr
  intro k hk
  rw [hv]
  simp only [List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_take, if_pos hk,
    List.getElem?_drop]

/-! ## The provider table in the data object -/

end AesGcmCtFw
end

section
/-! # Stepping both runs: fetches of a code slice, instruction shapes, conditions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw

/-! ## Fetching -/

theorem ft {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (hF : F % 4 = 0) (hlen : F + 4 * W.length ≤ 67272)
    (hrel : (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    (k : Nat) {ins : Instr} (hd : (W[k]?).bind decode = some ins) (m : Memory)
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F + 4 * k)) = some ins := by
  cases e : W[k]? with
  | none => rw [e] at hd; cases hd
  | some w =>
    rw [e] at hd
    have hk := (List.getElem?_eq_some_iff.mp e).1
    exact fetch_slice hP hCL S k _ e ⟨rfl, by omega, by omega⟩
      (relocAt_none_of_range (len := 4 * W.length) hrel (by omega) (by omega)) hd

/-! ## One instruction in both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- Both runs execute `i`, which gives `t1`, `t2`; the continuation also gets the code still
loaded. -/
theorem two (hc : StopCompat stop₁ stop₂) {s1 s2 t1 t2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (e1 : execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1) = t1)
    (e2 : execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2) = t2)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (hf : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m pc = some i)
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (C1 : (P pl ex).CodeLoaded m1) (C2 : (P pl ex).CodeLoaded m2)
    (h : (P pl ex).CodeLoaded t1.mem → (P pl ex).CodeLoaded t2.mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂ t1 t2) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 pc r1 sp ps1 m1 v1)
      (mkS s2 pc r2 sp ps2 m2 v2) := by
  have f1 := hf m1 C1
  have f2 := hf m2 C2
  have c1 : (P pl ex).CodeLoaded t1.mem := e1 ▸ codeLoaded_steps
    (Steps.step (Step.exec (s := mkS s1 pc r1 sp ps1 m1 v1) h1 f1) (Steps.refl _)) C1
  have c2 : (P pl ex).CodeLoaded t2.mem := e2 ▸ codeLoaded_steps
    (Steps.step (Step.exec (s := mkS s2 pc r2 sp ps2 m2 v2) h2 f2) (Steps.refl _)) C2
  exact rstep hc h1 h2 f1 f2 hl (e1.symm ▸ e2.symm ▸ h c1 c2)

end step

/-! ## Instruction shapes -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_adds (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (AddWithCarry64 (r n) (r k) false).1) sp
        (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, execAddSubShift, evalAddSub, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn, hk]

theorem ex_ccmp (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (z : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareReg .W64 true (.gpr n) (.gpr k) z c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps = true then (AddWithCarry64 (r n) (~~~(r k)) true).2
          else PState.ofBits4 z) m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, execCondCompare, evalAddSub, State.readReg, h, hn, hk]

theorem ex_ccmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (i : BitVec 5) (z : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) i z c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps = true then
          (AddWithCarry64 (r n) (~~~(i.zeroExtend 64)) true).2 else PState.ofBits4 z) m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, execCondCompare, evalAddSub, State.readReg, h, hn]

theorem ex_blr (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

theorem ex_strw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_strw_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw1 : m.canWrite (r n + off) 8 = true) (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64)
        v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_rev32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((rev32_64 (((r n).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execDataProc1, State.readReg, State.writeReg, State.readReg32, hd, hn]

theorem ex_ands32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp
        { n := ((r n).truncate 32 &&& mask.truncate 32).msb,
          z := (r n).truncate 32 &&& mask.truncate 32 == 0#32, c := false, v := false } m v := by
  simp [execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
    State.readReg32, hd, hn]

theorem ex_addext (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .UXTW 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + ((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execAddSubExt, evalAddSub, extendVal, State.readReg, State.writeReg,
    awc_false_fst, hd, hn, hk]

theorem ex_ldrb_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t ((m.read8 (r n)).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strb_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + off)) sp ps (m.write8 (r n) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_add32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 + imm.zeroExtend 32).zeroExtend 64))
        sp ps m v := by
  have e : ∀ x y : BitVec 32, (AddWithCarry32 x y false).1 = x + y := by
    intro x y; apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_setWidth]; omega
  have e2 : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    have := imm.isLt
    simp [BitVec.toNat_setWidth] <;> omega
  simp [execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.readReg32, e, e2, hd, hn]

theorem ex_cmp32_imm' (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry32 ((r n).truncate 32)
        (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg32,
    hn]

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn, hk]

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]

theorem ex_add32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 + (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  have e : ∀ x y : BitVec 32, (AddWithCarry32 x y false).1 = x + y := by
    intro x y; apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_setWidth]; omega
  simp [execInstWithSvc, execAddSubShift, evalAddSub, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, e, hd, hn, hk]

theorem ex_lsr64 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 4 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n >>> 4)) sp ps m v := by
  have e : evalBitfield .W64 .UBFM (r d) (r n) 4 63 = r n >>> 4 := rfl
  rw [ex_bitfield _ d n hd hn, e]

theorem ex_ldur64 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.UnscaledOffset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_stur64 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.UnscaledOffset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldrw_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (sp + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ht,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strw_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (sp + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ht,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_cbnz64 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_cbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  have e : ((r t).truncate 32).zeroExtend 64 = 0#64 ↔ (r t).truncate 32 = 0#32 := by
    generalize (r t).truncate 32 = x
    simp only [← BitVec.toNat_inj, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    have := x.isLt; omega
  by_cases h : (r t).truncate 32 = 0#32
  · have h' := e.mpr h
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
  · have h' : ¬ ((r t).truncate 32).zeroExtend 64 = 0#64 := fun hc => h (e.mp hc)
    simp_all [execInstWithSvc, State.readReg, State.readReg32]

theorem ex_ands64 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp
        { n := (r n &&& mask).msb, z := r n &&& mask == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_movn32 (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.moveWide .W32 .MOVN (.gpr d) 0#16 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0xffffffff#64) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_eor64 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ^^^ r k)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn, hk]

theorem ex_strw_xzr_sp (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (sp + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Conditions -/

theorem add_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := awc_false_fst x y

theorem adds_c (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, Bool.false_eq_true, if_false]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

/-- `b.hi` after `adds x0, a, b; ccmp x0, k, #2, lo` falls through only without a carry and with
`a + b ≤ k`. -/
theorem len_check {a b k : BitVec 64}
    (h : ¬ ConditionHolds .HI
      (if ConditionHolds .CC (AddWithCarry64 a b false).2 = true then
        (AddWithCarry64 ((AddWithCarry64 a b false).1) (~~~k) true).2
       else PState.ofBits4 2#4) = true) : a.toNat + b.toNat ≤ k.toNat := by
  by_cases c : 2 ^ 64 ≤ a.toNat + b.toNat
  · have e : ConditionHolds .CC (AddWithCarry64 a b false).2 = false := by
      show (!(AddWithCarry64 a b false).2.c) = false
      rw [adds_c, decide_eq_true c]; rfl
    rw [e] at h
    simp only [Bool.false_eq_true, if_false] at h
    exact absurd (by rfl : ConditionHolds .HI (PState.ofBits4 2#4) = true) h
  · have e : ConditionHolds .CC (AddWithCarry64 a b false).2 = true := by
      show (!(AddWithCarry64 a b false).2.c) = true
      rw [adds_c, decide_eq_false c]; rfl
    rw [e, if_pos rfl, add_fst, hi_cmp] at h
    simp only [decide_eq_true_eq, BitVec.toNat_add] at h
    omega

theorem ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have : ∀ ps, ConditionHolds .LS ps = !(ConditionHolds .HI ps) := fun _ => rfl
  rw [this, hi_cmp, ← decide_not, decide_eq_decide]; omega

/-- `ands w<d>, …; ccmp x, #0, #4, ne; b.ne`: taken iff the masked word and `x` are nonzero. -/
theorem ne_ands_ccmp (w : BitVec 32) (x : BitVec 64) (nn : Bool) :
    ConditionHolds .NE
      (if ConditionHolds .NE { n := nn, z := w == 0#32, c := false, v := false } = true then
        (AddWithCarry64 x (~~~((0#5).zeroExtend 64)) true).2 else PState.ofBits4 4#4) =
      decide (w ≠ 0#32 ∧ x ≠ 0#64) := by
  by_cases h : w = 0#32
  · subst h
    simp only [ne_eq, not_true_eq_false, false_and, decide_false]
    rfl
  · have e : ConditionHolds .NE { n := nn, z := w == 0#32, c := false, v := false } = true := by
      simp [ConditionHolds, h]
    rw [e, if_pos rfl, ne_cmp, decide_eq_decide]
    simp [h]

/-- `cmp w0, #0; ccmp x, #15, #0, ne; b.ls`: taken iff `w0 = 0` or `x ≤ 15`. -/
theorem ls_ccmp (w : BitVec 32) (x : BitVec 64) :
    ConditionHolds .LS
      (if ConditionHolds .NE (AddWithCarry32 w (~~~(((0#12).zeroExtend 64).truncate 32)) true).2
          = true then
        (AddWithCarry64 x (~~~((15#5).zeroExtend 64)) true).2 else PState.ofBits4 0#4) =
      decide (w = 0#32 ∨ x.toNat ≤ 15) := by
  have z : (((0#12).zeroExtend 64).truncate 32 : BitVec 32) = 0#32 := rfl
  have e : ConditionHolds .NE (AddWithCarry32 w (~~~(0#32)) true).2 = decide (w ≠ 0#32) := by
    simp only [ConditionHolds, cmp32_z, ne_eq, decide_not]
  rw [z, e]
  by_cases h : w = 0#32
  · subst h
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, true_or,
      decide_true]
    rfl
  · simp only [ne_eq, h, not_false_eq_true, decide_true, if_true, false_or, ls_cmp]
    rfl

theorem ofNat_sub' {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `w` as a 32-bit value held in a 64-bit register. -/
abbrev wv (k : Nat) : BitVec 64 := BitVec.ofNat 64 k

theorem wv_trunc {k : Nat} (h : k < 2 ^ 32) : (wv k).truncate 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp [wv, BitVec.toNat_setWidth] <;> omega

theorem zext32_ofNat {k : Nat} (h : k < 2 ^ 32) : (BitVec.ofNat 32 k).zeroExtend 64 = wv k := by
  apply BitVec.eq_of_toNat_eq
  simp [wv, BitVec.toNat_setWidth] <;> omega

theorem wv_add32 {a b : Nat} (h : a + b < 2 ^ 32) :
    ((wv a).truncate 32 + (wv b).truncate 32).zeroExtend 64 = wv (a + b) := by
  rw [wv_trunc (by omega), wv_trunc (by omega), ← BitVec.ofNat_add, zext32_ofNat h]

theorem wv_and15 {k : Nat} (h : k < 2 ^ 32) :
    (wv k).truncate 32 &&& (64424509455#64).truncate 32 = BitVec.ofNat 32 (k % 16) := by
  rw [wv_trunc h, show ((64424509455#64).truncate 32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 4 - 1)
    from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 2 ^ 4 - 1 < 2 ^ 32 by decide),
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem and_m16 {k : Nat} (h : k < 2 ^ 64) :
    wv k &&& 18446744073709551600#64 = wv (16 * (k / 16)) := by
  apply BitVec.eq_of_toNat_eq
  have hs : ∀ x : BitVec 64, x &&& 18446744073709551600#64 = (x >>> 4) <<< 4 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      show (18446744073709551600#64) = ~~~(15#64) from rfl, BitVec.getLsbD_not]
    by_cases c : i < 4
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp <;> rfl
    · have z : (15#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        have : Nat.testBit 15 i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
      rw [z, show 4 + (i - 4) = i by omega]
      simp [hi, c]
  rw [hs]
  simp only [wv, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem wv_toNat {k : Nat} (h : k < 2 ^ 64) : (wv k).toNat = k := by
  rw [wv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem wv_add (a b : Nat) : wv a + wv b = wv (a + b) := (BitVec.ofNat_add a b).symm

theorem wv_sub {a b : Nat} (h : b ≤ a) : wv a - wv b = wv (a - b) := ofNat_sub' h

theorem sub16 (p : BitVec 64) (a : Nat) :
    p + wv (a + 16) + 18446744073709551600#64 = p + wv a := by
  unfold wv
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 a = x
  bv_omega

theorem sub8 (p : BitVec 64) (a : Nat) :
    p + wv (a + 16) + 18446744073709551608#64 = p + wv (a + 8) := by
  unfold wv
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 a = x
  bv_omega

theorem ptr_ne (p : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    p + wv a ≠ p + wv b ↔ a ≠ b := by
  rw [Ne, Ne, BitVec.add_right_inj, ← BitVec.toNat_inj, wv_toNat ha, wv_toNat hb]

theorem and_15 {k : Nat} (h : k < 2 ^ 64) : wv k &&& 15#64 = wv (k % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    wv_toNat h, wv_toNat (by omega)]

end AesGcmCtGcm.B
end

section
/-! # The memory of a `gcm128` encryption or decryption call

`Mem b s pb stk m`: one run's memory in the middle of the function. `b` holds what is public and the
same in both runs, `s` one run's secrets, `pb` the context's 56 public bytes (`ctxPubBytes`, the
same in both runs) and `stk` the function's own stack frame. The lemmas here give the permissions of
every access the code makes and show that the shape is kept. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

structure Pm where
  pl : Placement
  ex : String → Option (State → State)
  c : BitVec 64
  inp : BitVec 64
  out : BitVec 64
  kp : BitVec 64
  sp : BitVec 64
  n : Nat
  N : Nat
  io : Option Bool
  roK : Bool
  rounds : Nat

structure Sc where
  x : List (BitVec 8)
  ks : List (BitVec 8)
  F : SepProp

/-- In place, the two buffers are one. -/
def io_place (b : Pm) : Prop := b.io = none → b.inp = b.out

structure Ok (b : Pm) (s : Sc) : Prop where
  xl : s.x.length = b.n
  ks : KsOk s.ks
  rounds : roundsOf s.ks = b.rounds
  nlt : b.n < 2 ^ 64
  place : io_place b

/-- The function's stack pointer. -/
def Pm.fp (b : Pm) : BitVec 64 := b.sp - BitVec.ofNat 64 b.N

def Mem (b : Pm) (s : Sc) (pb stk : List (BitVec 8)) (m : Memory) : Prop :=
  ∃ cb y : List (BitVec 8), cb.length = 448 ∧ ctxPubBytes cb = pb ∧ y.length = b.n ∧
    (m ⊨ (b.c ↦ₛ cb) ∗ (b.fp ↦ₛ stk) ∗ ioPost b.io b.inp b.out s.x y ∗
      bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F)

/-! ## Byte lists -/

theorem sl_len (l : List (BitVec 8)) (a n : Nat) (h : a + n ≤ l.length) :
    ((l.drop a).take n).length = n := by simp; omega

theorem splice_one (bs : List (BitVec 8)) (off : Nat) (v : BitVec 8) (h : off < bs.length) :
    splice bs off [v] = bs.set off v := by
  rw [List.set_eq_take_append_cons_drop, if_pos h]
  simp [splice]

theorem join3 (a : BitVec 64) (bs w : List (BitVec 8)) (k len : Nat) (h : k + len ≤ bs.length)
    (hw : w.length = len) :
    (a ↦ₛ splice bs k w) = (a ↦ₛ bs.take k) ∗ ((a + BitVec.ofNat 64 k) ↦ₛ w) ∗
      ((a + BitVec.ofNat 64 (k + len)) ↦ₛ bs.drop (k + len)) := by
  have l1 : (bs.take k).length = k := by simp; omega
  unfold splice
  rw [pointsToBytes_append, pointsToBytes_append, sepConj_assoc, List.length_append, l1, hw]

theorem splice_self (bs : List (BitVec 8)) (k len : Nat) (h : k + len ≤ bs.length) :
    splice bs k ((bs.drop k).take len) = bs := by
  unfold splice
  rw [sl_len _ _ _ h, show bs.drop (k + len) = (bs.drop k).drop len by rw [List.drop_drop],
    List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem bytesIn_append (ro : Bool) (a : BitVec 64) (xs ys : List (BitVec 8)) :
    bytesIn ro a (xs ++ ys) =
      bytesIn ro a xs ∗ bytesIn ro (a + BitVec.ofNat 64 xs.length) ys := by
  cases ro
  · exact pointsToBytes_append a xs ys
  · exact pointsToBytesRO_append a xs ys

theorem bytesIn_cut3 (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (k len : Nat)
    (h : k + len ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro a (bs.take k) ∗
      bytesIn ro (a + BitVec.ofNat 64 k) ((bs.drop k).take len) ∗
      bytesIn ro (a + BitVec.ofNat 64 (k + len)) (bs.drop (k + len)) := by
  have e : bs = bs.take k ++ ((bs.drop k).take len ++ bs.drop (k + len)) := by
    rw [show bs.drop (k + len) = (bs.drop k).drop len by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [e]
  rw [bytesIn_append, bytesIn_append, sl_len _ _ _ h, add_add_ofNat,
    show (bs.take k).length = k by simp; omega]

/-! ## Stores -/

theorem sat_w8 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 1 ≤ bs.length) (v : BitVec 8) :
    m.canWrite (a + BitVec.ofNat 64 off) 1 = true ∧
    (m.write8 (a + BitVec.ofNat 64 off) v ⊨ (a ↦ₛ splice bs off [v]) ∗ F) := by
  refine ⟨canWrite_of fun i hi => ?_, ?_⟩
  · have : i = 0 := by omega
    subst this
    rw [add_add_ofNat]
    exact (sat_bytes_read hs off (by omega)).2.1
  · rw [splice_one _ _ _ (by omega)]
    exact sat_bytes_write hs off (by omega) v

theorem sat_w32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) (v : BitVec 32) :
    m.canWrite (a + BitVec.ofNat 64 off) 4 = true ∧
    (m.write32 (a + BitVec.ofNat 64 off) v ⊨ (a ↦ₛ splice bs off (leBytes 4 v)) ∗ F) := by
  refine ⟨canWrite_of fun i hi => ?_, ?_⟩
  · rw [add_add_ofNat]
    exact (sat_bytes_read hs (off + i) (by omega)).2.1
  · have s0 := sat_bytes_write hs off (by omega) (v.extractLsb' 0 8)
    have s1 := sat_bytes_write s0 (off + 1) (by simp; omega) (v.extractLsb' 8 8)
    have s2 := sat_bytes_write s1 (off + 2) (by simp; omega) (v.extractLsb' 16 8)
    have s3 := sat_bytes_write s2 (off + 3) (by simp; omega) (v.extractLsb' 24 8)
    have e : splice bs off (leBytes 4 v) =
        (((bs.set off (v.extractLsb' 0 8)).set (off + 1) (v.extractLsb' 8 8)).set (off + 2)
          (v.extractLsb' 16 8)).set (off + 3) (v.extractLsb' 24 8) := by
      have l : leBytes 4 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
          v.extractLsb' 24 8] := by simp [leBytes, List.range_succ]
      rw [l]
      apply List.ext_getElem
      · simp [splice]; omega
      intro i h1 h2
      simp only [splice, List.getElem_set, List.getElem_append, List.length_take, List.length_append,
        List.length_cons, List.length_nil, List.getElem_take, List.getElem_drop]
      have hm : min off bs.length = off := by omega
      simp only [hm]
      by_cases c1 : i < off
      · rw [dif_pos (by omega), dif_pos c1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
      by_cases c2 : i < off + 4
      · rw [dif_pos (by omega), dif_neg c1]
        have : i = off ∨ i = off + 1 ∨ i = off + 2 ∨ i = off + 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · simp
      · rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        congr 1; omega
    rw [e]
    simp only [Memory.write32, BitVec.add_zero]
    simp only [← add_add_ofNat] at s1 s2 s3
    exact s3

/-! ## Access to the context -/

/-- A range of the context outside the public bytes. -/
def Sec (off len : Nat) : Prop := off + len ≤ 48 ∨ (64 ≤ off ∧ off + len ≤ 360) ∨
  (400 ≤ off ∧ off + len ≤ 448)

theorem pub_splice_sec (cb w : List (BitVec 8)) (off : Nat) (hl : cb.length = 448)
    (h : Sec off w.length) : ctxPubBytes (splice cb off w) = ctxPubBytes cb := by
  have hlen : off + w.length ≤ cb.length := by unfold Sec at h; omega
  have key : ∀ i, (48 ≤ i ∧ i < 64) ∨ (360 ≤ i ∧ i < 400) →
      (splice cb off w)[i]? = cb[i]? := by
    intro i hi
    unfold splice
    unfold Sec at h
    simp only [List.getElem?_append, List.length_append, List.length_take, List.getElem?_take,
      List.getElem?_drop]
    have : min off cb.length = off := by omega
    simp only [this]
    by_cases c : i < off
    · rw [if_pos (by omega), if_pos c, if_pos c]
    · rw [if_neg (by omega)]; congr 1; omega
  have part : ∀ a k, (48 ≤ a ∧ a + k ≤ 64) ∨ (360 ≤ a ∧ a + k ≤ 400) →
      ((splice cb off w).drop a).take k = (cb.drop a).take k := by
    intro a k hk
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, List.getElem?_drop]
    split
    · exact key _ (by omega)
    · rfl
  unfold ctxPubBytes
  rw [part 48 16 (by omega), part 360 40 (by omega)]

theorem pub_length (cb : List (BitVec 8)) (h : cb.length = 448) : (ctxPubBytes cb).length = 56 := by
  simp [ctxPubBytes, h]

theorem pub_get (cb : List (BitVec 8)) (h : cb.length = 448) (i : Nat) (hi : i < 56) :
    (ctxPubBytes cb).getD i 0 = cb.getD (if i < 16 then 48 + i else 344 + i) 0 := by
  unfold ctxPubBytes
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_take, List.length_drop,
    h, List.getElem?_take, List.getElem?_drop]
  by_cases c : i < 16
  · simp [c]
  · rw [if_neg (by omega), if_pos (by omega), if_neg c]
    congr 2; omega

theorem pub_uAt (cb : List (BitVec 8)) (h : cb.length = 448) (n off p : Nat)
    (hp : (p + n ≤ 16 ∧ off = 48 + p) ∨ (16 ≤ p ∧ p + n ≤ 56 ∧ off = 344 + p)) :
    uAt n cb off = uAt n (ctxPubBytes cb) p := by
  apply uAt_congr
  intro k hk
  rw [pub_get cb h _ (by omega)]
  rcases hp with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
  · rw [if_pos (by omega), Nat.add_assoc]
  · rw [if_neg (by omega), Nat.add_assoc]

/-- A store of public bytes at `off`, offset `p` of the public bytes. -/
theorem pub_splice_pub (cb w : List (BitVec 8)) (off p : Nat) (hl : cb.length = 448)
    (hp : (p + w.length ≤ 16 ∧ off = 48 + p) ∨
      (16 ≤ p ∧ p + w.length ≤ 56 ∧ off = 344 + p)) :
    ctxPubBytes (splice cb off w) = splice (ctxPubBytes cb) p w := by
  have hlen : off + w.length ≤ cb.length := by omega
  have l1 : (splice cb off w).length = 448 := by rw [splice_length _ _ _ hlen, hl]
  have lp := pub_length cb hl
  have l2 : (splice (ctxPubBytes cb) p w).length = 56 := by
    rw [splice_length _ _ _ (by omega), lp]
  have gs : ∀ (l : List (BitVec 8)) (o i : Nat), o + w.length ≤ l.length →
      (splice l o w).getD i 0 =
        if i < o then l.getD i 0 else if i < o + w.length then w.getD (i - o) 0 else l.getD i 0 := by
    intro l o i ho
    unfold splice
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
      List.length_take, List.getElem?_take, List.getElem?_drop]
    have : min o l.length = o := by omega
    simp only [this]
    by_cases c : i < o
    · rw [if_pos (by omega), if_pos c, if_pos c, if_pos c]
    · by_cases c2 : i < o + w.length
      · rw [if_pos c2, if_neg c, if_neg c, if_pos c2]
      · rw [if_neg c2, if_neg c, if_neg c2]; congr 2; omega
  apply List.ext_getElem (by rw [pub_length _ l1, l2])
  intro i h1 h2
  have hi : i < 56 := by omega
  have e : (ctxPubBytes (splice cb off w)).getD i 0 =
      (splice (ctxPubBytes cb) p w).getD i 0 := by
    rw [pub_get _ l1 i hi, gs _ _ _ hlen, gs _ _ _ (by omega), pub_get _ hl i hi]
    rcases hp with ⟨a, rfl⟩ | ⟨a, a2, rfl⟩
    · by_cases c : i < 16
      · simp only [if_pos c, show (48 + i < 48 + p) = (i < p) by simp,
          show (48 + i < 48 + p + w.length) = (i < p + w.length) by
            rw [Nat.add_assoc]; simp,
          show 48 + i - (48 + p) = i - p by omega]
      · simp only [if_neg c]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · by_cases c : i < 16
      · simp only [if_pos c]
        rw [if_pos (by omega), if_pos (by omega)]
      · simp only [if_neg c, show (344 + i < 344 + p) = (i < p) by simp,
          show (344 + i < 344 + p + w.length) = (i < p + w.length) by
            rw [Nat.add_assoc]; simp,
          show 344 + i - (344 + p) = i - p by omega]
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at e

section access
variable {b : Pm} {s : Sc} {pb stk : List (BitVec 8)} {m : Memory}

theorem Mem.ctxRead (h : Mem b s pb stk m) (off len : Nat) (hl : off + len ≤ 448) :
    m.canRead (b.c + BitVec.ofNat 64 off) len = true := by
  obtain ⟨cb, y, hc, _, _, h⟩ := h
  exact canRead_slice (readable_of_rw h) off len (by omega)

theorem Mem.ctxW8 (h : Mem b s pb stk m) (off : Nat) (hs : Sec off 1) :
    m.canWrite (b.c + BitVec.ofNat 64 off) 1 = true ∧
      ∀ v, Mem b s pb stk (m.write8 (b.c + BitVec.ofNat 64 off) v) := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := h
  have hl : off + 1 ≤ cb.length := by unfold Sec at hs; omega
  refine ⟨(sat_w8 h off hl 0#8).1, fun v => ?_⟩
  exact ⟨_, y, by rw [splice_length _ _ _ (by simpa using hl), hc],
    by rw [pub_splice_sec _ _ _ hc (by simpa using hs), hp], hy, (sat_w8 h off hl v).2⟩

theorem Mem.ctxW32 (h : Mem b s pb stk m) (off : Nat) (hs : Sec off 4) :
    m.canWrite (b.c + BitVec.ofNat 64 off) 4 = true ∧
      ∀ v, Mem b s pb stk (m.write32 (b.c + BitVec.ofNat 64 off) v) := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := h
  have hl : off + 4 ≤ cb.length := by unfold Sec at hs; omega
  refine ⟨(sat_w32 h off hl 0#32).1, fun v => ?_⟩
  exact ⟨_, y, by rw [splice_length _ _ _ (by rw [leBytes_length]; omega), hc],
    by rw [pub_splice_sec _ _ _ hc (by rw [leBytes_length]; exact hs), hp], hy,
    (sat_w32 h off hl v).2⟩

theorem Mem.ctxW64 (h : Mem b s pb stk m) (off : Nat) (hs : Sec off 8) :
    m.canWrite (b.c + BitVec.ofNat 64 off) 8 = true ∧
      ∀ v, Mem b s pb stk (m.write64 (b.c + BitVec.ofNat 64 off) v) := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := h
  have hl : off + 8 ≤ cb.length := by unfold Sec at hs; omega
  refine ⟨(sat_write64' h off hl 0#64).1, fun v => ?_⟩
  exact ⟨_, y, by rw [splice_length _ _ _ (by rw [unpack64_length]; omega), hc],
    by rw [pub_splice_sec _ _ _ hc (by rw [unpack64_length]; exact hs), hp], hy,
    (sat_write64' h off hl v).2⟩

theorem Mem.pubW64 (h : Mem b s pb stk m) (off p : Nat)
    (hp' : (p + 8 ≤ 16 ∧ off = 48 + p) ∨ (16 ≤ p ∧ p + 8 ≤ 56 ∧ off = 344 + p)) :
    m.canWrite (b.c + BitVec.ofNat 64 off) 8 = true ∧
      ∀ v, Mem b s (splice pb p (unpack64 v)) stk (m.write64 (b.c + BitVec.ofNat 64 off) v) := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := h
  have hl : off + 8 ≤ cb.length := by omega
  refine ⟨(sat_write64' h off hl 0#64).1, fun v => ?_⟩
  exact ⟨_, y, by rw [splice_length _ _ _ (by rw [unpack64_length]; omega), hc],
    by rw [pub_splice_pub _ _ off p hc (by rw [unpack64_length]; exact hp'), hp], hy,
    (sat_write64' h off hl v).2⟩

theorem Mem.pubW32 (h : Mem b s pb stk m) (off p : Nat)
    (hp' : (p + 4 ≤ 16 ∧ off = 48 + p) ∨ (16 ≤ p ∧ p + 4 ≤ 56 ∧ off = 344 + p)) :
    m.canWrite (b.c + BitVec.ofNat 64 off) 4 = true ∧
      ∀ v, Mem b s (splice pb p (leBytes 4 v)) stk (m.write32 (b.c + BitVec.ofNat 64 off) v) := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := h
  have hl : off + 4 ≤ cb.length := by omega
  refine ⟨(sat_w32 h off hl 0#32).1, fun v => ?_⟩
  exact ⟨_, y, by rw [splice_length _ _ _ (by rw [leBytes_length]; omega), hc],
    by rw [pub_splice_pub _ _ off p hc (by rw [leBytes_length]; exact hp'), hp], hy,
    (sat_w32 h off hl v).2⟩

/-- A load of a public 64-bit field. -/
theorem Mem.pubR64 (h : Mem b s pb stk m) (off p : Nat)
    (hp' : (p + 8 ≤ 16 ∧ off = 48 + p) ∨ (16 ≤ p ∧ p + 8 ≤ 56 ∧ off = 344 + p)) :
    m.canRead (b.c + BitVec.ofNat 64 off) 8 = true ∧
      (m.read64 (b.c + BitVec.ofNat 64 off)).toNat = uAt 8 pb p := by
  obtain ⟨cb, y, hc, hp, _, h⟩ := h
  have R := readable_of_rw h
  have hl : off + 8 ≤ cb.length := by omega
  refine ⟨canRead_slice R off 8 hl, ?_⟩
  rw [load64_at R off hl, ← hp]
  exact pub_uAt cb hc 8 off p hp'

/-- A load of a public 32-bit field. -/
theorem Mem.pubR32 (h : Mem b s pb stk m) (off p : Nat)
    (hp' : (p + 4 ≤ 16 ∧ off = 48 + p) ∨ (16 ≤ p ∧ p + 4 ≤ 56 ∧ off = 344 + p)) :
    m.canRead (b.c + BitVec.ofNat 64 off) 4 = true ∧
      (m.read32 (b.c + BitVec.ofNat 64 off)) = BitVec.ofNat 32 (uAt 4 pb p) := by
  obtain ⟨cb, y, hc, hp, _, h⟩ := h
  have R := readable_of_rw h
  have hl : off + 4 ≤ cb.length := by omega
  refine ⟨canRead_slice R off 4 hl, ?_⟩
  rw [← hp, ← pub_uAt cb hc 4 off p hp']
  have e : m.read32 (b.c + BitVec.ofNat 64 off) =
      (cb.getD (off + 3) 0) ++ (cb.getD (off + 2) 0) ++ (cb.getD (off + 1) 0) ++
        (cb.getD off 0) := by
    refine eq_of_bytes32 fun j hj => ?_
    rw [read32_of R off hl j hj]
    have g : ∀ (k : Nat) (hk : k < 4), cb.getD (off + k) 0 = cb[off + k]'(by omega) := fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have g0 : cb.getD off 0 = cb[off]'(by omega) := by simpa using g 0 (by omega)
    rw [g 3 (by omega), g 2 (by omega), g 1 (by omega), g0]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, show i < 8 from hi] <;> (try omega) <;>
        (interval_cases i <;> simp)
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have u : uAt 4 cb off = (cb.getD off 0).toNat + 256 * ((cb.getD (off + 1) 0).toNat +
      256 * ((cb.getD (off + 2) 0).toNat + 256 * (cb.getD (off + 3) 0).toNat)) := by
    simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil, Nat.add_zero]
    omega
  have b0 := (cb.getD off 0).isLt
  have b1 := (cb.getD (off + 1) 0).isLt
  have b2 := (cb.getD (off + 2) 0).isLt
  have b3 := (cb.getD (off + 3) 0).isLt
  rw [BitVec.toNat_ofNat, u]
  simp only [BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt b2, ← Nat.shiftLeft_add_eq_or_of_lt b1,
    ← Nat.shiftLeft_add_eq_or_of_lt b0]
  simp only [Nat.shiftLeft_eq]
  omega

/-! ## Access to the stack frame -/

theorem Mem.stkRead (h : Mem b s pb stk m) (off len : Nat) (hl : off + len ≤ stk.length) :
    m.canRead (b.fp + BitVec.ofNat 64 off) len = true := by
  obtain ⟨cb, y, _, _, _, h⟩ := h
  have h' : m ⊨ (b.fp ↦ₛ stk) ∗ ((b.c ↦ₛ cb) ∗ ioPost b.io b.inp b.out s.x y ∗
      bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by ac_rfl)
  exact canRead_slice (readable_of_rw h') off len hl

theorem Mem.stkR64 (h : Mem b s pb stk m) (off : Nat) (w : BitVec 64) (hl : off + 8 ≤ stk.length)
    (e : (stk.drop off).take 8 = unpack64 w) :
    m.read64 (b.fp + BitVec.ofNat 64 off) = w := by
  obtain ⟨cb, y, _, _, _, h⟩ := h
  have h' : m ⊨ (b.fp ↦ₛ stk) ∗ ((b.c ↦ₛ cb) ∗ ioPost b.io b.inp b.out s.x y ∗
      bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by ac_rfl)
  exact read64_word (readable_of_rw h') off w hl (by rw [e, unpack64_eq_leBytes])

theorem Mem.stkW64 (h : Mem b s pb stk m) (off : Nat) (hl : off + 8 ≤ stk.length) :
    m.canWrite (b.fp + BitVec.ofNat 64 off) 8 = true ∧
      ∀ v, Mem b s pb (splice stk off (unpack64 v))
        (m.write64 (b.fp + BitVec.ofNat 64 off) v) := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := h
  have h' : m ⊨ (b.fp ↦ₛ stk) ∗ ((b.c ↦ₛ cb) ∗ ioPost b.io b.inp b.out s.x y ∗
      bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat_write64' h' off hl 0#64).1, fun v => ?_⟩
  exact ⟨cb, y, hc, hp, hy, Satisfies.of_eq (sat_write64' h' off hl v).2 (by ac_rfl)⟩

theorem Mem.stkW32 (h : Mem b s pb stk m) (off : Nat) (hl : off + 4 ≤ stk.length) :
    m.canWrite (b.fp + BitVec.ofNat 64 off) 4 = true ∧
      ∀ v, Mem b s pb (splice stk off (leBytes 4 v))
        (m.write32 (b.fp + BitVec.ofNat 64 off) v) := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := h
  have h' : m ⊨ (b.fp ↦ₛ stk) ∗ ((b.c ↦ₛ cb) ∗ ioPost b.io b.inp b.out s.x y ∗
      bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat_w32 h' off hl 0#32).1, fun v => ?_⟩
  exact ⟨cb, y, hc, hp, hy, Satisfies.of_eq (sat_w32 h' off hl v).2 (by ac_rfl)⟩

/-! ## Access to the input and output buffers -/

/-- Either buffer, as one byte string. -/
theorem io_one (ok : Ok b s) {y : List (BitVec 8)} (hy : y.length = b.n) (isIn : Bool) :
    ∃ (z : List (BitVec 8)) (R : SepProp), z.length = b.n ∧
      ioPost b.io b.inp b.out s.x y =
        bytesIn (isIn && b.io == some true) (if isIn then b.inp else b.out) z ∗ R := by
  have hp := ok.place
  unfold io_place at hp
  cases h : b.io with
  | none =>
    refine ⟨y, emp, hy, ?_⟩
    have e : b.inp = b.out := hp h
    have : (if isIn = true then b.inp else b.out) = b.inp := by split <;> simp [e]
    rw [this, show (isIn && (none : Option Bool) == some true) = false by cases isIn <;> rfl,
      sepConj_emp]
    rfl
  | some ro =>
    cases isIn with
    | true =>
      refine ⟨s.x, b.out ↦ₛ y, ok.xl, ?_⟩
      rw [show (true && some ro == some true) = ro by cases ro <;> rfl]
      rfl
    | false =>
      refine ⟨y, bytesIn ro b.inp s.x, hy, ?_⟩
      show bytesIn ro b.inp s.x ∗ (b.out ↦ₛ y) = (b.out ↦ₛ y) ∗ bytesIn ro b.inp s.x
      exact sepConj_comm _ _

theorem Mem.inRead (h : Mem b s pb stk m) (ok : Ok b s) (off len : Nat) (hl : off + len ≤ b.n) :
    m.canRead (b.inp + BitVec.ofNat 64 off) len = true := by
  obtain ⟨cb, y, _, _, hy, h⟩ := h
  obtain ⟨z, R, hz, e⟩ := io_one ok hy true
  rw [e] at h
  simp only [if_true] at h
  have h' : m ⊨ bytesIn (true && b.io == some true) b.inp z ∗ (R ∗ (b.c ↦ₛ cb) ∗ (b.fp ↦ₛ stk) ∗
      bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by ac_rfl)
  exact canRead_slice (readable_of_bytesIn h') off len (by omega)

/-- A store into the output buffer, given what the store does to owned bytes. -/
theorem Mem.outStore (h : Mem b s pb stk m) (ok : Ok b s) (off len : Nat) (hl : off + len ≤ b.n)
    (new : List (BitVec 8)) (hn : new.length = len) (m' : Memory)
    (hw : ∀ (y : List (BitVec 8)) (F : SepProp), y.length = b.n → (m ⊨ (b.out ↦ₛ y) ∗ F) →
      m' ⊨ (b.out ↦ₛ splice y off new) ∗ F) : Mem b s pb stk m' := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := h
  refine ⟨cb, splice y off new, hc, hp, by rw [splice_length _ _ _ (by omega), hy], ?_⟩
  have key : ∀ (R : SepProp), (m ⊨ (b.out ↦ₛ y) ∗ R) → m' ⊨ (b.out ↦ₛ splice y off new) ∗ R :=
    fun R hr => hw y R hy hr
  have hpl := ok.place
  unfold io_place at hpl
  cases hio : b.io with
  | none =>
    rw [hio] at h
    have e : b.inp = b.out := hpl hio
    simp only [ioPost, e] at h ⊢
    have h' : m ⊨ (b.out ↦ₛ y) ∗ ((b.c ↦ₛ cb) ∗ (b.fp ↦ₛ stk) ∗
        bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by ac_rfl)
    exact Satisfies.of_eq (key _ h') (by ac_rfl)
  | some ro =>
    rw [hio] at h
    simp only [ioPost] at h ⊢
    have h' : m ⊨ (b.out ↦ₛ y) ∗ (bytesIn ro b.inp s.x ∗ (b.c ↦ₛ cb) ∗ (b.fp ↦ₛ stk) ∗
        bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by ac_rfl)
    exact Satisfies.of_eq (key _ h') (by ac_rfl)

theorem Mem.outPerm (h : Mem b s pb stk m) (ok : Ok b s) (off len : Nat) (hl : off + len ≤ b.n) :
    m.canWrite (b.out + BitVec.ofNat 64 off) len = true := by
  obtain ⟨cb, y, _, _, hy, h⟩ := h
  obtain ⟨z, R, hz, e⟩ := io_one ok hy false
  rw [e] at h
  have h' : m ⊨ (b.out ↦ₛ z) ∗ (R ∗ (b.c ↦ₛ cb) ∗ (b.fp ↦ₛ stk) ∗
      bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by
    simp only [Bool.false_and, Bool.false_eq_true, if_false, bytesIn_false]; ac_rfl)
  refine canWrite_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (sat_bytes_read h' (off + i) (by omega)).2.1

theorem Mem.outW8 (h : Mem b s pb stk m) (ok : Ok b s) (off : Nat) (hl : off + 1 ≤ b.n) :
    m.canWrite (b.out + BitVec.ofNat 64 off) 1 = true ∧
      ∀ v, Mem b s pb stk (m.write8 (b.out + BitVec.ofNat 64 off) v) :=
  ⟨h.outPerm ok off 1 hl, fun v => h.outStore ok off 1 hl [v] rfl _ fun _ _ hy hm =>
    (sat_w8 hm off (by omega) v).2⟩

theorem Mem.outW64 (h : Mem b s pb stk m) (ok : Ok b s) (off : Nat) (hl : off + 8 ≤ b.n) :
    m.canWrite (b.out + BitVec.ofNat 64 off) 8 = true ∧
      ∀ v, Mem b s pb stk (m.write64 (b.out + BitVec.ofNat 64 off) v) :=
  ⟨h.outPerm ok off 8 hl, fun v => h.outStore ok off 8 hl (unpack64 v) (unpack64_length v) _
    fun _ _ hy hm => (sat_write64' hm off (by omega) v).2⟩

end access

end AesGcmCtGcm.B
end

section
/-! # The calls of `gcm128.c` on two runs: `gcm_gmult_v8`, `gcm_ghash_v8`, `aes_v8_encrypt` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- The public part of a pair of runs: the stop conditions, the placement's hypotheses and the two
runs' secrets. -/
structure Two (b : Pm) (s1 s2 : Sc) (stop₁ stop₂ : State → Prop) : Prop where
  hc : StopCompat stop₁ stop₂
  env : EnvOk b.pl b.ex
  ok1 : Ok b s1
  ok2 : Ok b s2
  al : (b.fp &&& 0b1111#64) = 0#64

/-- The two runs go on, past the return of a call to `ret`, with `x19`–`x29` as before the call,
memories of the shape `Mem … pb stk`. -/
abbrev After (b : Pm) (s1 s2 : Sc) (stop₁ stop₂ : State → Prop) (ret : BitVec 64)
    (r1 r2 : BitVec 5 → BitVec 64) (pb stk1 stk2 : List (BitVec 8)) : Prop :=
  ∀ (c1 c2 : State) (t1 t2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128),
    c1.status = .Running → c2.status = .Running →
    (P b.pl b.ex).CodeLoaded m1 → (P b.pl b.ex).CodeLoaded m2 →
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → t1 k = r1 k) →
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → t2 k = r2 k) →
    Mem b s1 pb stk1 m1 → Mem b s2 pb stk2 m2 →
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 ret t1 b.fp ps1 m1 v1)
      (mkS c2 ret t2 b.fp ps2 m2 v2)

theorem argsEq_n {n : Nat} {c₁ c₂ : State} (hn : n ≤ 6)
    (h : ∀ k : BitVec 5, k = 0#5 ∨ k = 1#5 ∨ k = 2#5 ∨ k = 3#5 ∨ k = 4#5 ∨ k = 5#5 →
      k.toNat < n → c₁.regs.regs k = c₂.regs.regs k) : ArgsEq n c₁ c₂ := by
  intro k hk
  refine h k ?_ hk
  have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 := by
    omega
  rcases this with h | h | h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))

/-- A published contract used at a call from `mkS` states: each run gives the callee's
precondition beside a frame, and the continuation gets the callee's post. -/
theorem call_gen {α : Type} {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop}
    (T : Two b s1 s2 stop₁ stop₂) {name : String} {n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (h : ctPublicCallOk name n pre Pub Post) {c1 c2 : State} {ret : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128}
    (run1 : c1.status = .Running) (run2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (lr1 : r1 30#5 = ret) (lr2 : r2 30#5 = ret)
    (x1 x2 : α) (F1 F2 : SepProp) (hpub : Pub x1 x2)
    (args : ArgsEq n (mkS c1 (lib.fnAddr b.pl name) r1 b.fp ps1 m1 v1)
      (mkS c2 (lib.fnAddr b.pl name) r2 b.fp ps2 m2 v2))
    (p1 : m1 ⊨ pre b.pl x1 (mkS c1 (lib.fnAddr b.pl name) r1 b.fp ps1 m1 v1) ∗
      lib.dataInit b.pl ∗ F1)
    (p2 : m2 ⊨ pre b.pl x2 (mkS c2 (lib.fnAddr b.pl name) r2 b.fp ps2 m2 v2) ∗
      lib.dataInit b.pl ∗ F2)
    (k : ∀ (d1 d2 : State) (t1 t2 : BitVec 5 → BitVec 64) (qs1 qs2 : PState) (q1 q2 : Memory)
      (w1 w2 : BitVec 5 → BitVec 128),
      d1.status = .Running → d2.status = .Running →
      (P b.pl b.ex).CodeLoaded q1 → (P b.pl b.ex).CodeLoaded q2 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → t1 k = r1 k) →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → t2 k = r2 k) →
      Post b.pl x1 x2 (mkS c1 (lib.fnAddr b.pl name) r1 b.fp ps1 m1 v1)
        (mkS c2 (lib.fnAddr b.pl name) r2 b.fp ps2 m2 v2) F1 F2
        (mkS d1 ret t1 b.fp qs1 q1 w1) (mkS d2 ret t2 b.fp qs2 q2 w2) →
      ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS d1 ret t1 b.fp qs1 q1 w1)
        (mkS d2 ret t2 b.fp qs2 q2 w2)) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂
      (mkS c1 (lib.fnAddr b.pl name) r1 b.fp ps1 m1 v1)
      (mkS c2 (lib.fnAddr b.pl name) r2 b.fp ps2 m2 v2) := by
  refine h.2.2 b.pl b.ex T.env stop₁ stop₂ T.hc _ _ x1 x2 F1 F2
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, T.al, lr1.trans lr2.symm⟩ args hpub p1 p2 ?_
  intro f1 f2 R1 R2 hp
  have e : ∀ (f : State) (sp : BitVec 64) (pc : BitVec 64), f.pc = pc → f.sp = sp →
      mkS f pc f.regs.regs sp f.pstate f.mem f.vregs.regs = f := by
    intro f sp pc h1 h2; subst h1 h2; exact mkS_self f
  have e1 := e f1 b.fp ret (R1.pc.trans lr1) R1.sp
  have e2 := e f2 b.fp ret (R2.pc.trans lr2) R2.sp
  have := k f1 f2 f1.regs.regs f2.regs.regs f1.pstate f2.pstate f1.mem f2.mem f1.vregs.regs
    f2.vregs.regs R1.run R2.run R1.code R2.code R1.kept R2.kept (by rw [e1, e2]; exact hp)
  rwa [e1, e2] at this

section calls
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop} {c1 c2 : State} {ret : BitVec 64}
  {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
  {v1 v2 : BitVec 5 → BitVec 128} {pb stk1 stk2 : List (BitVec 8)}

/-- The context split around `Xi`, `Htable` and the first `L` bytes of `Xn`. -/
theorem ctx_hash (a : BitVec 64) (cb : List (BitVec 8)) (h : cb.length = 448) (L : Nat)
    (hL : L ≤ 48) : ∃ R : SepProp, ∀ w : List (BitVec 8), w.length = 16 →
      (a ↦ₛ splice cb 64 w) = ((a + 64#64) ↦ₛ w) ∗ ((a + 96#64) ↦ₛ (cb.drop 96).take 192) ∗
        ((a + 400#64) ↦ₛ (cb.drop 400).take L) ∗ R := by
  refine ⟨(a ↦ₛ cb.take 64) ∗ ((a + 80#64) ↦ₛ (cb.drop 80).take 16) ∗
    ((a + 288#64) ↦ₛ (cb.drop 288).take 112) ∗
    ((a + BitVec.ofNat 64 (400 + L)) ↦ₛ cb.drop (400 + L)), fun w hw => ?_⟩
  rw [join3 a cb w 64 16 (by omega) hw]
  have e1 : ((a + BitVec.ofNat 64 (64 + 16)) ↦ₛ cb.drop (64 + 16)) =
      ((a + 80#64) ↦ₛ (cb.drop 80).take 16) ∗ ((a + 96#64) ↦ₛ (cb.drop 96).take 192) ∗
      ((a + 288#64) ↦ₛ (cb.drop 288).take 112) ∗ ((a + 400#64) ↦ₛ (cb.drop 400).take L) ∗
      ((a + BitVec.ofNat 64 (400 + L)) ↦ₛ cb.drop (400 + L)) := by
    have s : ∀ (o k : Nat), o + k ≤ 448 → ((a + BitVec.ofNat 64 o) ↦ₛ cb.drop o) =
        ((a + BitVec.ofNat 64 o) ↦ₛ (cb.drop o).take k) ∗
        ((a + BitVec.ofNat 64 (o + k)) ↦ₛ cb.drop (o + k)) := by
      intro o k hk
      rw [pointsToBytes_split _ (cb.drop o) k (by simp; omega), List.drop_drop, add_add_ofNat]
    rw [show 64 + 16 = 80 from rfl, s 80 16 (by omega), show 80 + 16 = 96 from rfl,
      s 96 192 (by omega), show 96 + 192 = 288 from rfl, s 288 112 (by omega),
      show 288 + 112 = 400 from rfl, s 400 L (by omega)]
  rw [e1]
  show ((a ↦ₛ cb.take 64) ∗ ((a + 64#64) ↦ₛ w) ∗ _) = _
  ac_rfl

/-- `gcm_gmult_v8(Xi, Htable)`. -/
theorem call_gmult (T : Two b s1 s2 stop₁ stop₂)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (lr1 : r1 30#5 = ret) (lr2 : r2 30#5 = ret)
    (a10 : r1 0#5 = b.c + 64#64) (a20 : r2 0#5 = b.c + 64#64)
    (a11 : r1 1#5 = b.c + 96#64) (a21 : r2 1#5 = b.c + 96#64)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2)
    (k : After b s1 s2 stop₁ stop₂ ret r1 r2 pb stk1 stk2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂
      (mkS c1 (lib.fnAddr b.pl "gcm_gmult_v8") r1 b.fp ps1 m1 v1)
      (mkS c2 (lib.fnAddr b.pl "gcm_gmult_v8") r2 b.fp ps2 m2 v2) := by
  obtain ⟨cb1, y1, hc1, hp1, hy1, h1⟩ := M1
  obtain ⟨cb2, y2, hc2, hp2, hy2, h2⟩ := M2
  obtain ⟨R1, e1⟩ := ctx_hash b.c cb1 hc1 0 (by omega)
  obtain ⟨R2, e2⟩ := ctx_hash b.c cb2 hc2 0 (by omega)
  have s1' := e1 ((cb1.drop 64).take 16) (sl_len _ _ _ (by omega))
  have s2' := e2 ((cb2.drop 64).take 16) (sl_len _ _ _ (by omega))
  rw [splice_self _ _ _ (by omega)] at s1' s2'
  refine call_gen T AesGcmDebianCt.ctPublicCallOk_gcm_gmult_v8 run1 run2 C1 C2 lr1 lr2
    (false, (cb1.drop 64).take 16, (cb1.drop 96).take 192)
    (false, (cb2.drop 64).take 16, (cb2.drop 96).take 192)
    (((b.c + 400#64) ↦ₛ (cb1.drop 400).take 0) ∗ R1 ∗ (b.fp ↦ₛ stk1) ∗
      ioPost b.io b.inp b.out s1.x y1 ∗ bytesIn b.roK b.kp s1.ks ∗ s1.F)
    (((b.c + 400#64) ↦ₛ (cb2.drop 400).take 0) ∗ R2 ∗ (b.fp ↦ₛ stk2) ∗
      ioPost b.io b.inp b.out s2.x y2 ∗ bytesIn b.roK b.kp s2.ks ∗ s2.F)
    rfl (argsEq_n (by omega) fun k hk hlt => ?_) ?_ ?_ ?_
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a10.trans a20.symm
    · exact a11.trans a21.symm
    all_goals exact absurd hlt (by decide)
  · unfold gmultPre; dsimp only
    rw [show ∀ m r, (mkS c1 m r b.fp ps1 m1 v1).readReg64 .x0 = r 0#5 from fun _ _ => rfl,
      show ∀ m r, (mkS c1 m r b.fp ps1 m1 v1).readReg64 .x1 = r 1#5 from fun _ _ => rfl, a10, a11,
      sepConj_assoc, sat_pure_sep]
    refine ⟨⟨sl_len _ _ _ (by omega), sl_len _ _ _ (by omega)⟩, ?_⟩
    rw [s1'] at h1
    simp only [bytesIn_false]
    exact Satisfies.of_eq h1 (by ac_rfl)
  · unfold gmultPre; dsimp only
    rw [show ∀ m r, (mkS c2 m r b.fp ps2 m2 v2).readReg64 .x0 = r 0#5 from fun _ _ => rfl,
      show ∀ m r, (mkS c2 m r b.fp ps2 m2 v2).readReg64 .x1 = r 1#5 from fun _ _ => rfl, a20, a21,
      sepConj_assoc, sat_pure_sep]
    refine ⟨⟨sl_len _ _ _ (by omega), sl_len _ _ _ (by omega)⟩, ?_⟩
    rw [s2'] at h2
    simp only [bytesIn_false]
    exact Satisfies.of_eq h2 (by ac_rfl)
  intro d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1 G2 K1 K2 hpost
  simp only [gmultPost, Returns,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x0 = r 0#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x1 = r 1#5 from
      fun _ _ _ _ _ _ => rfl, a10, a11, a20, a21, bytesIn_false, mkS_mem] at hpost
  obtain ⟨⟨z1, hz1, Q1⟩, ⟨z2, hz2, Q2⟩⟩ := hpost
  refine k d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1 G2 K1 K2
    ⟨splice cb1 64 z1, y1, by rw [splice_length _ _ _ (by omega), hc1],
      by rw [pub_splice_sec _ _ _ hc1 (by unfold Sec; omega), hp1], hy1, ?_⟩
    ⟨splice cb2 64 z2, y2, by rw [splice_length _ _ _ (by omega), hc2],
      by rw [pub_splice_sec _ _ _ hc2 (by unfold Sec; omega), hp2], hy2, ?_⟩
  · rw [e1 z1 hz1]
    exact Satisfies.of_eq Q1 (by ac_rfl)
  · rw [e2 z2 hz2]
    exact Satisfies.of_eq Q2 (by ac_rfl)

/-- `gcm_ghash_v8(Xi, Htable, Xn, len)`: the pending bytes in the context. -/
theorem call_ghashXn (T : Two b s1 s2 stop₁ stop₂)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (lr1 : r1 30#5 = ret) (lr2 : r2 30#5 = ret)
    (L : Nat) (hL0 : 16 ≤ L) (hL : L ≤ 48) (hL16 : L % 16 = 0)
    (a10 : r1 0#5 = b.c + 64#64) (a20 : r2 0#5 = b.c + 64#64)
    (a11 : r1 1#5 = b.c + 96#64) (a21 : r2 1#5 = b.c + 96#64)
    (a12 : r1 2#5 = b.c + 400#64) (a22 : r2 2#5 = b.c + 400#64)
    (a13 : r1 3#5 = BitVec.ofNat 64 L) (a23 : r2 3#5 = BitVec.ofNat 64 L)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2)
    (k : After b s1 s2 stop₁ stop₂ ret r1 r2 pb stk1 stk2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂
      (mkS c1 (lib.fnAddr b.pl "gcm_ghash_v8") r1 b.fp ps1 m1 v1)
      (mkS c2 (lib.fnAddr b.pl "gcm_ghash_v8") r2 b.fp ps2 m2 v2) := by
  obtain ⟨cb1, y1, hc1, hp1, hy1, h1⟩ := M1
  obtain ⟨cb2, y2, hc2, hp2, hy2, h2⟩ := M2
  obtain ⟨R1, e1⟩ := ctx_hash b.c cb1 hc1 L hL
  obtain ⟨R2, e2⟩ := ctx_hash b.c cb2 hc2 L hL
  have s1' := e1 ((cb1.drop 64).take 16) (sl_len _ _ _ (by omega))
  have s2' := e2 ((cb2.drop 64).take 16) (sl_len _ _ _ (by omega))
  rw [splice_self _ _ _ (by omega)] at s1' s2'
  have n3 : (BitVec.ofNat 64 L).toNat = L := by rw [BitVec.toNat_ofNat]; omega
  have pre : ∀ (c : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (xi ht mm : List (BitVec 8)) (F : SepProp),
      r 0#5 = b.c + 64#64 → r 1#5 = b.c + 96#64 → r 2#5 = b.c + 400#64 →
      r 3#5 = BitVec.ofNat 64 L → xi.length = 16 → ht.length = 192 → mm.length = L →
      (m ⊨ ((b.c + 64#64) ↦ₛ xi) ∗ ((b.c + 96#64) ↦ₛ ht) ∗ ((b.c + 400#64) ↦ₛ mm) ∗
        lib.dataInit b.pl ∗ F) →
      m ⊨ ghashPre b.pl (false, false, xi, ht, mm)
        (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v) ∗ lib.dataInit b.pl ∗ F := by
    intro c r ps m v xi ht mm F h0 h1 h2 h3 lx lh lm hm
    unfold ghashPre; dsimp only
    rw [show (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v).readReg64 .x0 = r 0#5 from rfl,
      show (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v).readReg64 .x1 = r 1#5 from rfl,
      show (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v).readReg64 .x2 = r 2#5 from rfl,
      show (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v).readReg64 .x3 = r 3#5 from rfl,
      h0, h1, h2, h3, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨lx, lh, by rw [n3, lm], by omega, by omega⟩, ?_⟩
    simp only [bytesIn_false]
    exact Satisfies.of_eq hm (by ac_rfl)
  refine call_gen T AesGcmDebianCt.ctPublicCallOk_gcm_ghash_v8 run1 run2 C1 C2 lr1 lr2
    (false, false, (cb1.drop 64).take 16, (cb1.drop 96).take 192, (cb1.drop 400).take L)
    (false, false, (cb2.drop 64).take 16, (cb2.drop 96).take 192, (cb2.drop 400).take L)
    (R1 ∗ (b.fp ↦ₛ stk1) ∗ ioPost b.io b.inp b.out s1.x y1 ∗ bytesIn b.roK b.kp s1.ks ∗ s1.F)
    (R2 ∗ (b.fp ↦ₛ stk2) ∗ ioPost b.io b.inp b.out s2.x y2 ∗ bytesIn b.roK b.kp s2.ks ∗ s2.F)
    ⟨rfl, rfl⟩ (argsEq_n (by omega) fun k hk hlt => ?_)
    (pre _ _ _ _ _ _ _ _ _ a10 a11 a12 a13 (sl_len _ _ _ (by omega)) (sl_len _ _ _ (by omega))
      (sl_len _ _ _ (by omega)) (by rw [s1'] at h1; exact Satisfies.of_eq h1 (by ac_rfl)))
    (pre _ _ _ _ _ _ _ _ _ a20 a21 a22 a23 (sl_len _ _ _ (by omega)) (sl_len _ _ _ (by omega))
      (sl_len _ _ _ (by omega)) (by rw [s2'] at h2; exact Satisfies.of_eq h2 (by ac_rfl))) ?_
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a10.trans a20.symm
    · exact a11.trans a21.symm
    · exact a12.trans a22.symm
    · exact a13.trans a23.symm
    all_goals exact absurd hlt (by decide)
  intro d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1 G2 K1 K2 hpost
  simp only [ghashPost, Returns,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x0 = r 0#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x1 = r 1#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x2 = r 2#5 from
      fun _ _ _ _ _ _ => rfl, a10, a11, a12, a20, a21, a22, bytesIn_false, mkS_mem] at hpost
  obtain ⟨⟨z1, hz1, Q1⟩, ⟨z2, hz2, Q2⟩⟩ := hpost
  refine k d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1 G2 K1 K2
    ⟨splice cb1 64 z1, y1, by rw [splice_length _ _ _ (by omega), hc1],
      by rw [pub_splice_sec _ _ _ hc1 (by unfold Sec; omega), hp1], hy1, ?_⟩
    ⟨splice cb2 64 z2, y2, by rw [splice_length _ _ _ (by omega), hc2],
      by rw [pub_splice_sec _ _ _ hc2 (by unfold Sec; omega), hp2], hy2, ?_⟩
  · rw [e1 z1 hz1]
    exact Satisfies.of_eq Q1 (by ac_rfl)
  · rw [e2 z2 hz2]
    exact Satisfies.of_eq Q2 (by ac_rfl)

/-- `gcm_ghash_v8(Xi, Htable, buf + off, len)`: bytes of the input (`isIn`) or of the output. -/
theorem call_ghashBuf (T : Two b s1 s2 stop₁ stop₂)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (lr1 : r1 30#5 = ret) (lr2 : r2 30#5 = ret)
    (isIn : Bool) (off L : Nat) (hL0 : 16 ≤ L) (hL : off + L ≤ b.n) (hL16 : L % 16 = 0)
    (a10 : r1 0#5 = b.c + 64#64) (a20 : r2 0#5 = b.c + 64#64)
    (a11 : r1 1#5 = b.c + 96#64) (a21 : r2 1#5 = b.c + 96#64)
    (a12 : r1 2#5 = (if isIn then b.inp else b.out) + BitVec.ofNat 64 off)
    (a22 : r2 2#5 = (if isIn then b.inp else b.out) + BitVec.ofNat 64 off)
    (a13 : r1 3#5 = BitVec.ofNat 64 L) (a23 : r2 3#5 = BitVec.ofNat 64 L)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2)
    (k : After b s1 s2 stop₁ stop₂ ret r1 r2 pb stk1 stk2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂
      (mkS c1 (lib.fnAddr b.pl "gcm_ghash_v8") r1 b.fp ps1 m1 v1)
      (mkS c2 (lib.fnAddr b.pl "gcm_ghash_v8") r2 b.fp ps2 m2 v2) := by
  obtain ⟨cb1, y1, hc1, hp1, hy1, h1⟩ := M1
  obtain ⟨cb2, y2, hc2, hp2, hy2, h2⟩ := M2
  obtain ⟨R1, e1⟩ := ctx_hash b.c cb1 hc1 0 (by omega)
  obtain ⟨R2, e2⟩ := ctx_hash b.c cb2 hc2 0 (by omega)
  have s1' := e1 ((cb1.drop 64).take 16) (sl_len _ _ _ (by omega))
  have s2' := e2 ((cb2.drop 64).take 16) (sl_len _ _ _ (by omega))
  rw [splice_self _ _ _ (by omega)] at s1' s2'
  obtain ⟨z1, I1, hz1, i1⟩ := io_one T.ok1 hy1 isIn
  obtain ⟨z2, I2, hz2, i2⟩ := io_one T.ok2 hy2 isIn
  have n3 : (BitVec.ofNat 64 L).toNat = L := by
    have := T.ok1.nlt
    rw [BitVec.toNat_ofNat]; omega
  generalize hro : (isIn && b.io == some true) = ro at i1 i2
  generalize hbase : (if isIn = true then b.inp else b.out) = base at i1 i2 a12 a22
  have c1' := bytesIn_cut3 ro base z1 off L (by omega)
  have c2' := bytesIn_cut3 ro base z2 off L (by omega)
  have pre : ∀ (c : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (xi ht mm : List (BitVec 8)) (F : SepProp),
      r 0#5 = b.c + 64#64 → r 1#5 = b.c + 96#64 → r 2#5 = base + BitVec.ofNat 64 off →
      r 3#5 = BitVec.ofNat 64 L → xi.length = 16 → ht.length = 192 → mm.length = L →
      (m ⊨ ((b.c + 64#64) ↦ₛ xi) ∗ ((b.c + 96#64) ↦ₛ ht) ∗
        bytesIn ro (base + BitVec.ofNat 64 off) mm ∗ lib.dataInit b.pl ∗ F) →
      m ⊨ ghashPre b.pl (false, ro, xi, ht, mm)
        (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v) ∗ lib.dataInit b.pl ∗ F := by
    intro c r ps m v xi ht mm F h0 h1 h2 h3 lx lh lm hm
    unfold ghashPre; dsimp only
    rw [show (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v).readReg64 .x0 = r 0#5 from rfl,
      show (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v).readReg64 .x1 = r 1#5 from rfl,
      show (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v).readReg64 .x2 = r 2#5 from rfl,
      show (mkS c (lib.fnAddr b.pl "gcm_ghash_v8") r b.fp ps m v).readReg64 .x3 = r 3#5 from rfl,
      h0, h1, h2, h3, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨lx, lh, by rw [n3, lm], by omega, by omega⟩, ?_⟩
    simp only [bytesIn_false]
    exact Satisfies.of_eq hm (by ac_rfl)
  refine call_gen T AesGcmDebianCt.ctPublicCallOk_gcm_ghash_v8 run1 run2 C1 C2 lr1 lr2
    (false, ro, (cb1.drop 64).take 16, (cb1.drop 96).take 192, (z1.drop off).take L)
    (false, ro, (cb2.drop 64).take 16, (cb2.drop 96).take 192, (z2.drop off).take L)
    (((b.c + 400#64) ↦ₛ (cb1.drop 400).take 0) ∗ R1 ∗ (b.fp ↦ₛ stk1) ∗
      bytesIn ro base (z1.take off) ∗
      bytesIn ro (base + BitVec.ofNat 64 (off + L)) (z1.drop (off + L)) ∗ I1 ∗
      bytesIn b.roK b.kp s1.ks ∗ s1.F)
    (((b.c + 400#64) ↦ₛ (cb2.drop 400).take 0) ∗ R2 ∗ (b.fp ↦ₛ stk2) ∗
      bytesIn ro base (z2.take off) ∗
      bytesIn ro (base + BitVec.ofNat 64 (off + L)) (z2.drop (off + L)) ∗ I2 ∗
      bytesIn b.roK b.kp s2.ks ∗ s2.F)
    ⟨rfl, rfl⟩ (argsEq_n (by omega) fun k hk hlt => ?_)
    (pre _ _ _ _ _ _ _ _ _ a10 a11 a12 a13 (sl_len _ _ _ (by omega)) (sl_len _ _ _ (by omega))
      (sl_len _ _ _ (by omega)) (by
        rw [s1', i1, c1'] at h1; exact Satisfies.of_eq h1 (by ac_rfl)))
    (pre _ _ _ _ _ _ _ _ _ a20 a21 a22 a23 (sl_len _ _ _ (by omega)) (sl_len _ _ _ (by omega))
      (sl_len _ _ _ (by omega)) (by
        rw [s2', i2, c2'] at h2; exact Satisfies.of_eq h2 (by ac_rfl))) ?_
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a10.trans a20.symm
    · exact a11.trans a21.symm
    · exact a12.trans a22.symm
    · exact a13.trans a23.symm
    all_goals exact absurd hlt (by decide)
  intro d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1 G2 K1 K2 hpost
  simp only [ghashPost, Returns,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x0 = r 0#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x1 = r 1#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x2 = r 2#5 from
      fun _ _ _ _ _ _ => rfl, a10, a11, a12, a20, a21, a22, bytesIn_false, mkS_mem] at hpost
  obtain ⟨⟨u1, hu1, Q1⟩, ⟨u2, hu2, Q2⟩⟩ := hpost
  refine k d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1 G2 K1 K2
    ⟨splice cb1 64 u1, y1, by rw [splice_length _ _ _ (by omega), hc1],
      by rw [pub_splice_sec _ _ _ hc1 (by unfold Sec; omega), hp1], hy1, ?_⟩
    ⟨splice cb2 64 u2, y2, by rw [splice_length _ _ _ (by omega), hc2],
      by rw [pub_splice_sec _ _ _ hc2 (by unfold Sec; omega), hp2], hy2, ?_⟩
  · rw [e1 u1 hu1, i1, c1']
    exact Satisfies.of_eq Q1 (by ac_rfl)
  · rw [e2 u2 hu2, i2, c2']
    exact Satisfies.of_eq Q2 (by ac_rfl)

/-- `aes_v8_encrypt(Yi, EKi, key)`. -/
theorem call_block (T : Two b s1 s2 stop₁ stop₂)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (lr1 : r1 30#5 = ret) (lr2 : r2 30#5 = ret)
    (a10 : r1 0#5 = b.c) (a20 : r2 0#5 = b.c)
    (a11 : r1 1#5 = b.c + 16#64) (a21 : r2 1#5 = b.c + 16#64)
    (a12 : r1 2#5 = b.kp) (a22 : r2 2#5 = b.kp)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2)
    (k : After b s1 s2 stop₁ stop₂ ret r1 r2 pb stk1 stk2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂
      (mkS c1 (lib.fnAddr b.pl "aes_v8_encrypt") r1 b.fp ps1 m1 v1)
      (mkS c2 (lib.fnAddr b.pl "aes_v8_encrypt") r2 b.fp ps2 m2 v2) := by
  obtain ⟨cb1, y1, hc1, hp1, hy1, h1⟩ := M1
  obtain ⟨cb2, y2, hc2, hp2, hy2, h2⟩ := M2
  have split : ∀ (cb : List (BitVec 8)), cb.length = 448 → ∀ w : List (BitVec 8), w.length = 16 →
      (b.c ↦ₛ splice cb 16 w) = (b.c ↦ₛ cb.take 16) ∗ ((b.c + 16#64) ↦ₛ w) ∗
        ((b.c + 32#64) ↦ₛ cb.drop 32) := fun cb hc w hw => join3 b.c cb w 16 16 (by omega) hw
  have s1' := split cb1 hc1 ((cb1.drop 16).take 16) (sl_len _ _ _ (by omega))
  have s2' := split cb2 hc2 ((cb2.drop 16).take 16) (sl_len _ _ _ (by omega))
  rw [splice_self _ _ _ (by omega)] at s1' s2'
  have pre : ∀ (c : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (ks p o : List (BitVec 8)) (F : SepProp),
      r 0#5 = b.c → r 1#5 = b.c + 16#64 → r 2#5 = b.kp → KsOk ks → p.length = 16 →
      o.length = 16 →
      (m ⊨ (b.c ↦ₛ p) ∗ ((b.c + 16#64) ↦ₛ o) ∗ bytesIn b.roK b.kp ks ∗ lib.dataInit b.pl ∗ F) →
      m ⊨ encryptPre b.pl (some false, b.roK, ks, p, o)
        (mkS c (lib.fnAddr b.pl "aes_v8_encrypt") r b.fp ps m v) ∗ lib.dataInit b.pl ∗ F := by
    intro c r ps m v ks p o F h0 h1 h2 hk lp lo hm
    unfold encryptPre ioPre; dsimp only
    simp only [
      show (mkS c (lib.fnAddr b.pl "aes_v8_encrypt") r b.fp ps m v).readReg64 .x0 = r 0#5 from rfl,
      show (mkS c (lib.fnAddr b.pl "aes_v8_encrypt") r b.fp ps m v).readReg64 .x1 = r 1#5 from rfl,
      show (mkS c (lib.fnAddr b.pl "aes_v8_encrypt") r b.fp ps m v).readReg64 .x2 = r 2#5 from rfl,
      h0, h1, h2, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hk, lp, lo⟩, ?_⟩
    simp only [bytesIn_false]
    exact Satisfies.of_eq hm (by ac_rfl)
  refine call_gen T AesGcmDebianCt.ctPublicCallOk_aes_v8_encrypt run1 run2 C1 C2 lr1 lr2
    (some false, b.roK, s1.ks, cb1.take 16, (cb1.drop 16).take 16)
    (some false, b.roK, s2.ks, cb2.take 16, (cb2.drop 16).take 16)
    (((b.c + 32#64) ↦ₛ cb1.drop 32) ∗ (b.fp ↦ₛ stk1) ∗ ioPost b.io b.inp b.out s1.x y1 ∗ s1.F)
    (((b.c + 32#64) ↦ₛ cb2.drop 32) ∗ (b.fp ↦ₛ stk2) ∗ ioPost b.io b.inp b.out s2.x y2 ∗ s2.F)
    ⟨rfl, rfl, T.ok1.rounds.trans T.ok2.rounds.symm⟩ (argsEq_n (by omega) fun k hk hlt => ?_)
    (pre _ _ _ _ _ _ _ _ _ a10 a11 a12 T.ok1.ks (by simp; omega) (sl_len _ _ _ (by omega))
      (by rw [s1'] at h1; exact Satisfies.of_eq h1 (by ac_rfl)))
    (pre _ _ _ _ _ _ _ _ _ a20 a21 a22 T.ok2.ks (by simp; omega) (sl_len _ _ _ (by omega))
      (by rw [s2'] at h2; exact Satisfies.of_eq h2 (by ac_rfl))) ?_
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a10.trans a20.symm
    · exact a11.trans a21.symm
    · exact a12.trans a22.symm
    all_goals exact absurd hlt (by decide)
  intro d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1 G2 K1 K2 hpost
  simp only [encryptPost, encryptRet, Returns, ioPost,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x0 = r 0#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x1 = r 1#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x2 = r 2#5 from
      fun _ _ _ _ _ _ => rfl, a10, a11, a12, a20, a21, a22, bytesIn_false, mkS_mem] at hpost
  obtain ⟨⟨u1, hu1, Q1⟩, ⟨u2, hu2, Q2⟩⟩ := hpost
  refine k d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1 G2 K1 K2
    ⟨splice cb1 16 u1, y1, by rw [splice_length _ _ _ (by omega), hc1],
      by rw [pub_splice_sec _ _ _ hc1 (by unfold Sec; omega), hp1], hy1, ?_⟩
    ⟨splice cb2 16 u2, y2, by rw [splice_length _ _ _ (by omega), hc2],
      by rw [pub_splice_sec _ _ _ hc2 (by unfold Sec; omega), hp2], hy2, ?_⟩
  · rw [split cb1 hc1 u1 hu1]
    exact Satisfies.of_eq Q1 (by unfold ioPost; ac_rfl)
  · rw [split cb2 hc2 u2 hu2]
    exact Satisfies.of_eq Q2 (by unfold ioPost; ac_rfl)

end calls

end AesGcmCtGcm.B
end

section
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

/-! ## `Good` per instruction shape -/

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

end AesGcmCtFw
end

section
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

/-! ## The signed conditions after `cmp a, b` -/

end AesGcmCtFw
end

section
/-! # Two runs through a straight-line block

`PEq s₁ s₂`: equal `pc`, `sp`, general registers and flags. For the instructions this kernel
executes (`pubOk`), `PEq` states leak the same values and stay `PEq`: no instruction moves memory or
vector contents into a general register or the flags. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

end AesGcmCtFw
end

section
/-! # The block rule

Two runs in `PEq` states, both permitted to run the block `is` (`chain`), reveal the same
observations through it and are again `PEq` after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

section
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}

end
end AesGcmCtFw
end

section
/-! # Computed side conditions of the straight-line blocks

* `checkSeg`: every access of a block lies in one of the given regions, relative to the base
  registers (computed from the instruction list), so the block is permitted (`chain_fast`).
* `runI_regs`: a register no instruction writes is unchanged.
* `runI_filter`: registers, `sp` and flags after a block are those after its non-vector
  instructions.
* `slice_sub`: a part of a code slice. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage

/-! ## Register frames -/

/-! ## Permissions of a block -/

/-! ## Slices -/

end AesGcmCtFw
end

section
/-! # Walking both runs: addresses, code, the public fields and the stack slots -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Addresses and code -/

/-- The address of instruction `k` of the code at text offset `F`. -/
def A (pl : Placement) (F k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

theorem A4 (pl : Placement) (F k : Nat) : A pl F k + 4#64 = A pl F (k + 1) := by
  unfold A
  rw [pc4]; rfl

/-- A branch inside a piece of code. -/
theorem br (pl : Placement) (G k j : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (4 * k) + off = BitVec.ofNat 64 (4 * j)) :
    A pl G k + off = A pl G j := by
  unfold A
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, h]

/-- The words `W` are the text at offset `F`, with no relocation. -/
structure Cd (F : Nat) (W : List (BitVec 32)) : Prop where
  S : Slice F W
  al : F % 4 = 0
  len : F + 4 * W.length ≤ 67272
  rel : (opensslDebianAesGcmCtText.relocs.all fun r =>
    decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true

section go
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop} {F : Nat} {W : List (BitVec 32)}

/-- Both runs execute instruction `k` of the code. -/
theorem go (T : Two b s1 s2 stop₁ stop₂) (C : Cd F W) (k : Nat) {c1 c2 t1 t2 : State}
    {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (e1 : execInstWithSvc (evalSvc (P b.pl b.ex).svc) i
      (mkS c1 (A b.pl F k) r1 sp ps1 m1 v1) = t1)
    (e2 : execInstWithSvc (evalSvc (P b.pl b.ex).svc) i
      (mkS c2 (A b.pl F k) r2 sp ps2 m2 v2) = t2)
    (hl : leakedValues i (mkS c1 (A b.pl F k) r1 sp ps1 m1 v1) =
      leakedValues i (mkS c2 (A b.pl F k) r2 sp ps2 m2 v2))
    (hf : (W[k]?).bind decode = some i)
    (g1 : c1.status = .Running) (g2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (h : (P b.pl b.ex).CodeLoaded t1.mem → (P b.pl b.ex).CodeLoaded t2.mem →
      ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ t1 t2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 (A b.pl F k) r1 sp ps1 m1 v1)
      (mkS c2 (A b.pl F k) r2 sp ps2 m2 v2) :=
  two T.hc e1 e2 hl
    (fun m hm => ft (placeable T.env) C.S C.al C.len C.rel k hf m hm) g1 g2 C1 C2 h

end go

/-! ## The public fields -/

/-- What the context's public bytes must say for the calls and for `CtxOk` at the end. -/
structure PbOk (pl : Placement) (kp : BitVec 64) (pb : List (BitVec 8)) : Prop where
  len : pb.length = 56
  ghash : uAt 8 pb 16 = (lib.fnAddr pl "gcm_ghash_v8").toNat
  gmult : uAt 8 pb 24 = (lib.fnAddr pl "gcm_gmult_v8").toNat
  enc : uAt 8 pb 40 = (lib.fnAddr pl "aes_v8_encrypt").toNat
  key : uAt 8 pb 48 = kp.toNat
  mres : uAt 4 pb 32 < 48
  ares : uAt 4 pb 36 < 16

theorem uAt_splice_out (n : Nat) (pb w : List (BitVec 8)) (p o : Nat) (h : p + w.length ≤ pb.length)
    (hd : o + n ≤ p ∨ p + w.length ≤ o) : uAt n (splice pb p w) o = uAt n pb o := by
  apply uAt_congr
  intro k hk
  unfold splice
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_take, List.getElem?_take, List.getElem?_drop]
  have : min p pb.length = p := by omega
  simp only [this]
  by_cases c : o + k < p
  · rw [if_pos (by omega), if_pos c, if_pos c]
  · rw [if_neg (by omega)]; congr 2; omega

theorem uAt4_splice_same (pb : List (BitVec 8)) (p : Nat) (h : p + 4 ≤ pb.length)
    (v : BitVec 32) : uAt 4 (splice pb p (leBytes 4 v)) p = v.toNat := by
  have l : leBytes 4 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8] := by simp [leBytes, List.range_succ]
  have e : uAt 4 (splice pb p (leBytes 4 v)) p = uAt 4 (leBytes 4 v) 0 := by
    apply uAt_congr
    intro k hk
    unfold splice
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
      List.length_take, leBytes_length, Nat.zero_add]
    have : min p pb.length = p := by omega
    simp only [this]
    rw [if_pos (by omega), if_neg (by omega), show p + k - p = k by omega]
  rw [e, l]
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil, Nat.zero_add,
    List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-- The store of `len.msg`. -/
theorem PbOk.len64 {pl : Placement} {kp : BitVec 64} {pb : List (BitVec 8)} (h : PbOk pl kp pb)
    (v : BitVec 64) : PbOk pl kp (splice pb 8 (unpack64 v)) := by
  have hl : 8 + (unpack64 v).length ≤ pb.length := by rw [unpack64_length, h.len]; omega
  have u : ∀ n o, 16 ≤ o → uAt n (splice pb 8 (unpack64 v)) o = uAt n pb o := fun n o ho =>
    uAt_splice_out n pb _ 8 o hl (by rw [unpack64_length]; omega)
  exact ⟨by rw [splice_length _ _ _ hl, h.len], by rw [u 8 16 (by omega)]; exact h.ghash,
    by rw [u 8 24 (by omega)]; exact h.gmult, by rw [u 8 40 (by omega)]; exact h.enc,
    by rw [u 8 48 (by omega)]; exact h.key, by rw [u 4 32 (by omega)]; exact h.mres,
    by rw [u 4 36 (by omega)]; exact h.ares⟩

/-- The store of `mres`. -/
theorem PbOk.mres32 {pl : Placement} {kp : BitVec 64} {pb : List (BitVec 8)} (h : PbOk pl kp pb)
    (v : BitVec 32) (hv : v.toNat < 48) : PbOk pl kp (splice pb 32 (leBytes 4 v)) := by
  have hl : 32 + (leBytes 4 v).length ≤ pb.length := by rw [leBytes_length, h.len]; omega
  have u : ∀ n o, o + n ≤ 32 ∨ 36 ≤ o → uAt n (splice pb 32 (leBytes 4 v)) o = uAt n pb o :=
    fun n o ho => uAt_splice_out n pb _ 32 o hl (by rw [leBytes_length]; omega)
  exact ⟨by rw [splice_length _ _ _ hl, h.len], by rw [u 8 16 (by omega)]; exact h.ghash,
    by rw [u 8 24 (by omega)]; exact h.gmult, by rw [u 8 40 (by omega)]; exact h.enc,
    by rw [u 8 48 (by omega)]; exact h.key,
    by rw [uAt4_splice_same _ _ (by rw [h.len]; omega)]; exact hv,
    by rw [u 4 36 (by omega)]; exact h.ares⟩

/-- The store of `ares`. -/
theorem PbOk.ares32 {pl : Placement} {kp : BitVec 64} {pb : List (BitVec 8)} (h : PbOk pl kp pb)
    (v : BitVec 32) (hv : v.toNat < 16) : PbOk pl kp (splice pb 36 (leBytes 4 v)) := by
  have hl : 36 + (leBytes 4 v).length ≤ pb.length := by rw [leBytes_length, h.len]; omega
  have u : ∀ n o, o + n ≤ 36 ∨ 40 ≤ o → uAt n (splice pb 36 (leBytes 4 v)) o = uAt n pb o :=
    fun n o ho => uAt_splice_out n pb _ 36 o hl (by rw [leBytes_length]; omega)
  exact ⟨by rw [splice_length _ _ _ hl, h.len], by rw [u 8 16 (by omega)]; exact h.ghash,
    by rw [u 8 24 (by omega)]; exact h.gmult, by rw [u 8 40 (by omega)]; exact h.enc,
    by rw [u 8 48 (by omega)]; exact h.key, by rw [u 4 32 (by omega)]; exact h.mres,
    by rw [uAt4_splice_same _ _ (by rw [h.len]; omega)]; exact hv⟩

section fields
variable {b : Pm} {s : Sc} {pb stk : List (BitVec 8)} {m : Memory}

theorem bv_of_toNat {x : BitVec 64} {a : BitVec 64} (h : x.toNat = a.toNat) : x = a :=
  BitVec.eq_of_toNat_eq h

theorem Mem.ghashPtr (M : Mem b s pb stk m) (h : PbOk b.pl b.kp pb) :
    m.canRead (b.c + 360#64) 8 = true ∧ m.read64 (b.c + 360#64) = lib.fnAddr b.pl "gcm_ghash_v8" := by
  have := M.pubR64 360 16 (by omega)
  exact ⟨this.1, bv_of_toNat (this.2.trans h.ghash)⟩

theorem Mem.gmultPtr (M : Mem b s pb stk m) (h : PbOk b.pl b.kp pb) :
    m.canRead (b.c + 368#64) 8 = true ∧ m.read64 (b.c + 368#64) = lib.fnAddr b.pl "gcm_gmult_v8" := by
  have := M.pubR64 368 24 (by omega)
  exact ⟨this.1, bv_of_toNat (this.2.trans h.gmult)⟩

theorem Mem.encPtr (M : Mem b s pb stk m) (h : PbOk b.pl b.kp pb) :
    m.canRead (b.c + 384#64) 8 = true ∧
      m.read64 (b.c + 384#64) = lib.fnAddr b.pl "aes_v8_encrypt" := by
  have := M.pubR64 384 40 (by omega)
  exact ⟨this.1, bv_of_toNat (this.2.trans h.enc)⟩

theorem Mem.keyPtr (M : Mem b s pb stk m) (h : PbOk b.pl b.kp pb) :
    m.canRead (b.c + 392#64) 8 = true ∧ m.read64 (b.c + 392#64) = b.kp := by
  have := M.pubR64 392 48 (by omega)
  exact ⟨this.1, bv_of_toNat (this.2.trans h.key)⟩

end fields

/-! ## Stack slots -/

def Slot (stk : List (BitVec 8)) (off : Nat) (v : BitVec 64) : Prop :=
  (stk.drop off).take 8 = unpack64 v

theorem Slot.same (stk : List (BitVec 8)) (off : Nat) (v : BitVec 64) (h : off + 8 ≤ stk.length) :
    Slot (splice stk off (unpack64 v)) off v := by
  unfold Slot splice
  have l : (stk.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_left' l, List.take_left' (unpack64_length v)]

theorem Slot.keep {stk w : List (BitVec 8)} {off o : Nat} {v : BitVec 64} (h : Slot stk off v)
    (ho : o + w.length ≤ stk.length) (hd : off + 8 ≤ o ∨ o + w.length ≤ off) :
    Slot (splice stk o w) off v := by
  unfold Slot at h ⊢
  rw [← h]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · unfold splice
    simp only [List.getElem?_append, List.length_append, List.length_take, List.getElem?_take,
      List.getElem?_drop]
    have : min o stk.length = o := by omega
    simp only [this]
    by_cases c : off + i < o
    · rw [if_pos (by omega), if_pos c, if_pos c]
    · rw [if_neg (by omega)]; congr 1; omega
  · rfl

/-- The two slots a load of a pair at offset `off` of the frame reads. -/
theorem Mem.pair {b : Pm} {s : Sc} {pb stk : List (BitVec 8)} {m : Memory}
    (M : Mem b s pb stk m) (off : Nat) (v w : BitVec 64) (hl : off + 16 ≤ stk.length)
    (h1 : Slot stk off v) (h2 : Slot stk (off + 8) w) :
    m.canRead (b.fp + BitVec.ofNat 64 off) 8 = true ∧
      m.canRead (b.fp + BitVec.ofNat 64 off + 8#64) 8 = true ∧
      m.read64 (b.fp + BitVec.ofNat 64 off) = v ∧
      m.read64 (b.fp + BitVec.ofNat 64 off + 8#64) = w := by
  have e : b.fp + BitVec.ofNat 64 off + 8#64 = b.fp + BitVec.ofNat 64 (off + 8) :=
    add_add_ofNat _ off 8
  rw [e]
  exact ⟨M.stkRead off 8 (by omega), M.stkRead (off + 8) 8 (by omega),
    M.stkR64 off v (by omega) h1, M.stkR64 (off + 8) w (by omega) h2⟩

/-- A store of a pair at offset `off` of the frame. -/
theorem Mem.storePair {b : Pm} {s : Sc} {pb stk : List (BitVec 8)} {m : Memory}
    (M : Mem b s pb stk m) (off : Nat) (hl : off + 16 ≤ stk.length) (v w : BitVec 64) :
    m.canWrite (b.fp + BitVec.ofNat 64 off) 8 = true ∧
      m.canWrite (b.fp + BitVec.ofNat 64 off + 8#64) 8 = true ∧
      Mem b s pb (splice (splice stk off (unpack64 v)) (off + 8) (unpack64 w))
        ((m.write64 (b.fp + BitVec.ofNat 64 off) v).write64
          (b.fp + BitVec.ofNat 64 off + 8#64) w) := by
  have e : b.fp + BitVec.ofNat 64 off + 8#64 = b.fp + BitVec.ofNat 64 (off + 8) :=
    add_add_ofNat _ off 8
  rw [e]
  have l : (splice stk off (unpack64 v)).length = stk.length :=
    splice_length _ _ _ (by rw [unpack64_length]; omega)
  have h1 := (M.stkW64 off (by omega)).2 v
  have h2 := (M.stkW64 (off + 8) (by omega)).1
  have h3 := (h1.stkW64 (off + 8) (by omega)).2 w
  exact ⟨(M.stkW64 off (by omega)).1, h2, h3⟩

/-- A pair store fills its two slots and keeps the others. -/
theorem slots2 (stk : List (BitVec 8)) (off : Nat) (v w : BitVec 64) (h : off + 16 ≤ stk.length) :
    let t := splice (splice stk off (unpack64 v)) (off + 8) (unpack64 w)
    t.length = stk.length ∧ Slot t off v ∧ Slot t (off + 8) w ∧
      ∀ o u, o + 8 ≤ off ∨ off + 16 ≤ o → Slot stk o u → Slot t o u := by
  intro t
  have l1 : (splice stk off (unpack64 v)).length = stk.length :=
    splice_length _ _ _ (by rw [unpack64_length]; omega)
  have l2 : t.length = stk.length := by
    rw [splice_length _ _ _ (by rw [unpack64_length]; omega), l1]
  refine ⟨l2, ?_, ?_, fun o u ho hs => ?_⟩
  · exact (Slot.same stk off v (by omega)).keep (by rw [unpack64_length]; omega)
      (by rw [unpack64_length]; omega)
  · exact Slot.same _ _ _ (by omega)
  · exact (hs.keep (by rw [unpack64_length]; omega) (by rw [unpack64_length]; omega)).keep
      (by rw [unpack64_length]; omega) (by rw [unpack64_length]; omega)

/-! ## The end -/

/-- Both runs have returned: whatever the caller does next cannot tell them apart. -/
abbrev Fin (b : Pm) (s1 s2 : Sc) (stop₁ stop₂ : State → Prop) (lr : BitVec 64)
    (r01 r02 : BitVec 5 → BitVec 64) : Prop :=
  ∀ (d1 d2 : State) (t1 t2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (pb stk1 stk2 : List (BitVec 8)),
    d1.status = .Running → d2.status = .Running →
    (P b.pl b.ex).CodeLoaded m1 → (P b.pl b.ex).CodeLoaded m2 →
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → t1 k = r01 k) →
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → t2 k = r02 k) →
    t1 0#5 = t2 0#5 → PbOk b.pl b.kp pb → stk1.length = b.N → stk2.length = b.N →
    Mem b s1 pb stk1 m1 → Mem b s2 pb stk2 m2 →
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS d1 lr t1 b.sp ps1 m1 v1)
      (mkS d2 lr t2 b.sp ps2 m2 v2)

theorem kept_cases (k : BitVec 5) (h1 : 19 ≤ k.toNat) (h2 : k.toNat < 30) :
    k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 25#5 ∨ k = 26#5 ∨
      k = 27#5 ∨ k = 28#5 ∨ k = 29#5 := by
  have : k = BitVec.ofNat 5 k.toNat := by simp
  rw [this]
  generalize k.toNat = j at h1 h2 ⊢
  have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨
      j = 28 ∨ j = 29 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end AesGcmCtGcm.B
end

section
/-! # `CRYPTO_gcm128_{en,de}crypt`: the stack frame and the joins -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- A 32-bit stack slot. -/
def Slot4 (stk : List (BitVec 8)) (off : Nat) (v : BitVec 32) : Prop :=
  (stk.drop off).take 4 = leBytes 4 v

theorem take_drop_splice_same (stk w : List (BitVec 8)) (off : Nat) (h : off ≤ stk.length) :
    ((splice stk off w).drop off).take w.length = w := by
  unfold splice
  have l : (stk.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_left' l, List.take_left' rfl]

theorem take_drop_splice_ne (stk w : List (BitVec 8)) (o off n : Nat) (ho : o + w.length ≤ stk.length)
    (hd : off + n ≤ o ∨ o + w.length ≤ off) :
    ((splice stk o w).drop off).take n = (stk.drop off).take n := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · unfold splice
    simp only [List.getElem?_append, List.length_append, List.length_take, List.getElem?_take,
      List.getElem?_drop]
    have : min o stk.length = o := by omega
    simp only [this]
    by_cases c : off + i < o
    · rw [if_pos (by omega), if_pos c, if_pos c]
    · rw [if_neg (by omega)]; congr 1; omega
  · rfl

theorem Slot4.same (stk : List (BitVec 8)) (off : Nat) (v : BitVec 32) (h : off + 4 ≤ stk.length) :
    Slot4 (splice stk off (leBytes 4 v)) off v := by
  have := take_drop_splice_same stk (leBytes 4 v) off (by omega)
  rwa [leBytes_length] at this

theorem Slot4.keep {stk w : List (BitVec 8)} {off o : Nat} {v : BitVec 32} (h : Slot4 stk off v)
    (ho : o + w.length ≤ stk.length) (hd : off + 4 ≤ o ∨ o + w.length ≤ off) :
    Slot4 (splice stk o w) off v :=
  (take_drop_splice_ne stk w o off 4 ho hd).trans h

theorem Mem.stkR32 {b : Pm} {s : Sc} {pb stk : List (BitVec 8)} {m : Memory}
    (M : Mem b s pb stk m) (off : Nat) (v : BitVec 32) (hl : off + 4 ≤ stk.length)
    (e : Slot4 stk off v) : m.read32 (b.fp + BitVec.ofNat 64 off) = v := by
  obtain ⟨cb, y, _, _, _, h⟩ := M
  have h' : m ⊨ (b.fp ↦ₛ stk) ∗ ((b.c ↦ₛ cb) ∗ ioPost b.io b.inp b.out s.x y ∗
      bytesIn b.roK b.kp s.ks ∗ lib.dataInit b.pl ∗ s.F) := Satisfies.of_eq h (by ac_rfl)
  exact read32_word (readable_of_rw h') off v hl e

/-! ## The saved registers -/

/-- The registers saved on every path (frame of `N` bytes). -/
structure SavedA (N : Nat) (stk : List (BitVec 8)) (r0 : BitVec 5 → BitVec 64) : Prop where
  len : stk.length = N
  s29 : Slot stk 0 (r0 29#5)
  s30 : Slot stk 8 (r0 30#5)
  s19 : Slot stk 16 (r0 19#5)
  s20 : Slot stk 24 (r0 20#5)
  s21 : Slot stk 32 (r0 21#5)
  s22 : Slot stk 40 (r0 22#5)
  s27 : Slot stk 80 (r0 27#5)
  s28 : Slot stk 88 (r0 28#5)

structure SavedN (N : Nat) (stk : List (BitVec 8)) (r0 : BitVec 5 → BitVec 64) : Prop
    extends SavedA N stk r0 where
  s23 : Slot stk 48 (r0 23#5)
  s24 : Slot stk 56 (r0 24#5)
  s25 : Slot stk 64 (r0 25#5)
  s26 : Slot stk 72 (r0 26#5)

/-- A store into the locals. -/
theorem SavedN.local {N : Nat} {stk w : List (BitVec 8)} {r0 : BitVec 5 → BitVec 64}
    (h : SavedN N stk r0) (o : Nat) (ho : 96 ≤ o) (hl : o + w.length ≤ N) :
    SavedN N (splice stk o w) r0 := by
  have l := h.len
  have k : ∀ off v, off + 8 ≤ 96 → Slot stk off v → Slot (splice stk o w) off v :=
    fun off v h' s => s.keep (by omega) (by omega)
  exact ⟨⟨by rw [splice_length _ _ _ (by omega), l], k _ _ (by omega) h.s29,
    k _ _ (by omega) h.s30, k _ _ (by omega) h.s19, k _ _ (by omega) h.s20,
    k _ _ (by omega) h.s21, k _ _ (by omega) h.s22, k _ _ (by omega) h.s27,
    k _ _ (by omega) h.s28⟩, k _ _ (by omega) h.s23, k _ _ (by omega) h.s24,
    k _ _ (by omega) h.s25, k _ _ (by omega) h.s26⟩

/-- Both runs are at `pc` with registers satisfying `Q` and the public part of the stack frame
satisfying `R`: they cannot be told apart. -/
abbrev ContS (b : Pm) (s1 s2 : Sc) (stop₁ stop₂ : State → Prop)
    (r01 r02 : BitVec 5 → BitVec 64) (pc : BitVec 64)
    (Q : (BitVec 5 → BitVec 64) → Prop) (R : List (BitVec 8) → Prop) : Prop :=
  ∀ (c1 c2 : State) (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (pb stk1 stk2 : List (BitVec 8)),
    c1.status = .Running → c2.status = .Running →
    (P b.pl b.ex).CodeLoaded m1 → (P b.pl b.ex).CodeLoaded m2 →
    Q r1 → Q r2 → R stk1 → R stk2 → PbOk b.pl b.kp pb → SavedN b.N stk1 r01 →
    SavedN b.N stk2 r02 → Mem b s1 pb stk1 m1 → Mem b s2 pb stk2 m2 →
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 pc r1 b.fp ps1 m1 v1)
      (mkS c2 pc r2 b.fp ps2 m2 v2)

/-- The registers the loops carry: `x20` the block function, `x21` the key, `x23` the bytes left,
`x25` and `x28` the output and input pointers, `x27` the context. -/
structure Rn (b : Pm) (ri ro : BitVec 5) (k left : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  c : r 27#5 = b.c
  enc : r 20#5 = lib.fnAddr b.pl "aes_v8_encrypt"
  kp : r 21#5 = b.kp
  cnt : r 23#5 = wv left
  inp : r ri = b.inp + wv k
  out : r ro = b.out + wv k
  sum : k + left = b.n
  small : b.n ≤ 2 ^ 36

end AesGcmCtGcm.B
end

section
/-! `CRYPTO_gcm128_decrypt`: text offsets `0xed84`–`0xf164`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_CRYPTO_gcm128_decrypt : List (BitVec 32) := [0xd503233f#32, 0xa9b77bfd#32, 0xaa0103e7#32, 0xb27b7be1#32, 0x910003fd#32, 0xa90153f3#32,
  0xa9025bf5#32, 0xa90573fb#32, 0xaa0003fb#32, 0xa9585414#32, 0xf9401c00#32, 0xab030000#32,
  0xfa413002#32, 0x54001d28#32, 0xa90363f7#32, 0xaa0303f7#32, 0xa9046bf9#32, 0xaa0203fa#32,
  0xb9417f61#32, 0xf9001f60#32, 0x34000321#32, 0xb5001803#32, 0xf940bb62#32, 0x91018361#32,
  0x91010360#32, 0xd63f0040#32, 0xb9017f7f#32, 0xa94363f7#32, 0x52800000#32, 0xa9446bf9#32,
  0xa94153f3#32, 0xa9425bf5#32, 0xa94573fb#32, 0xa8c97bfd#32, 0xd50323bf#32, 0xd2800001#32,
  0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32,
  0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xb9417b63#32, 0xb9400f79#32, 0x72000c60#32,
  0xb9006be0#32, 0x5ac00b20#32, 0xb9006fe0#32, 0x54001780#32, 0xb4000d37#32, 0xb9406be4#32,
  0x8b234361#32, 0x384014e0#32, 0xd10006f7#32, 0x11000498#32, 0x11000463#32, 0x8b244362#32,
  0x39064020#32, 0x72000f04#32, 0xb9006be4#32, 0xfa401ae4#32, 0x39404041#32, 0x4a010000#32,
  0x38001740#32, 0x54fffe41#32, 0xf9003be7#32, 0x2a0403e0#32, 0x35000ae0#32, 0xf940b765#32,
  0x91064362#32, 0x91018361#32, 0x91010360#32, 0xd63f00a0#32, 0xf9403be7#32, 0x91018360#32,
  0xf9003be0#32, 0x91010360#32, 0xf9003fe0#32, 0xf12ffeff#32, 0x54000529#32, 0x913000fc#32,
  0x91004376#32, 0xa94703e1#32, 0xd1300393#32, 0xf940b765#32, 0xaa1303e2#32, 0xd2818003#32,
  0xaa1a03f9#32, 0xd63f00a0#32, 0xb9406ff8#32, 0xd503201f#32, 0xd503201f#32, 0xaa1603e1#32,
  0xaa1b03e0#32, 0xaa1503e2#32, 0x11000718#32, 0xd63f0280#32, 0x91004273#32, 0x5ac00b00#32,
  0xb9000f60#32, 0xaa1c03e7#32, 0xf9400b61#32, 0x91004339#32, 0xf85f0260#32, 0xca010000#32,
  0xf81f0320#32, 0xf85f8260#32, 0xf9400f61#32, 0xca010000#32, 0xf81f8320#32, 0xeb1c027f#32,
  0x54fffda1#32, 0xb9406fe0#32, 0xd13002f7#32, 0x9130035a#32, 0x9130039c#32, 0x11030000#32,
  0xb9006fe0#32, 0xf12ffeff#32, 0x54fffb68#32, 0xf27ceee3#32, 0x54000461#32, 0xf9003be7#32,
  0xb4000397#32, 0x91004373#32, 0xaa1503e2#32, 0xaa1303e1#32, 0xaa1b03e0#32, 0xd63f0280#32,
  0xf9403be7#32, 0xd10006e1#32, 0xb9406fe0#32, 0xd2800002#32, 0x11000400#32, 0x5ac00800#32,
  0xb9000f60#32, 0xb9406be0#32, 0x0b020003#32, 0x386268e0#32, 0x8b030363#32, 0x39064060#32,
  0x38626a63#32, 0x4a030000#32, 0x38226b40#32, 0x91000442#32, 0xeb17005f#32, 0x54fffec1#32,
  0xb9406be0#32, 0x11000418#32, 0x0b010300#32, 0xb9006be0#32, 0xb9406be0#32, 0xb9017b60#32,
  0x17ffff7f#32, 0xb9017b63#32, 0x17ffff7d#32, 0x91018360#32, 0xf9003be0#32, 0x91010360#32,
  0xf9003fe0#32, 0xa94703e1#32, 0xaa0703e2#32, 0xf940b765#32, 0xf9003be7#32, 0xd10042f8#32,
  0xaa1a03f3#32, 0x91004376#32, 0xd63f00a0#32, 0xf9403be7#32, 0xd344fee0#32, 0xb9406fe5#32,
  0xd1000406#32, 0x8b001343#32, 0xaa0703fc#32, 0xf9003be6#32, 0xaa1603e1#32, 0xb9007be5#32,
  0xaa1b03e0#32, 0xa9081fe3#32, 0xaa1503e2#32, 0x91004273#32, 0xd63f0280#32, 0x9100439c#32,
  0xb9407be5#32, 0xa9481fe3#32, 0x110004a5#32, 0x5ac008a0#32, 0xb9000f60#32, 0xf9400b61#32,
  0xf85f0380#32, 0xf9403be6#32, 0xca010000#32, 0xf81f0260#32, 0xf85f8380#32, 0xf9400f61#32,
  0xca010000#32, 0xf81f8260#32, 0xeb03027f#32, 0x54fffd01#32, 0xb9406fe1#32, 0x927cef00#32,
  0x910040e7#32, 0x9100435a#32, 0x11000439#32, 0x8b0000e7#32, 0x8b00035a#32, 0x92400ef7#32,
  0x0b060320#32, 0xb9006fe0#32, 0x17ffffa9#32, 0xa9440f62#32, 0x52800201#32, 0xb9400f79#32,
  0x52800020#32, 0xa9047f7f#32, 0xb9006be1#32, 0x5ac00b21#32, 0xb9006fe1#32, 0xb9017f7f#32,
  0xa9190f62#32, 0x7100001f#32, 0xfa4f1ae0#32, 0x54ffed89#32, 0xf940b765#32, 0x91018361#32,
  0xb9406be3#32, 0x91010360#32, 0xa90703e1#32, 0x91064362#32, 0xf90043e7#32, 0xd63f00a0#32,
  0xf94043e7#32, 0xf12ffeff#32, 0x540000e9#32, 0xb9006bff#32, 0x17ffff65#32, 0x7100007f#32,
  0xb9006be3#32, 0x1a9f07e0#32, 0x17ffffed#32, 0x927ceee3#32, 0xb9006bff#32, 0x17ffffae#32,
  0x12800000#32, 0x17ffff27#32]

theorem s_CRYPTO_gcm128_decrypt : Slice 0xed84 w_CRYPTO_gcm128_decrypt := by unfold Slice w_CRYPTO_gcm128_decrypt; decide +kernel

end AesGcmCtFw
end

section
/-! # `CRYPTO_gcm128_decrypt`: the epilogue, the head and the joins -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.Dec

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.B
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem code : Cd 0xed84 w_CRYPTO_gcm128_decrypt :=
  ⟨s_CRYPTO_gcm128_decrypt, by decide, by decide +kernel, by decide +kernel⟩

/-- The pending count at `sp + 104`. -/
abbrev Pn (m : Nat) : List (BitVec 8) → Prop := fun stk => Slot4 stk 104 (BitVec.ofNat 32 m)

/-- The pending count, and the pointers to `Htable` and `Xi` at `sp + 112`, `sp + 120`. -/
abbrev PnP (b : Pm) (m : Nat) : List (BitVec 8) → Prop :=
  fun stk => Slot4 stk 104 (BitVec.ofNat 32 m) ∧ Slot stk 112 (b.c + 96#64) ∧
    Slot stk 120 (b.c + 64#64)

abbrev RE (b : Pm) (k left : Nat) : (BitVec 5 → BitVec 64) → Prop := Rn b 7#5 26#5 k left

/-- After a call: every part of `RE` but the input pointer, which is in `x7`. -/
theorem RE.kept {b : Pm} {k left : Nat} {r t : BitVec 5 → BitVec 64} (h : RE b k left r)
    (e : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j = r j) :
    RE b k left (upd t 7#5 (b.inp + wv k)) :=
  ⟨(by simpa using (e 27#5 (by decide) (by decide)).trans h.c),
    (by simpa using (e 20#5 (by decide) (by decide)).trans h.enc),
    (by simpa using (e 21#5 (by decide) (by decide)).trans h.kp),
    (by simpa using (e 23#5 (by decide) (by decide)).trans h.cnt), (by simp),
    (by simpa using (e 26#5 (by decide) (by decide)).trans h.out), h.sum, h.small⟩

/-- `RE` after writes to other registers. -/
theorem RE.congr {b : Pm} {k left : Nat} {r t : BitVec 5 → BitVec 64} (h : RE b k left r)
    (e27 : t 27#5 = r 27#5) (e20 : t 20#5 = r 20#5) (e21 : t 21#5 = r 21#5)
    (e23 : t 23#5 = r 23#5) (e7 : t 7#5 = r 7#5) (e26 : t 26#5 = r 26#5) : RE b k left t :=
  ⟨e27.trans h.c, e20.trans h.enc, e21.trans h.kp, e23.trans h.cnt, e7.trans h.inp,
    e26.trans h.out, h.sum, h.small⟩

section
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop}
  {r01 r02 : BitVec 5 → BitVec 64} {lr : BitVec 64}

/-! ## The epilogue -/

theorem epiB (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144)
    (hlr1 : r01 30#5 = lr) (hlr2 : r02 30#5 = lr) (fin : Fin b s1 s2 stop₁ stop₂ lr r01 r02)
    {c1 c2 : State} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {pb stk1 stk2 : List (BitVec 8)}
    (g1 : c1.status = .Running) (g2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (h0 : r1 0#5 = r2 0#5)
    (k1 : r1 23#5 = r01 23#5 ∧ r1 24#5 = r01 24#5 ∧ r1 25#5 = r01 25#5 ∧ r1 26#5 = r01 26#5)
    (k2 : r2 23#5 = r02 23#5 ∧ r2 24#5 = r02 24#5 ∧ r2 25#5 = r02 25#5 ∧ r2 26#5 = r02 26#5)
    (hpb : PbOk b.pl b.kp pb) (S1 : SavedA b.N stk1 r01) (S2 : SavedA b.N stk2 r02)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 (A b.pl 0xed84 30) r1 b.fp ps1 m1 v1)
      (mkS c2 (A b.pl 0xed84 30) r2 b.fp ps2 m2 v2) := by
  have l1 := S1.len
  have l2 := S2.len
  have A1 := M1.pair 16 _ _ (by omega) S1.s19 S1.s20
  have A2 := M2.pair 16 _ _ (by omega) S2.s19 S2.s20
  have B1 := M1.pair 32 _ _ (by omega) S1.s21 S1.s22
  have B2 := M2.pair 32 _ _ (by omega) S2.s21 S2.s22
  have E1 := M1.pair 80 _ _ (by omega) S1.s27 S1.s28
  have E2 := M2.pair 80 _ _ (by omega) S2.s27 S2.s28
  have D1 := M1.pair 0 _ _ (by omega) S1.s29 S1.s30
  have D2 := M2.pair 0 _ _ (by omega) S2.s29 S2.s30
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at D1 D2
  refine go T code 30 (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 16#64 T.al A1.1 A1.2.1)
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 16#64 T.al A2.1 A2.2.1)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [A1.2.2.1, A1.2.2.2, A2.2.2.1, A2.2.2.2]
  refine go T code 31 (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 32#64 T.al B1.1 B1.2.1)
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 32#64 T.al B2.1 B2.2.1)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [B1.2.2.1, B1.2.2.2, B2.2.2.1, B2.2.2.2]
  refine go T code 32 (ex_ldp64_sp 27#5 28#5 (by decide) (by decide) 80#64 T.al E1.1 E1.2.1)
    (ex_ldp64_sp 27#5 28#5 (by decide) (by decide) 80#64 T.al E2.1 E2.2.1)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [E1.2.2.1, E1.2.2.2, E2.2.2.1, E2.2.2.2]
  refine go T code 33 (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 144#64 T.al D1.1 D1.2.1)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 144#64 T.al D2.1 D2.2.1)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [D1.2.2.1, D1.2.2.2, D2.2.2.1, D2.2.2.2,
    show b.fp + 144#64 = b.sp by simp only [Pm.fp, hN]; bv_omega]
  refine go T code 34 (ex_hint _)
    (ex_hint _)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 35 (ex_movz64 1#5 (by decide) 0#16)
    (ex_movz64 1#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 36 (ex_movz64 2#5 (by decide) 0#16)
    (ex_movz64 2#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 37 (ex_movz64 3#5 (by decide) 0#16)
    (ex_movz64 3#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 38 (ex_movz64 4#5 (by decide) 0#16)
    (ex_movz64 4#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 39 (ex_movz64 5#5 (by decide) 0#16)
    (ex_movz64 5#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 40 (ex_movz64 6#5 (by decide) 0#16)
    (ex_movz64 6#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 41 (ex_movz64 7#5 (by decide) 0#16)
    (ex_movz64 7#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 42 (ex_movz64 16#5 (by decide) 0#16)
    (ex_movz64 16#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 43 (ex_movz64 17#5 (by decide) 0#16)
    (ex_movz64 17#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 44 ex_ret ex_ret (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, hlr1, hlr2]
  refine fin _ _ _ _ _ _ _ _ _ _ pb stk1 stk2 g1 g2 C1 C2 (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
    ?_ hpb l1 l2 M1 M2
  · rcases kept_cases k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [k1]
  · rcases kept_cases k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [k2]
  · simpa using h0

theorem epiA (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144)
    (hlr1 : r01 30#5 = lr) (hlr2 : r02 30#5 = lr) (fin : Fin b s1 s2 stop₁ stop₂ lr r01 r02) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 27) (fun _ => True) (fun _ => True) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 _ _ _ _ hpb S1 S2 M1 M2
  have l1 := S1.len
  have l2 := S2.len
  have A1 := M1.pair 48 _ _ (by omega) S1.s23 S1.s24
  have A2 := M2.pair 48 _ _ (by omega) S2.s23 S2.s24
  have B1 := M1.pair 64 _ _ (by omega) S1.s25 S1.s26
  have B2 := M2.pair 64 _ _ (by omega) S2.s25 S2.s26
  refine go T code 27 (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 48#64 T.al A1.1 A1.2.1)
    (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 48#64 T.al A2.1 A2.2.1)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [A1.2.2.1, A1.2.2.2, A2.2.2.1, A2.2.2.2]
  refine go T code 28 (ex_movz32' 0#5 (by decide) 0#16)
    (ex_movz32' 0#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 29 (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 64#64 T.al B1.1 B1.2.1)
    (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 64#64 T.al B2.1 B2.2.1)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [B1.2.2.1, B1.2.2.2, B2.2.2.1, B2.2.2.2]
  refine epiB T hN hlr1 hlr2 fin g1 g2 C1 C2 ?_ ?_ ?_ hpb S1.toSavedA S2.toSavedA M1 M2
  · simp
  · simp
  · simp

/-! ## Storing `mres` and returning -/

theorem str157 (T : Two b s1 s2 stop₁ stop₂) (m : Nat) (hm : m < 48)
    (kEpi : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 27) (fun _ => True)
      (fun _ => True)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 157)
      (fun r => r 27#5 = b.c ∧ r 3#5 = wv m) (fun _ => True) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 _ _ hpb S1 S2 M1 M2
  have W1 := M1.pubW32 376 32 (by omega)
  have W2 := M2.pubW32 376 32 (by omega)
  refine go T code 157 (ex_strw 3#5 27#5 (by decide) (by decide) 376#64 (by rw [h1.1]; exact W1.1))
    (ex_strw 3#5 27#5 (by decide) (by decide) 376#64 (by rw [h2.1]; exact W2.1))
    (by simp [leakedValues, evalAddrMode, h1.1, h2.1]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [h1.1, h2.1, h1.2, h2.2] at C1 C2 ⊢
  refine go T code 158 (ex_b 18446744073709551092#64)
    (ex_b 18446744073709551092#64)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [br _ _ (157 + 1) 27 18446744073709551092#64 (by decide)]
  exact kEpi _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 trivial trivial trivial trivial
    (hpb.mres32 _ (by rw [wv_trunc (by omega), BitVec.toNat_ofNat]; omega)) S1 S2
    (W1.2 _) (W2.2 _)

theorem str154 (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (m : Nat) (hm : m < 48)
    (kEpi : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 27) (fun _ => True)
      (fun _ => True)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 154) (fun r => r 27#5 = b.c) (Pn m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  have l1 := S1.len
  have l2 := S2.len
  have R1 := M1.stkRead 104 4 (by omega)
  have R2 := M2.stkRead 104 4 (by omega)
  have V1 := M1.stkR32 104 _ (by omega) e1
  have V2 := M2.stkR32 104 _ (by omega) e2
  refine go T code 154 (ex_ldrw_sp 0#5 (by decide) 104#64 T.al (by exact R1))
    (ex_ldrw_sp 0#5 (by decide) 104#64 T.al (by exact R2))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, V1, V2,
    zext32_ofNat (show m < 2 ^ 32 by omega)]
  have W1 := M1.pubW32 376 32 (by omega)
  have W2 := M2.pubW32 376 32 (by omega)
  refine go T code 155 (ex_strw 0#5 27#5 (by decide) (by decide) 376#64 (by simp [h1]; exact W1.1))
    (ex_strw 0#5 27#5 (by decide) (by decide) 376#64 (by simp [h2]; exact W2.1))
    (by simp [leakedValues, evalAddrMode, h1, h2]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1, h2] at C1 C2 ⊢
  refine go T code 156 (ex_b 18446744073709551100#64)
    (ex_b 18446744073709551100#64)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [br _ _ (155 + 1) 27 18446744073709551100#64 (by decide)]
  exact kEpi _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 trivial trivial trivial trivial
    (hpb.mres32 _ (by rw [wv_trunc (by omega), BitVec.toNat_ofNat]; omega)) S1 S2
    (W1.2 _) (W2.2 _)

/-- The end of the last partial block: the new `mres`. -/
theorem tailEnd (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (m left : Nat) (hl : 1 ≤ left)
    (hm : m + left < 48)
    (kStr : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 154) (fun r => r 27#5 = b.c)
      (Pn (m + left))) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 150)
      (fun r => r 27#5 = b.c ∧ r 1#5 = wv (left - 1)) (Pn m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  have l1 := S1.len
  have l2 := S2.len
  have R1 := M1.stkRead 104 4 (by omega)
  have R2 := M2.stkRead 104 4 (by omega)
  have V1 := M1.stkR32 104 _ (by omega) e1
  have V2 := M2.stkR32 104 _ (by omega) e2
  refine go T code 150 (ex_ldrw_sp 0#5 (by decide) 104#64 T.al (by exact R1))
    (ex_ldrw_sp 0#5 (by decide) 104#64 T.al (by exact R2))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, V1, V2,
    zext32_ofNat (show m < 2 ^ 32 by omega)]
  refine go T code 151 (ex_add32_imm 24#5 0#5 (by decide) (by decide) 1#12)
    (ex_add32_imm 24#5 0#5 (by decide) (by decide) 1#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have a1 : ((wv m).truncate 32 + (1#12).zeroExtend 32).zeroExtend 64 = wv (m + 1) := by
    rw [show (1#12).zeroExtend 32 = (wv 1).truncate 32 from rfl, wv_add32 (by omega)]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a1]
  refine go T code 152 (ex_add32 0#5 24#5 1#5 (by decide) (by decide) (by decide))
    (ex_add32 0#5 24#5 1#5 (by decide) (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have a2 : ((wv (m + 1)).truncate 32 + (wv (left - 1)).truncate 32).zeroExtend 64 =
      wv (m + left) := by
    rw [wv_add32 (by omega), show m + 1 + (left - 1) = m + left by omega]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.2, h2.2, a2]
  have W1 := M1.stkW32 104 (by omega)
  have W2 := M2.stkW32 104 (by omega)
  refine go T code 153 (ex_strw_sp 0#5 (by decide) 104#64 T.al (by exact W1.1))
    (ex_strw_sp 0#5 (by decide) 104#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false,
    wv_trunc (show m + left < 2 ^ 32 by omega)] at C1 C2 ⊢
  exact kStr _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (by simp [h1.1]) (by simp [h2.1])
    (Slot4.same _ _ _ (by omega)) (Slot4.same _ _ _ (by omega)) hpb
    (S1.local 104 (by omega) (by rw [leBytes_length]; omega))
    (S2.local 104 (by omega) (by rw [leBytes_length]; omega)) (W1.2 _) (W2.2 _)

/-! ## `len == 0` with pending AAD -/

theorem ares (T : Two b s1 s2 stop₁ stop₂) (hn : b.n < 2 ^ 64)
    (kPend : b.n ≠ 0 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 213) (RE b 0 b.n)
      (fun _ => True))
    (kEpi : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 27) (fun _ => True)
      (fun _ => True)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 21)
      (fun r => RE b 0 b.n r ∧ r 3#5 = wv b.n) (fun _ => True) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 _ _ hpb S1 S2 M1 M2
  obtain ⟨h1, e13⟩ := h1
  obtain ⟨h2, e23⟩ := h2
  refine go T code 21 (ex_cbnz64 3#5 (by decide) 768#64) (ex_cbnz64 3#5 (by decide) 768#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [e13, e23]
  by_cases h0 : wv b.n = 0#64
  swap
  · rw [if_neg h0, br _ _ 21 213 768#64 (by decide)]
    exact kPend (fun e => h0 (by rw [e])) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 h1 h2 trivial
      trivial hpb S1 S2 M1 M2
  rw [if_pos h0, A4]
  have P1 := M1.gmultPtr hpb
  have P2 := M2.gmultPtr hpb
  refine go T code 22 (ex_ldr64_gpr 2#5 27#5 (by decide) (by decide) 368#64 (by rw [h1.c]; exact P1.1))
    (ex_ldr64_gpr 2#5 27#5 (by decide) (by decide) 368#64 (by rw [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [h1.c, h2.c, P1.2, P2.2]
  refine go T code 23 (ex_add_imm 1#5 27#5 (by decide) (by decide) 96#12)
    (ex_add_imm 1#5 27#5 (by decide) (by decide) 96#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 24 (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 25 (ex_blr 2#5 (by decide)) (ex_blr 2#5 (by decide)) (by simp [leakedValues])
    rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  refine call_gmult T g1 g2 C1 C2 (ret := A b.pl 0xed84 (25 + 1)) (by simp) (by simp)
    (by simp [h1.c]) (by simp [h2.c]) (by simp [h1.c]) (by simp [h2.c]) M1 M2 ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have e1 : t1 27#5 = b.c := by rw [K1 27#5 (by decide) (by decide)]; simp [h1.c]
  have e2 : t2 27#5 = b.c := by rw [K2 27#5 (by decide) (by decide)]; simp [h2.c]
  have W1 := M1.pubW32 380 36 (by omega)
  have W2 := M2.pubW32 380 36 (by omega)
  refine go T code 26 (ex_strw_xzr 27#5 (by decide) 380#64 (by rw [e1]; exact W1.1))
    (ex_strw_xzr 27#5 (by decide) 380#64 (by rw [e2]; exact W2.1))
    (by simp [leakedValues, evalAddrMode, e1, e2]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [e1, e2] at C1 C2 ⊢
  exact kEpi _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 trivial trivial trivial trivial
    (hpb.ares32 0#32 (by decide)) S1 S2 (W1.2 _) (W2.2 _)

/-! ## The head -/

set_option maxHeartbeats 1000000 in
theorem headE (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (hn : b.n < 2 ^ 64)
    (k121 : ∀ m, m < 48 → m % 16 = 0 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 239)
      (fun r => RE b 0 b.n r ∧ r 3#5 = wv m) (fun _ => True))
    (kStr : ∀ m, m < 48 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 157)
      (fun r => r 27#5 = b.c ∧ r 3#5 = wv m) (fun _ => True))
    (kLoop : ∀ m, m < 48 → m % 16 ≠ 0 → b.n ≠ 0 →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 53)
        (fun r => RE b 0 b.n r ∧ r 3#5 = wv m) (Pn (m % 16))) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 45)
      (fun r => RE b 0 b.n r ∧ r 3#5 = wv b.n) (fun _ => True) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 _ _ hpb S1 S2 M1 M2
  obtain ⟨h1, -⟩ := h1
  obtain ⟨h2, -⟩ := h2
  have l1 := S1.len
  have l2 := S2.len
  have P1 := M1.pubR32 376 32 (by omega)
  have P2 := M2.pubR32 376 32 (by omega)
  have hm := hpb.mres
  generalize hmm : uAt 4 pb 32 = m at P1 P2 hm
  refine go T code 45 (ex_ldrw 3#5 27#5 (by decide) (by decide) 376#64 (by rw [h1.c]; exact P1.1))
    (ex_ldrw 3#5 27#5 (by decide) (by decide) 376#64 (by rw [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [h1.c, h2.c, P1.2, P2.2, zext32_ofNat (by omega : m < 2 ^ 32)]
  have y1 := M1.ctxRead 12 4 (by omega)
  have y2 := M2.ctxRead 12 4 (by omega)
  refine go T code 46 (ex_ldrw 25#5 27#5 (by decide) (by decide) 12#64 (by simp [h1.c]; exact y1))
    (ex_ldrw 25#5 27#5 (by decide) (by decide) 12#64 (by simp [h2.c]; exact y2))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 47 (ex_ands32 0#5 3#5 (by decide) (by decide) 64424509455#64)
    (ex_ands32 0#5 3#5 (by decide) (by decide) 64424509455#64)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false,
    wv_and15 (show m < 2 ^ 32 by omega), zext32_ofNat (show m % 16 < 2 ^ 32 by omega)]
  have W1 := M1.stkW32 104 (by omega)
  have W2 := M2.stkW32 104 (by omega)
  refine go T code 48 (ex_strw_sp 0#5 (by decide) 104#64 T.al (by exact W1.1))
    (ex_strw_sp 0#5 (by decide) 104#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false,
    wv_trunc (show m % 16 < 2 ^ 32 by omega)] at C1 C2 ⊢
  have M1' := W1.2 (BitVec.ofNat 32 (m % 16))
  have M2' := W2.2 (BitVec.ofNat 32 (m % 16))
  have U1 := Slot4.same stk1 104 (BitVec.ofNat 32 (m % 16)) (by omega)
  have U2 := Slot4.same stk2 104 (BitVec.ofNat 32 (m % 16)) (by omega)
  have S1' := S1.local 104 (w := leBytes 4 (BitVec.ofNat 32 (m % 16))) (by omega)
    (by rw [leBytes_length]; omega)
  have S2' := S2.local 104 (w := leBytes 4 (BitVec.ofNat 32 (m % 16))) (by omega)
    (by rw [leBytes_length]; omega)
  generalize splice stk1 104 (leBytes 4 (BitVec.ofNat 32 (m % 16))) = k1 at M1' U1 S1'
  generalize splice stk2 104 (leBytes 4 (BitVec.ofNat 32 (m % 16))) = k2 at M2' U2 S2'
  generalize Memory.write32 m1 (b.fp + 104#64) (BitVec.ofNat 32 (m % 16)) = n1 at M1' C1 ⊢
  generalize Memory.write32 m2 (b.fp + 104#64) (BitVec.ofNat 32 (m % 16)) = n2 at M2' C2 ⊢
  refine go T code 49 (ex_rev32 0#5 25#5 (by decide) (by decide))
    (ex_rev32 0#5 25#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have l1' := S1'.len
  have l2' := S2'.len
  have X1 := M1'.stkW32 108 (by omega)
  have X2 := M2'.stkW32 108 (by omega)
  refine go T code 50 (ex_strw_sp 0#5 (by decide) 108#64 T.al (by exact X1.1))
    (ex_strw_sp 0#5 (by decide) 108#64 T.al (by exact X2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  have Y1 := fun v => X1.2 v
  have Y2 := fun v => X2.2 v
  have U1' := fun v => U1.keep (o := 108) (w := leBytes 4 (v : BitVec 32))
    (by rw [leBytes_length]; omega) (by omega)
  have U2' := fun v => U2.keep (o := 108) (w := leBytes 4 (v : BitVec 32))
    (by rw [leBytes_length]; omega) (by omega)
  have S1'' := fun v => S1'.local 108 (w := leBytes 4 (v : BitVec 32)) (by omega)
    (by rw [leBytes_length]; omega)
  have S2'' := fun v => S2'.local 108 (w := leBytes 4 (v : BitVec 32)) (by omega)
    (by rw [leBytes_length]; omega)
  refine go T code 51 (ex_bcond .EQ 752#64) (ex_bcond .EQ 752#64) (by simp [leakedValues]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  have z : (BitVec.ofNat 32 (m % 16) == 0#32) = decide (m % 16 = 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega
  simp only [ConditionHolds, z, decide_eq_true_eq]
  have R : ∀ (r : BitVec 5 → BitVec 64) (x y z : BitVec 64), RE b 0 b.n r →
      RE b 0 b.n (upd (upd (upd (upd r 3#5 (wv m)) 25#5 x) 0#5 y) 0#5 z) := fun r x y z h =>
    h.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  by_cases h0 : m % 16 = 0
  · rw [if_pos h0, br _ _ 51 239 752#64 (by decide)]
    exact k121 m hm h0 _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨R r1 _ _ _ h1, by simp⟩
      ⟨R r2 _ _ _ h2, by simp⟩ trivial trivial hpb (S1'' _) (S2'' _) (Y1 _) (Y2 _)
  rw [if_neg h0, A4]
  refine go T code 52 (ex_cbz 23#5 (by decide) 420#64) (ex_cbz 23#5 (by decide) 420#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.cnt, h2.cnt]
  by_cases hz : wv b.n = 0#64
  · rw [if_pos hz, br _ _ 52 157 420#64 (by decide)]
    refine kStr m hm _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ trivial trivial
      hpb (S1'' _) (S2'' _) (Y1 _) (Y2 _)
    all_goals simp [h1.c, h2.c]
  · rw [if_neg hz, A4]
    exact kLoop m hm h0 (fun e => hz (by rw [e])) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
      ⟨R r1 _ _ _ h1, by simp⟩ ⟨R r2 _ _ _ h2, by simp⟩ (U1' _) (U2' _) hpb (S1'' _) (S2'' _)
      (Y1 _) (Y2 _)

/-- The completed block of the head is hashed. -/
theorem headH (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m q : Nat)
    (hq : q < 16) (hmq : q ≠ 0 → m < 48)
    (hm0 : q = 0 → 16 ≤ m ∧ m ≤ 48 ∧ m % 16 = 0)
    (kStr : m < 48 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 157)
      (fun r => r 27#5 = b.c ∧ r 3#5 = wv m) (fun _ => True))
    (kNext : q = 0 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 77) (RE b k left) (Pn 0)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 68)
      (fun r => RE b k left r ∧ r 3#5 = wv m ∧ r 4#5 = wv q) (Pn q) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  obtain ⟨h1, a13, a1q⟩ := h1
  obtain ⟨h2, a23, a2q⟩ := h2
  have l1 := S1.len
  have l2 := S2.len
  have W1 := M1.stkW64 112 (by omega)
  have W2 := M2.stkW64 112 (by omega)
  have x7 : r1 7#5 = b.inp + wv k := h1.inp
  have y7 : r2 7#5 = b.inp + wv k := h2.inp
  refine go T code 68 (ex_str64_sp 7#5 (by decide) 112#64 T.al (by exact W1.1))
    (ex_str64_sp 7#5 (by decide) 112#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [x7, y7] at C1 C2 ⊢
  have M1' := W1.2 (b.inp + wv k)
  have M2' := W2.2 (b.inp + wv k)
  have U1 := e1.keep (o := 112) (w := unpack64 (b.inp + wv k)) (by rw [unpack64_length]; omega)
    (by omega)
  have U2 := e2.keep (o := 112) (w := unpack64 (b.inp + wv k)) (by rw [unpack64_length]; omega)
    (by omega)
  have V1 := Slot.same stk1 112 (b.inp + wv k) (by omega)
  have V2 := Slot.same stk2 112 (b.inp + wv k) (by omega)
  have S1' := S1.local 112 (w := unpack64 (b.inp + wv k)) (by omega)
    (by rw [unpack64_length]; omega)
  have S2' := S2.local 112 (w := unpack64 (b.inp + wv k)) (by omega)
    (by rw [unpack64_length]; omega)
  generalize splice stk1 112 (unpack64 (b.inp + wv k)) = k1 at M1' U1 V1 S1'
  generalize splice stk2 112 (unpack64 (b.inp + wv k)) = k2 at M2' U2 V2 S2'
  generalize Memory.write64 m1 (b.fp + 112#64) (b.inp + wv k) = n1 at M1' C1 ⊢
  generalize Memory.write64 m2 (b.fp + 112#64) (b.inp + wv k) = n2 at M2' C2 ⊢
  refine go T code 69 (ex_mov32 0#5 4#5 (by decide) (by decide))
    (ex_mov32 0#5 4#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [a1q, a2q, wv_trunc (show q < 2 ^ 32 by omega), zext32_ofNat (show q < 2 ^ 32 by omega)]
  refine go T code 70 (ex_cbnz32 0#5 (by decide) 348#64) (ex_cbnz32 0#5 (by decide) 348#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  have z : (wv q).truncate 32 = 0#32 ↔ q = 0 := by
    rw [wv_trunc (by omega), ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, z]
  by_cases h0 : q = 0
  swap
  · rw [if_neg h0, br _ _ 70 157 348#64 (by decide)]
    exact kStr (hmq h0) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨by simp [h1.c], by simp [a13]⟩
      ⟨by simp [h2.c], by simp [a23]⟩ trivial trivial hpb S1' S2' M1' M2'
  rw [if_pos h0, A4]
  obtain ⟨m16, m48, mm⟩ := hm0 h0
  have P1 := M1'.ghashPtr hpb
  have P2 := M2'.ghashPtr hpb
  refine go T code 71 (ex_ldr64_gpr 5#5 27#5 (by decide) (by decide) 360#64 (by simp [h1.c]; exact P1.1))
    (ex_ldr64_gpr 5#5 27#5 (by decide) (by decide) 360#64 (by simp [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, P1.2, P2.2]
  refine go T code 72 (ex_add_imm 2#5 27#5 (by decide) (by decide) 400#12)
    (ex_add_imm 2#5 27#5 (by decide) (by decide) 400#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 73 (ex_add_imm 1#5 27#5 (by decide) (by decide) 96#12)
    (ex_add_imm 1#5 27#5 (by decide) (by decide) 96#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 74 (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 75 (ex_blr 5#5 (by decide)) (ex_blr 5#5 (by decide)) (by simp [leakedValues])
    rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  refine call_ghashXn T g1 g2 C1 C2 (ret := A b.pl 0xed84 (75 + 1)) (by simp) (by simp) m
    m16 m48 mm (by simp [h1.c]) (by simp [h2.c]) (by simp [h1.c])
    (by simp [h2.c]) (by simp [h1.c]) (by simp [h2.c])
    (by simp [a13]) (by simp [a23]) M1' M2' ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have F : ∀ (r t : BitVec 5 → BitVec 64) (x y z w u o : BitVec 64), RE b k left r →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
        upd (upd (upd (upd (upd (upd r 0#5 x) 5#5 y) 2#5 z) 1#5 w) 0#5 u) 30#5 o j) →
      RE b k left (upd t 7#5 (b.inp + wv k)) := by
    intro r t x y z w u o h K
    refine h.kept (fun j a c => ?_)
    rw [K j a c]
    have : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    simp [this 0#5 (by decide), this 5#5 (by decide), this 2#5 (by decide),
      this 1#5 (by decide), this 30#5 (by decide)]
  have R1 := M1.stkR64 112 (b.inp + wv k) (by have := S1'.len; omega) V1
  have R2 := M2.stkR64 112 (b.inp + wv k) (by have := S2'.len; omega) V2
  have R1' := M1.stkRead 112 8 (by have := S1'.len; omega)
  have R2' := M2.stkRead 112 8 (by have := S2'.len; omega)
  refine go T code 76 (ex_ldr64_sp 7#5 (by decide) 112#64 T.al (by exact R1'))
    (ex_ldr64_sp 7#5 (by decide) 112#64 T.al (by exact R2'))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, R1, R2]
  rw [h0] at U1 U2
  exact kNext h0 _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (F _ _ _ _ _ _ _ _ h1 K1)
    (F _ _ _ _ _ _ _ _ h2 K2) U1 U2 hpb S1' S2' M1 M2

/-! ## More than 3071 bytes left, or not -/

theorem join77 (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m : Nat)
    (hm : m = 0 ∨ left ≤ 15)
    (kLow : left ≤ 3071 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 123) (RE b k left)
      (Pn m))
    (kHigh : 3071 < left → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 83) (RE b k left)
      (PnP b 0)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 77) (RE b k left) (Pn m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  have hl : left < 2 ^ 64 := by have := h1.sum; have := h1.small; omega
  have l1 := S1.len
  have l2 := S2.len
  refine go T code 77 (ex_add_imm 0#5 27#5 (by decide) (by decide) 96#12)
    (ex_add_imm 0#5 27#5 (by decide) (by decide) 96#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [h1.c, h2.c, show (96#12).zeroExtend 64 = 96#64 from rfl]
  have W1 := M1.stkW64 112 (by omega)
  have W2 := M2.stkW64 112 (by omega)
  refine go T code 78 (ex_str64_sp 0#5 (by decide) 112#64 T.al (by exact W1.1))
    (ex_str64_sp 0#5 (by decide) 112#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1' := W1.2 (b.c + 96#64)
  have M2' := W2.2 (b.c + 96#64)
  have U1 := e1.keep (o := 112) (w := unpack64 (b.c + 96#64)) (by rw [unpack64_length]; omega)
    (by omega)
  have U2 := e2.keep (o := 112) (w := unpack64 (b.c + 96#64)) (by rw [unpack64_length]; omega)
    (by omega)
  have V1 := Slot.same stk1 112 (b.c + 96#64) (by omega)
  have V2 := Slot.same stk2 112 (b.c + 96#64) (by omega)
  have S1' := S1.local 112 (w := unpack64 (b.c + 96#64)) (by omega)
    (by rw [unpack64_length]; omega)
  have S2' := S2.local 112 (w := unpack64 (b.c + 96#64)) (by omega)
    (by rw [unpack64_length]; omega)
  generalize splice stk1 112 (unpack64 (b.c + 96#64)) = k1 at M1' U1 V1 S1'
  generalize splice stk2 112 (unpack64 (b.c + 96#64)) = k2 at M2' U2 V2 S2'
  generalize Memory.write64 m1 (b.fp + 112#64) (b.c + 96#64) = n1 at M1' C1 ⊢
  generalize Memory.write64 m2 (b.fp + 112#64) (b.c + 96#64) = n2 at M2' C2 ⊢
  refine go T code 79 (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c,
    show (64#12).zeroExtend 64 = 64#64 from rfl]
  have l1' := S1'.len
  have l2' := S2'.len
  have X1 := M1'.stkW64 120 (by omega)
  have X2 := M2'.stkW64 120 (by omega)
  refine go T code 80 (ex_str64_sp 0#5 (by decide) 120#64 T.al (by exact X1.1))
    (ex_str64_sp 0#5 (by decide) 120#64 T.al (by exact X2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have R : ∀ r : BitVec 5 → BitVec 64, RE b k left r →
      RE b k left (upd (upd r 0#5 (b.c + 96#64)) 0#5 (b.c + 64#64)) := fun r h =>
    h.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have W1' : PnP b m (splice k1 120 (unpack64 (b.c + 64#64))) :=
    ⟨U1.keep (by rw [unpack64_length]; omega) (by omega),
      V1.keep (by rw [unpack64_length]; omega) (by rw [unpack64_length]; omega),
      Slot.same _ _ _ (by omega)⟩
  have W2' : PnP b m (splice k2 120 (unpack64 (b.c + 64#64))) :=
    ⟨U2.keep (by rw [unpack64_length]; omega) (by omega),
      V2.keep (by rw [unpack64_length]; omega) (by rw [unpack64_length]; omega),
      Slot.same _ _ _ (by omega)⟩
  have S1'' := S1'.local 120 (w := unpack64 (b.c + 64#64)) (by omega)
    (by rw [unpack64_length]; omega)
  have S2'' := S2'.local 120 (w := unpack64 (b.c + 64#64)) (by omega)
    (by rw [unpack64_length]; omega)
  have M1'' := X1.2 (b.c + 64#64)
  have M2'' := X2.2 (b.c + 64#64)
  generalize splice k1 120 (unpack64 (b.c + 64#64)) = j1 at M1'' W1' S1''
  generalize splice k2 120 (unpack64 (b.c + 64#64)) = j2 at M2'' W2' S2''
  generalize Memory.write64 n1 (b.fp + 120#64) (b.c + 64#64) = q1 at M1'' C1 ⊢
  generalize Memory.write64 n2 (b.fp + 120#64) (b.c + 64#64) = q2 at M2'' C2 ⊢
  refine go T code 81 (ex_cmp_imm 23#5 (by decide) 3071#12)
    (ex_cmp_imm 23#5 (by decide) 3071#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 82 (ex_bcond .LS 164#64) (ex_bcond .LS 164#64) (by simp [leakedValues]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.cnt, h2.cnt, ls_cmp, wv_toNat hl,
    show ((3071#12).zeroExtend 64).toNat = 3071 from rfl, decide_eq_true_eq]
  by_cases h : left ≤ 3071
  · rw [if_pos h, br _ _ 82 123 164#64 (by decide)]
    exact kLow h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (R r1 h1) (R r2 h2) W1'.1 W2'.1 hpb
      S1'' S2'' M1'' M2''
  rw [if_neg h, A4]
  have m0 : m = 0 := by omega
  subst m0
  exact kHigh (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (R r1 h1) (R r2 h2) W1' W2' hpb
    S1'' S2'' M1'' M2''

/-! ## Pending AAD, or whole pending blocks -/

set_option maxHeartbeats 1000000 in
theorem merge (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m : Nat) (hm : m < 48)
    (hm16 : m % 16 = 0)
    (kJoin : (m = 0 ∨ left ≤ 15) →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 77) (RE b k left) (Pn m))
    (kHigh : 3071 < left → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 83) (RE b k left)
      (PnP b 0))
    (kBulk : 16 ≤ left → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 163)
      (fun r => RE b k left r ∧ r 3#5 = wv (16 * (left / 16))) (PnP b 0)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 223)
      (fun r => RE b k left r ∧ r 0#5 = wv (if m = 0 then 0 else 1)) (Pn m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  obtain ⟨h1, a10⟩ := h1
  obtain ⟨h2, a20⟩ := h2
  have hl : left < 2 ^ 64 := by have := h1.sum; have := h1.small; omega
  have l1 := S1.len
  have l2 := S2.len
  have x7 : r1 7#5 = b.inp + wv k := h1.inp
  have y7 : r2 7#5 = b.inp + wv k := h2.inp
  refine go T code 223 (ex_cmp32_imm' 0#5 (by decide) 0#12)
    (ex_cmp32_imm' 0#5 (by decide) 0#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [a10, a20]
  refine go T code 224 (ex_ccmp_imm 23#5 (by decide) 15#5 0#4 .NE)
    (ex_ccmp_imm 23#5 (by decide) 15#5 0#4 .NE)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [h1.cnt, h2.cnt]
  refine go T code 225 (ex_bcond .LS 18446744073709551024#64)
    (ex_bcond .LS 18446744073709551024#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  have w0 : ((wv (if m = 0 then 0 else 1)).truncate 32 = 0#32) ↔ m = 0 := by
    by_cases h : m = 0
    · rw [if_pos h]; exact iff_of_true rfl h
    · rw [if_neg h]; exact iff_of_false (by decide) h
  simp only [ls_ccmp, wv_toNat hl, w0, decide_eq_true_eq]
  by_cases h : m = 0 ∨ left ≤ 15
  · rw [if_pos h, br _ _ 225 77 18446744073709551024#64 (by decide)]
    exact kJoin h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  rw [if_neg h, A4]
  have P1 := M1.ghashPtr hpb
  have P2 := M2.ghashPtr hpb
  refine go T code 226 (ex_ldr64_gpr 5#5 27#5 (by decide) (by decide) 360#64 (by rw [h1.c]; exact P1.1))
    (ex_ldr64_gpr 5#5 27#5 (by decide) (by decide) 360#64 (by rw [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [h1.c, h2.c, P1.2, P2.2]
  refine go T code 227 (ex_add_imm 1#5 27#5 (by decide) (by decide) 96#12)
    (ex_add_imm 1#5 27#5 (by decide) (by decide) 96#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c,
    show (96#12).zeroExtend 64 = 96#64 from rfl]
  have R1 := M1.stkRead 104 4 (by omega)
  have R2 := M2.stkRead 104 4 (by omega)
  have V1 := M1.stkR32 104 _ (by omega) e1
  have V2 := M2.stkR32 104 _ (by omega) e2
  refine go T code 228 (ex_ldrw_sp 3#5 (by decide) 104#64 T.al (by exact R1))
    (ex_ldrw_sp 3#5 (by decide) 104#64 T.al (by exact R2))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, V1, V2,
    zext32_ofNat (show m < 2 ^ 32 by omega)]
  refine go T code 229 (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c,
    show (64#12).zeroExtend 64 = 64#64 from rfl]
  have Q1 := M1.storePair 112 (by omega) (b.c + 96#64) (b.c + 64#64)
  have Q2 := M2.storePair 112 (by omega) (b.c + 96#64) (b.c + 64#64)
  refine go T code 230 (ex_stp64_sp 1#5 0#5 (by decide) (by decide) 112#64 T.al (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 1#5 0#5 (by decide) (by decide) 112#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1' := Q1.2.2
  have M2' := Q2.2.2
  have T1 := slots2 stk1 112 (b.c + 96#64) (b.c + 64#64) (by omega)
  have T2 := slots2 stk2 112 (b.c + 96#64) (b.c + 64#64) (by omega)
  dsimp only at T1 T2
  have S1' : SavedN b.N (splice (splice stk1 112 (unpack64 (b.c + 96#64))) (112 + 8)
      (unpack64 (b.c + 64#64))) r01 :=
    (S1.local 112 (by omega) (by rw [unpack64_length]; omega)).local (112 + 8) (by omega)
      (by rw [unpack64_length]; omega)
  have S2' : SavedN b.N (splice (splice stk2 112 (unpack64 (b.c + 96#64))) (112 + 8)
      (unpack64 (b.c + 64#64))) r02 :=
    (S2.local 112 (by omega) (by rw [unpack64_length]; omega)).local (112 + 8) (by omega)
      (by rw [unpack64_length]; omega)
  have U1 : Slot4 (splice (splice stk1 112 (unpack64 (b.c + 96#64))) (112 + 8)
      (unpack64 (b.c + 64#64))) 104 (BitVec.ofNat 32 m) :=
    (e1.keep (o := 112) (w := unpack64 (b.c + 96#64)) (by rw [unpack64_length]; omega)
      (by omega)).keep (by
        rw [unpack64_length, splice_length _ _ _ (by rw [unpack64_length]; omega)]; omega)
      (by omega)
  have U2 : Slot4 (splice (splice stk2 112 (unpack64 (b.c + 96#64))) (112 + 8)
      (unpack64 (b.c + 64#64))) 104 (BitVec.ofNat 32 m) :=
    (e2.keep (o := 112) (w := unpack64 (b.c + 96#64)) (by rw [unpack64_length]; omega)
      (by omega)).keep (by
        rw [unpack64_length, splice_length _ _ _ (by rw [unpack64_length]; omega)]; omega)
      (by omega)
  generalize splice (splice stk1 112 (unpack64 (b.c + 96#64))) (112 + 8)
    (unpack64 (b.c + 64#64)) = k1 at M1' T1 S1' U1
  generalize splice (splice stk2 112 (unpack64 (b.c + 96#64))) (112 + 8)
    (unpack64 (b.c + 64#64)) = k2 at M2' T2 S2' U2
  generalize Memory.write64 (Memory.write64 m1 (b.fp + 112#64) (b.c + 96#64))
    (b.fp + 112#64 + 8#64) (b.c + 64#64) = n1 at M1' C1 ⊢
  generalize Memory.write64 (Memory.write64 m2 (b.fp + 112#64) (b.c + 96#64))
    (b.fp + 112#64 + 8#64) (b.c + 64#64) = n2 at M2' C2 ⊢
  refine go T code 231 (ex_add_imm 2#5 27#5 (by decide) (by decide) 400#12)
    (ex_add_imm 2#5 27#5 (by decide) (by decide) 400#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have l1' := S1'.len
  have l2' := S2'.len
  have W1 := M1'.stkW64 128 (by omega)
  have W2 := M2'.stkW64 128 (by omega)
  refine go T code 232 (ex_str64_sp 7#5 (by decide) 128#64 T.al (by exact W1.1))
    (ex_str64_sp 7#5 (by decide) 128#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, x7, y7] at C1 C2 ⊢
  have M1'' := W1.2 (b.inp + wv k)
  have M2'' := W2.2 (b.inp + wv k)
  have S1'' := S1'.local 128 (w := unpack64 (b.inp + wv k)) (by omega)
    (by rw [unpack64_length]; omega)
  have S2'' := S2'.local 128 (w := unpack64 (b.inp + wv k)) (by omega)
    (by rw [unpack64_length]; omega)
  have Z1 := Slot.same k1 128 (b.inp + wv k) (by omega)
  have Z2 := Slot.same k2 128 (b.inp + wv k) (by omega)
  have kp : ∀ (stk : List (BitVec 8)) (v : BitVec 64) (off : Nat) (u : BitVec 64),
      stk.length = 144 → off + 8 ≤ 128 → Slot stk off u →
      Slot (splice stk 128 (unpack64 v)) off u := fun stk v off u hl h s =>
    s.keep (by rw [unpack64_length]; omega) (by rw [unpack64_length]; omega)
  have U1' : PnP b m (splice k1 128 (unpack64 (b.inp + wv k))) :=
    ⟨U1.keep (by rw [unpack64_length]; omega) (by omega),
      kp _ _ _ _ (by omega) (by omega) T1.2.1, kp _ _ _ _ (by omega) (by omega) T1.2.2.1⟩
  have U2' : PnP b m (splice k2 128 (unpack64 (b.inp + wv k))) :=
    ⟨U2.keep (by rw [unpack64_length]; omega) (by omega),
      kp _ _ _ _ (by omega) (by omega) T2.2.1, kp _ _ _ _ (by omega) (by omega) T2.2.2.1⟩
  generalize splice k1 128 (unpack64 (b.inp + wv k)) = j1 at M1'' S1'' U1' Z1
  generalize splice k2 128 (unpack64 (b.inp + wv k)) = j2 at M2'' S2'' U2' Z2
  generalize Memory.write64 n1 (b.fp + 128#64) (b.inp + wv k) = q1 at M1'' C1 ⊢
  generalize Memory.write64 n2 (b.fp + 128#64) (b.inp + wv k) = q2 at M2'' C2 ⊢
  refine go T code 233 (ex_blr 5#5 (by decide)) (ex_blr 5#5 (by decide)) (by simp [leakedValues])
    rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  refine call_ghashXn T g1 g2 C1 C2 (ret := A b.pl 0xed84 (233 + 1)) (by simp) (by simp) m
    (by omega) (by omega) hm16 (by simp) (by simp) (by simp) (by simp)
    (by simp [h1.c]) (by simp [h2.c]) (by simp) (by simp) M1'' M2'' ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have F : ∀ (r t : BitVec 5 → BitVec 64) (x y z w u o : BitVec 64), RE b k left r →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
        upd (upd (upd (upd (upd (upd r 5#5 x) 1#5 y) 3#5 z) 0#5 w) 2#5 u) 30#5 o j) →
      RE b k left (upd t 7#5 (b.inp + wv k)) := by
    intro r t x y z w u o h K
    refine h.kept (fun j a c => ?_)
    rw [K j a c]
    have : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    simp [this 0#5 (by decide), this 5#5 (by decide), this 2#5 (by decide),
      this 1#5 (by decide), this 3#5 (by decide), this 30#5 (by decide)]
  have R1' := F _ _ _ _ _ _ _ _ h1 K1
  have R2' := F _ _ _ _ _ _ _ _ h2 K2
  clear K1 K2 F
  have l1'' := S1''.len
  have l2'' := S2''.len
  have Y1 := M1.stkR64 128 (b.inp + wv k) (by omega) Z1
  have Y2 := M2.stkR64 128 (b.inp + wv k) (by omega) Z2
  have Y1' := M1.stkRead 128 8 (by omega)
  have Y2' := M2.stkRead 128 8 (by omega)
  refine go T code 234 (ex_ldr64_sp 7#5 (by decide) 128#64 T.al (by exact Y1'))
    (ex_ldr64_sp 7#5 (by decide) 128#64 T.al (by exact Y2'))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, Y1, Y2]
  refine go T code 235 (ex_cmp_imm 23#5 (by decide) 3071#12)
    (ex_cmp_imm 23#5 (by decide) 3071#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have z23a : upd t1 7#5 (b.inp + wv k) 23#5 = wv left := R1'.cnt
  have z23b : upd t2 7#5 (b.inp + wv k) 23#5 = wv left := R2'.cnt
  rw [z23a, z23b]
  refine go T code 236 (ex_bcond .LS 28#64) (ex_bcond .LS 28#64) (by simp [leakedValues]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [ls_cmp, wv_toNat hl, show ((3071#12).zeroExtend 64).toNat = 3071 from rfl,
    decide_eq_true_eq]
  have Xz1 := M1.stkW32 104 (by omega)
  have Xz2 := M2.stkW32 104 (by omega)
  have S1z := S1''.local 104 (w := leBytes 4 0#32) (by omega) (by rw [leBytes_length]; omega)
  have S2z := S2''.local 104 (w := leBytes 4 0#32) (by omega) (by rw [leBytes_length]; omega)
  have U1z : PnP b 0 (splice j1 104 (leBytes 4 0#32)) :=
    ⟨Slot4.same _ _ _ (by omega),
      U1'.2.1.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega),
      U1'.2.2.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega)⟩
  have U2z : PnP b 0 (splice j2 104 (leBytes 4 0#32)) :=
    ⟨Slot4.same _ _ _ (by omega),
      U2'.2.1.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega),
      U2'.2.2.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega)⟩
  by_cases hh : left ≤ 3071
  · rw [if_pos hh, br _ _ 236 243 28#64 (by decide)]
    refine go T code 243 (ex_and_imm 3#5 23#5 (by decide) (by decide) 18446744073709551600#64)
      (ex_and_imm 3#5 23#5 (by decide) (by decide) 18446744073709551600#64)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [z23a, z23b, and_m16 hl]
    refine go T code 244 (ex_strw_xzr_sp 104#64 T.al (by exact Xz1.1))
      (ex_strw_xzr_sp 104#64 T.al (by exact Xz2.1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    refine go T code 245 (ex_b 18446744073709551288#64)
      (ex_b 18446744073709551288#64)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [br _ _ (244 + 1) 163 18446744073709551288#64 (by decide)]
    have R : ∀ r : BitVec 5 → BitVec 64, RE b k left r →
        RE b k left (upd r 3#5 (wv (16 * (left / 16)))) := fun r h =>
      h.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    exact kBulk (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨R _ R1', by simp⟩
      ⟨R _ R2', by simp⟩ U1z U2z hpb S1z S2z (Xz1.2 _) (Xz2.2 _)
  · rw [if_neg hh, A4]
    refine go T code 237 (ex_strw_xzr_sp 104#64 T.al (by exact Xz1.1))
      (ex_strw_xzr_sp 104#64 T.al (by exact Xz2.1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    refine go T code 238 (ex_b 18446744073709550996#64)
      (ex_b 18446744073709550996#64)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [br _ _ (237 + 1) 83 18446744073709550996#64 (by decide)]
    exact kHigh (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 R1' R2' U1z U2z hpb S1z S2z
      (Xz1.2 _) (Xz2.2 _)

set_option maxHeartbeats 1000000 in
/-- Pending AAD and data. -/
theorem pend (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left : Nat)
    (kMerge : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 223)
      (fun r => RE b k left r ∧ r 0#5 = wv (if (16 : Nat) = 0 then 0 else 1)) (Pn 16)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 213) (RE b k left) (fun _ => True) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 _ _ hpb S1 S2 M1 M2
  have e8 : b.c + 64#64 + 8#64 = b.c + 72#64 := by bv_omega
  have e9 : b.c + 400#64 + 8#64 = b.c + 408#64 := by bv_omega
  have a1 := M1.ctxRead 64 8 (by omega)
  have a2 := M2.ctxRead 64 8 (by omega)
  have b1 := M1.ctxRead 72 8 (by omega)
  have b2 := M2.ctxRead 72 8 (by omega)
  refine go T code 213 (ex_ldp64_gpr 2#5 3#5 27#5 (by decide) (by decide) (by decide) 64#64 (by rw [h1.c]; exact a1) (by rw [h1.c, e8]; exact b1))
    (ex_ldp64_gpr 2#5 3#5 27#5 (by decide) (by decide) (by decide) 64#64 (by rw [h2.c]; exact a2) (by rw [h2.c, e8]; exact b2))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 214 (ex_movz32' 1#5 (by decide) 16#16)
    (ex_movz32' 1#5 (by decide) 16#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have y1 := M1.ctxRead 12 4 (by omega)
  have y2 := M2.ctxRead 12 4 (by omega)
  refine go T code 215 (ex_ldrw 25#5 27#5 (by decide) (by decide) 12#64 (by simp [h1.c]; exact y1))
    (ex_ldrw 25#5 27#5 (by decide) (by decide) 12#64 (by simp [h2.c]; exact y2))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 216 (ex_movz32' 0#5 (by decide) 1#16)
    (ex_movz32' 0#5 (by decide) 1#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have W1 := M1.ctxW64 64 (by unfold Sec; omega)
  have W2 := M2.ctxW64 64 (by unfold Sec; omega)
  have U1 := (M1.ctxW64 72 (by unfold Sec; omega)).1
  have U2 := (M2.ctxW64 72 (by unfold Sec; omega)).1
  refine go T code 217 (ex_stp64_xzr 27#5 (by decide) 64#64 (by simp [h1.c]; exact W1.1) (by simp [h1.c, e8]; exact U1))
    (ex_stp64_xzr 27#5 (by decide) 64#64 (by simp [h2.c]; exact W2.1) (by simp [h2.c, e8]; exact U2))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, e8] at C1 C2 ⊢
  have M1' := ((W1.2 0#64).ctxW64 72 (by unfold Sec; omega)).2 0#64
  have M2' := ((W2.2 0#64).ctxW64 72 (by unfold Sec; omega)).2 0#64
  generalize Memory.write64 (Memory.write64 m1 (b.c + 64#64) 0#64) (b.c + 72#64) 0#64 = n1
    at M1' C1 ⊢
  generalize Memory.write64 (Memory.write64 m2 (b.c + 64#64) 0#64) (b.c + 72#64) 0#64 = n2
    at M2' C2 ⊢
  have l1 := S1.len
  have l2 := S2.len
  have X1 := M1'.stkW32 104 (by omega)
  have X2 := M2'.stkW32 104 (by omega)
  refine go T code 218 (ex_strw_sp 1#5 (by decide) 104#64 T.al (by exact X1.1))
    (ex_strw_sp 1#5 (by decide) 104#64 T.al (by exact X2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  have z16 : BitVec.truncate 32 (BitVec.zeroExtend 64 16#16) = BitVec.ofNat 32 16 := rfl
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, z16] at C1 C2 ⊢
  have M1'' := X1.2 (BitVec.ofNat 32 16)
  have M2'' := X2.2 (BitVec.ofNat 32 16)
  have V1 := Slot4.same stk1 104 (BitVec.ofNat 32 16) (by omega)
  have V2 := Slot4.same stk2 104 (BitVec.ofNat 32 16) (by omega)
  have S1' := S1.local 104 (w := leBytes 4 (BitVec.ofNat 32 16)) (by omega)
    (by rw [leBytes_length]; omega)
  have S2' := S2.local 104 (w := leBytes 4 (BitVec.ofNat 32 16)) (by omega)
    (by rw [leBytes_length]; omega)
  generalize splice stk1 104 (leBytes 4 (BitVec.ofNat 32 16)) = k1 at M1'' V1 S1'
  generalize splice stk2 104 (leBytes 4 (BitVec.ofNat 32 16)) = k2 at M2'' V2 S2'
  generalize Memory.write32 n1 (b.fp + 104#64) (BitVec.ofNat 32 16) = q1 at M1'' C1 ⊢
  generalize Memory.write32 n2 (b.fp + 104#64) (BitVec.ofNat 32 16) = q2 at M2'' C2 ⊢
  refine go T code 219 (ex_rev32 1#5 25#5 (by decide) (by decide))
    (ex_rev32 1#5 25#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have l1' := S1'.len
  have l2' := S2'.len
  have Y1 := M1''.stkW32 108 (by omega)
  have Y2 := M2''.stkW32 108 (by omega)
  refine go T code 220 (ex_strw_sp 1#5 (by decide) 108#64 T.al (by exact Y1.1))
    (ex_strw_sp 1#5 (by decide) 108#64 T.al (by exact Y2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  have V1' := fun v => V1.keep (o := 108) (w := leBytes 4 (v : BitVec 32))
    (by rw [leBytes_length]; omega) (by omega)
  have V2' := fun v => V2.keep (o := 108) (w := leBytes 4 (v : BitVec 32))
    (by rw [leBytes_length]; omega) (by omega)
  have S1'' := fun v => S1'.local 108 (w := leBytes 4 (v : BitVec 32)) (by omega)
    (by rw [leBytes_length]; omega)
  have S2'' := fun v => S2'.local 108 (w := leBytes 4 (v : BitVec 32)) (by omega)
    (by rw [leBytes_length]; omega)
  have N1 := fun v => Y1.2 v
  have N2 := fun v => Y2.2 v
  have Z1 := fun v => (N1 v).pubW32 380 36 (by omega)
  have Z2 := fun v => (N2 v).pubW32 380 36 (by omega)
  have ZP1 := (M1''.pubW32 380 36 (by omega)).1
  refine go T code 221 (ex_strw_xzr 27#5 (by decide) 380#64
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c]; exact (Z1 _).1))
    (ex_strw_xzr 27#5 (by decide) 380#64
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h2.c]; exact (Z2 _).1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c] at C1 C2 ⊢
  have hpb' := hpb.ares32 0#32 (by decide)
  have K1 := fun v => (Z1 v).2 0#32
  have K2 := fun v => (Z2 v).2 0#32
  have L1 := fun v => (K1 v).ctxW64 400 (by unfold Sec; omega)
  have L2 := fun v => (K2 v).ctxW64 400 (by unfold Sec; omega)
  have H1 := fun v => ((K1 v).ctxW64 408 (by unfold Sec; omega)).1
  have H2 := fun v => ((K2 v).ctxW64 408 (by unfold Sec; omega)).1
  refine go T code 222 (ex_stp64_gpr 2#5 3#5 27#5 (by decide) (by decide) (by decide) 400#64
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c]; exact (L1 _).1)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, e9]; exact H1 _))
    (ex_stp64_gpr 2#5 3#5 27#5 (by decide) (by decide) (by decide) 400#64
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h2.c]; exact (L2 _).1)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h2.c, e9]; exact H2 _))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, e9]
    at C1 C2 ⊢
  have F1 := fun v x y => (((L1 v).2 x).ctxW64 408 (by unfold Sec; omega)).2 y
  have F2 := fun v x y => (((L2 v).2 x).ctxW64 408 (by unfold Sec; omega)).2 y
  have R : ∀ (r : BitVec 5 → BitVec 64) (x y z w u : BitVec 64), RE b k left r →
      RE b k left (upd (upd (upd (upd (upd (upd r 2#5 x) 3#5 y) 1#5 z) 25#5 w) 0#5
        ((1#16).zeroExtend 64)) 1#5 u) := fun r x y z w u h =>
    h.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine kMerge _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 ⟨R _ _ _ _ _ _ h1, ?_⟩
    ⟨R _ _ _ _ _ _ h2, ?_⟩ (V1' _) (V2' _) hpb' (S1'' _) (S2'' _) (F1 _ _ _) (F2 _ _ _)
  · simp
  · simp

/-- No pending AAD and a whole number of blocks pending. -/
theorem c121 (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m : Nat) (hm : m < 48)
    (kMerge : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 223)
      (fun r => RE b k left r ∧ r 0#5 = wv (if m = 0 then 0 else 1)) (Pn m)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 239)
      (fun r => RE b k left r ∧ r 3#5 = wv m) (fun _ => True) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 _ _ hpb S1 S2 M1 M2
  obtain ⟨h1, a13⟩ := h1
  obtain ⟨h2, a23⟩ := h2
  have l1 := S1.len
  have l2 := S2.len
  refine go T code 239 (ex_cmp32_imm' 3#5 (by decide) 0#12)
    (ex_cmp32_imm' 3#5 (by decide) 0#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [a13, a23]
  have W1 := M1.stkW32 104 (by omega)
  have W2 := M2.stkW32 104 (by omega)
  refine go T code 240 (ex_strw_sp 3#5 (by decide) 104#64 T.al (by exact W1.1))
    (ex_strw_sp 3#5 (by decide) 104#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [a13, a23, wv_trunc (show m < 2 ^ 32 by omega)] at C1 C2 ⊢
  refine go T code 241 (ex_csinc32 0#5 (by decide) .EQ)
    (ex_csinc32 0#5 (by decide) .EQ)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 242 (ex_b 18446744073709551540#64)
    (ex_b 18446744073709551540#64)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [br _ _ (241 + 1) 223 18446744073709551540#64 (by decide)]
  have v : (if ConditionHolds .EQ (AddWithCarry32 (BitVec.ofNat 32 m)
      (~~~(((0#12).zeroExtend 64).truncate 32)) true).2 = true then (0#64) else 1#64) =
      wv (if m = 0 then 0 else 1) := by
    rw [show (((0#12).zeroExtend 64).truncate 32 : BitVec 32) = 0#32 from rfl]
    simp only [ConditionHolds, cmp32_z, decide_eq_true_eq]
    have : BitVec.ofNat 32 m = 0#32 ↔ m = 0 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp
    simp only [this]
    split <;> rfl
  have R : ∀ (r : BitVec 5 → BitVec 64) (x : BitVec 64), RE b k left r →
      RE b k left (upd r 0#5 x) := fun r x h =>
    h.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine kMerge _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨R _ _ h1, ?_⟩ ⟨R _ _ h2, ?_⟩
    (Slot4.same _ _ _ (by omega)) (Slot4.same _ _ _ (by omega)) hpb
    (S1.local 104 (by omega) (by rw [leBytes_length]; omega))
    (S2.local 104 (by omega) (by rw [leBytes_length]; omega)) (W1.2 _) (W2.2 _)
  · rw [upd_same]; exact v
  · rw [upd_same]; exact v

end

end AesGcmCtGcm.Dec
end

section
/-! # `CRYPTO_gcm128_decrypt`: the byte loops -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.Dec

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.B
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop}
  {r01 r02 : BitVec 5 → BitVec 64}

set_option maxHeartbeats 1000000 in
/-- The first byte loop (indices 53–67). -/
theorem headLoop (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (m : Nat) (hm : m < 48)
    (kEnd : ∀ i, i < b.n → m % 16 + i < 16 → ContS b s1 s2 stop₁ stop₂ r01 r02
      (A b.pl 0xed84 68)
      (fun r => RE b (i + 1) (b.n - (i + 1)) r ∧ r 3#5 = wv (m + i + 1) ∧
        r 4#5 = wv ((m % 16 + i + 1) % 16)) (Pn ((m % 16 + i + 1) % 16))) :
    ∀ left i, i + left = b.n → 0 < left → m % 16 + i < 16 →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 53)
        (fun r => RE b i left r ∧ r 3#5 = wv (m + i)) (Pn (m % 16 + i)) := by
  intro left
  induction left with
  | zero => intro i _ h; omega
  | succ left ih =>
    intro i hi _ hq c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb
      S1 S2 M1 M2
    obtain ⟨h1, a3⟩ := h1
    obtain ⟨h2, b3⟩ := h2
    have small := h1.small
    have hmq : m + i < 48 := by omega
    have z32 : ∀ x : Nat, x < 2 ^ 32 → ((wv x).truncate 32).zeroExtend 64 = wv x := fun x h => by
      rw [wv_trunc h, zext32_ofNat h]
    have l1 := S1.len
    have l2 := S2.len
    have R1 := M1.stkRead 104 4 (by omega)
    have R2 := M2.stkRead 104 4 (by omega)
    have V1 := M1.stkR32 104 _ (by omega) e1
    have V2 := M2.stkR32 104 _ (by omega) e2
    refine go T code 53 (ex_ldrw_sp 4#5 (by decide) 104#64 T.al (by exact R1))
      (ex_ldrw_sp 4#5 (by decide) 104#64 T.al (by exact R2))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, V1, V2,
      zext32_ofNat (show m % 16 + i < 2 ^ 32 by omega)]
    refine go T code 54 (ex_addext 1#5 27#5 3#5 (by decide) (by decide) (by decide))
      (ex_addext 1#5 27#5 3#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, a3, b3,
      z32 (m + i) (by omega)]
    have I1 := M1.inRead T.ok1 i 1 (by omega)
    have I2 := M2.inRead T.ok2 i 1 (by omega)
    have x7 : r1 7#5 = b.inp + wv i := h1.inp
    have y7 : r2 7#5 = b.inp + wv i := h2.inp
    have x26 : r1 26#5 = b.out + wv i := h1.out
    have y26 : r2 26#5 = b.out + wv i := h2.out
    refine go T code 55 (ex_ldrb_post 0#5 7#5 (by decide) (by decide) (by decide) 1#64 (by simp [h1.inp]; exact I1))
      (ex_ldrb_post 0#5 7#5 (by decide) (by decide) (by decide) 1#64 (by simp [h2.inp]; exact I2))
      (by simp [leakedValues, evalAddrMode, h1.inp, h2.inp]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 56 (ex_sub_imm 23#5 23#5 (by decide) (by decide) 1#12)
      (ex_sub_imm 23#5 23#5 (by decide) (by decide) 1#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have e20 : wv (left + 1) - (1#12).zeroExtend 64 = wv left := by
      rw [show (1#12).zeroExtend 64 = wv 1 from rfl, wv_sub (by omega)]; rfl
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.cnt, h2.cnt, e20]
    refine go T code 57 (ex_add32_imm 24#5 4#5 (by decide) (by decide) 1#12)
      (ex_add32_imm 24#5 4#5 (by decide) (by decide) 1#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have e24 : ((wv (m % 16 + i)).truncate 32 + (1#12).zeroExtend 32).zeroExtend 64 =
        wv (m % 16 + i + 1) := by
      rw [show (1#12).zeroExtend 32 = (wv 1).truncate 32 from rfl, wv_add32 (by omega)]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, e24]
    refine go T code 58 (ex_add32_imm 3#5 3#5 (by decide) (by decide) 1#12)
      (ex_add32_imm 3#5 3#5 (by decide) (by decide) 1#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have e3 : ((wv (m + i)).truncate 32 + (1#12).zeroExtend 32).zeroExtend 64 =
        wv (m + i + 1) := by
      rw [show (1#12).zeroExtend 32 = (wv 1).truncate 32 from rfl, wv_add32 (by omega)]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a3, b3, e3]
    refine go T code 59 (ex_addext 2#5 27#5 4#5 (by decide) (by decide) (by decide))
      (ex_addext 2#5 27#5 4#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c,
      z32 (m % 16 + i) (by omega)]
    have ex : b.c + wv (m + i) + 400#64 = b.c + BitVec.ofNat 64 (m + i + 400) :=
      add_add_ofNat b.c (m + i) 400
    have Wa1 := fun v => (M1.ctxW8 (m + i + 400) (by unfold Sec; omega)).2 v
    have Wa2 := fun v => (M2.ctxW8 (m + i + 400) (by unfold Sec; omega)).2 v
    have WP1 := (M1.ctxW8 (m + i + 400) (by unfold Sec; omega)).1
    have WP2 := (M2.ctxW8 (m + i + 400) (by unfold Sec; omega)).1
    refine go T code 60 (ex_strb_off 0#5 1#5 (by decide) (by decide) 400#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ex]; exact WP1))
      (ex_strb_off 0#5 1#5 (by decide) (by decide) 400#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ex]; exact WP2))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ex] at C1 C2 ⊢
    refine go T code 61 (ex_ands32 4#5 24#5 (by decide) (by decide) 64424509455#64)
      (ex_ands32 4#5 24#5 (by decide) (by decide) 64424509455#64)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false,
      wv_and15 (show m % 16 + i + 1 < 2 ^ 32 by omega),
      zext32_ofNat (show (m % 16 + i + 1) % 16 < 2 ^ 32 by omega)]
    have W1 := fun v => (Wa1 v).stkW32 104 (by omega)
    have W2 := fun v => (Wa2 v).stkW32 104 (by omega)
    refine go T code 62 (ex_strw_sp 4#5 (by decide) 104#64 T.al (by exact (W1 _).1))
      (ex_strw_sp 4#5 (by decide) 104#64 T.al (by exact (W2 _).1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false,
      wv_trunc (show (m % 16 + i + 1) % 16 < 2 ^ 32 by omega)] at C1 C2 ⊢
    have M1' := fun v => (W1 v).2 (BitVec.ofNat 32 ((m % 16 + i + 1) % 16))
    have M2' := fun v => (W2 v).2 (BitVec.ofNat 32 ((m % 16 + i + 1) % 16))
    have U1 := Slot4.same stk1 104 (BitVec.ofNat 32 ((m % 16 + i + 1) % 16)) (by omega)
    have U2 := Slot4.same stk2 104 (BitVec.ofNat 32 ((m % 16 + i + 1) % 16)) (by omega)
    have S1' := S1.local 104 (w := leBytes 4 (BitVec.ofNat 32 ((m % 16 + i + 1) % 16)))
      (by omega) (by rw [leBytes_length]; omega)
    have S2' := S2.local 104 (w := leBytes 4 (BitVec.ofNat 32 ((m % 16 + i + 1) % 16)))
      (by omega) (by rw [leBytes_length]; omega)
    generalize splice stk1 104 (leBytes 4 (BitVec.ofNat 32 ((m % 16 + i + 1) % 16))) = k1
      at M1' U1 S1'
    generalize splice stk2 104 (leBytes 4 (BitVec.ofNat 32 ((m % 16 + i + 1) % 16))) = k2
      at M2' U2 S2'
    refine go T code 63 (ex_ccmp_imm 23#5 (by decide) 0#5 4#4 .NE)
      (ex_ccmp_imm 23#5 (by decide) 0#5 4#4 .NE)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    have ek : ∀ x : Nat, b.c + wv x + 16#64 = b.c + BitVec.ofNat 64 (x + 16) := fun x =>
      add_add_ofNat b.c x 16
    have E1 := fun v => (M1' v).ctxRead (m % 16 + i + 16) 1 (by omega)
    have E2 := fun v => (M2' v).ctxRead (m % 16 + i + 16) 1 (by omega)
    refine go T code 64 (ex_ldrb 1#5 2#5 (by decide) (by decide) 16#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ek]; exact E1 _))
      (ex_ldrb 1#5 2#5 (by decide) (by decide) 16#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ek]; exact E2 _))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 65 (ex_eor32 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (ex_eor32 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have O1 := fun v => (M1' v).outW8 T.ok1 i (by omega)
    have O2 := fun v => (M2' v).outW8 T.ok2 i (by omega)
    refine go T code 66 (ex_strb_post 0#5 26#5 (by decide) (by decide) 1#64 (by simp [h1.out]; exact (O1 _).1))
      (ex_strb_post 0#5 26#5 (by decide) (by decide) 1#64 (by simp [h2.out]; exact (O2 _).1))
      (by simp [leakedValues, evalAddrMode, h1.out, h2.out]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, x26, y26] at C1 C2 ⊢
    refine go T code 67 (ex_bcond .NE 18446744073709551560#64)
      (ex_bcond .NE 18446744073709551560#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    have w0 : (BitVec.ofNat 32 ((m % 16 + i + 1) % 16) ≠ 0#32 ∧ wv left ≠ 0#64) ↔
        ((m % 16 + i + 1) % 16 ≠ 0 ∧ left ≠ 0) := by
      have e1 : BitVec.ofNat 32 ((m % 16 + i + 1) % 16) = 0#32 ↔ (m % 16 + i + 1) % 16 = 0 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp
      have e2 : wv left = 0#64 ↔ left = 0 := by
        rw [← BitVec.toNat_inj, wv_toNat (by omega)]; simp
      rw [Ne, Ne, e1, e2]
    simp only [ne_ands_ccmp, w0, decide_eq_true_eq]
    have R : ∀ (r : BitVec 5 → BitVec 64), RE b i (left + 1) r →
        ∀ t : BitVec 5 → BitVec 64, t 27#5 = r 27#5 → t 20#5 = r 20#5 → t 21#5 = r 21#5 →
          t 23#5 = wv left → t 7#5 = b.inp + wv i + 1#64 → t 26#5 = b.out + wv i + 1#64 →
          RE b (i + 1) left t := by
      intro r h t a b' c d e f
      exact ⟨a.trans h.c, b'.trans h.enc, c.trans h.kp, d, e.trans (add_add_ofNat _ i 1),
        f.trans (add_add_ofNat _ i 1), by have := h.sum; omega, h.small⟩
    by_cases hc : (m % 16 + i + 1) % 16 ≠ 0 ∧ left ≠ 0
    · rw [if_pos hc, br _ _ 67 53 18446744073709551560#64 (by decide)]
      have e : (m % 16 + i + 1) % 16 = m % 16 + (i + 1) := by omega
      rw [e] at U1 U2
      refine ih (i + 1) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
        ⟨R r1 h1 _ (by simp) (by simp) (by simp) (by simp) (by simp [x7]) (by simp [x26]), ?_⟩
        ⟨R r2 h2 _ (by simp) (by simp) (by simp) (by simp) (by simp [y7]) (by simp [y26]), ?_⟩
        U1 U2 hpb S1' S2' ((O1 _).2 _) ((O2 _).2 _)
      · simp [Nat.add_assoc]
      · simp [Nat.add_assoc]
    · rw [if_neg hc, A4]
      have hi' : i < b.n := by omega
      have eL : b.n - (i + 1) = left := by omega
      refine kEnd i hi' hq _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ?_ ?_ U1 U2 hpb S1' S2'
        ((O1 _).2 _) ((O2 _).2 _)
      · rw [eL]
        exact ⟨R r1 h1 _ (by simp) (by simp) (by simp) (by simp) (by simp [x7])
          (by simp [x26]), by simp, by simp⟩
      · rw [eL]
        exact ⟨R r2 h2 _ (by simp) (by simp) (by simp) (by simp) (by simp [y7])
          (by simp [y26]), by simp, by simp⟩

/-- In the loop over the last partial block. -/
abbrev PTail (b : Pm) (k left j : Nat) : (BitVec 5 → BitVec 64) → Prop :=
  fun r => r 27#5 = b.c ∧ r 7#5 = b.inp + wv k ∧ r 26#5 = b.out + wv k ∧
    r 19#5 = b.c + 16#64 ∧ r 23#5 = wv left ∧ r 2#5 = wv j ∧ r 1#5 = wv (left - 1)

set_option maxHeartbeats 1000000 in
/-- The loop over the last partial block (indices 139–149). -/
theorem tailLoop (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m : Nat)
    (hsum : k + left = b.n) (hl : left < 16) (hm : m + left ≤ 48)
    (kEnd : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 150)
      (fun r => r 27#5 = b.c ∧ r 1#5 = wv (left - 1)) (Pn m)) :
    ∀ d j, j + d = left → 0 < d →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 139) (PTail b k left j) (Pn m) := by
  intro d
  induction d with
  | zero => intro j _ h; omega
  | succ d ih =>
    intro j hj _ c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1
      S2 M1 M2
    obtain ⟨a27, a7, a26, a19, a23, a2, a1⟩ := h1
    obtain ⟨b27, b7, b26, b19, b23, b2, b1⟩ := h2
    have l1 := S1.len
    have l2 := S2.len
    have R1 := M1.stkRead 104 4 (by omega)
    have R2 := M2.stkRead 104 4 (by omega)
    have V1 := M1.stkR32 104 _ (by omega) e1
    have V2 := M2.stkR32 104 _ (by omega) e2
    refine go T code 139 (ex_ldrw_sp 0#5 (by decide) 104#64 T.al (by exact R1))
      (ex_ldrw_sp 0#5 (by decide) 104#64 T.al (by exact R2))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, V1, V2,
      zext32_ofNat (show m < 2 ^ 32 by omega)]
    refine go T code 140 (ex_add32 3#5 0#5 2#5 (by decide) (by decide) (by decide))
      (ex_add32 3#5 0#5 2#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a2, b2,
      wv_add32 (show m + j < 2 ^ 32 by omega)]
    have eI : ∀ p : BitVec 64, p + wv k + wv j = p + wv (k + j) := fun p => add_add_ofNat p k j
    have I1 := M1.inRead T.ok1 (k + j) 1 (by omega)
    have I2 := M2.inRead T.ok2 (k + j) 1 (by omega)
    refine go T code 141 (ex_ldrb_reg 0#5 7#5 2#5 (by decide) (by decide) (by decide) (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a7, a2, eI]; exact I1))
      (ex_ldrb_reg 0#5 7#5 2#5 (by decide) (by decide) (by decide) (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b7, b2, eI]; exact I2))
      (by simp [leakedValues, evalAddrMode, a7, b7, a2, b2]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have es : b.c + shift64 (wv (m + j)) .LSL 0 = b.c + wv (m + j) := by
      rw [show shift64 (wv (m + j)) .LSL 0 = wv (m + j) from BitVec.shiftLeft_zero _]
    refine go T code 142 (ex_add_shift 3#5 27#5 3#5 (by decide) (by decide) (by decide) .LSL 0)
      (ex_add_shift 3#5 27#5 3#5 (by decide) (by decide) (by decide) .LSL 0)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a27, b27, es]
    have eX : b.c + wv (m + j) + 400#64 = b.c + BitVec.ofNat 64 (m + j + 400) :=
      add_add_ofNat b.c (m + j) 400
    have Wa1 := fun v => (M1.ctxW8 (m + j + 400) (by unfold Sec; omega)).2 v
    have Wa2 := fun v => (M2.ctxW8 (m + j + 400) (by unfold Sec; omega)).2 v
    have WP1 := (M1.ctxW8 (m + j + 400) (by unfold Sec; omega)).1
    have WP2 := (M2.ctxW8 (m + j + 400) (by unfold Sec; omega)).1
    refine go T code 143 (ex_strb_off 0#5 3#5 (by decide) (by decide) 400#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, eX]; exact WP1))
      (ex_strb_off 0#5 3#5 (by decide) (by decide) 400#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, eX]; exact WP2))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, eX] at C1 C2 ⊢
    have eK : b.c + 16#64 + wv j = b.c + BitVec.ofNat 64 (16 + j) := add_add_ofNat b.c 16 j
    have E1 := fun v => (Wa1 v).ctxRead (16 + j) 1 (by omega)
    have E2 := fun v => (Wa2 v).ctxRead (16 + j) 1 (by omega)
    refine go T code 144 (ex_ldrb_reg 3#5 19#5 2#5 (by decide) (by decide) (by decide) (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a19, a2, eK]; exact E1 _))
      (ex_ldrb_reg 3#5 19#5 2#5 (by decide) (by decide) (by decide) (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b19, b2, eK]; exact E2 _))
      (by simp [leakedValues, evalAddrMode, a19, b19, a2, b2]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 145 (ex_eor32 0#5 0#5 3#5 (by decide) (by decide) (by decide))
      (ex_eor32 0#5 0#5 3#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have O1 := fun v => (Wa1 v).outW8 T.ok1 (k + j) (by omega)
    have O2 := fun v => (Wa2 v).outW8 T.ok2 (k + j) (by omega)
    refine go T code 146 (ex_strb_reg 0#5 26#5 2#5 (by decide) (by decide) (by decide) (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a26, a2, eI]; exact (O1 _).1))
      (ex_strb_reg 0#5 26#5 2#5 (by decide) (by decide) (by decide) (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b26, b2, eI]; exact (O2 _).1))
      (by simp [leakedValues, evalAddrMode, a26, b26, a2, b2]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a26, b26, a2, b2, eI]
      at C1 C2 ⊢
    have e0 : wv j + (1#12).zeroExtend 64 = wv (j + 1) := wv_add j 1
    refine go T code 147 (ex_add_imm 2#5 2#5 (by decide) (by decide) 1#12)
      (ex_add_imm 2#5 2#5 (by decide) (by decide) 1#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a2, b2, e0]
    refine go T code 148 (ex_cmp_reg 2#5 23#5 (by decide) (by decide))
      (ex_cmp_reg 2#5 23#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a23, b23]
    refine go T code 149 (ex_bcond .NE 18446744073709551576#64)
      (ex_bcond .NE 18446744073709551576#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    have ne : wv (j + 1) ≠ wv left ↔ j + 1 ≠ left := by
      rw [Ne, Ne, ← BitVec.toNat_inj, wv_toNat (by omega), wv_toNat (by omega)]
    simp only [ne_cmp, ne, decide_eq_true_eq]
    by_cases h : j + 1 ≠ left
    · rw [if_pos h, br _ _ 149 139 18446744073709551576#64 (by decide)]
      refine ih (j + 1) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ?_ ?_ e1
        e2 hpb S1 S2 ((O1 _).2 _) ((O2 _).2 _)
      · exact ⟨by simp [a27], by simp [a7], by simp [a26], by simp [a19], by simp [a23],
          by simp, by simp [a1]⟩
      · exact ⟨by simp [b27], by simp [b7], by simp [b26], by simp [b19], by simp [b23],
          by simp, by simp [b1]⟩
    · rw [if_neg h, A4]
      refine kEnd _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ?_ ?_ e1 e2 hpb S1 S2 ((O1 _).2 _)
        ((O2 _).2 _)
      · exact ⟨by simp [a27], by simp [a1]⟩
      · exact ⟨by simp [b27], by simp [b1]⟩

/-! ## The whole blocks, or the tail -/

theorem s123 (T : Two b s1 s2 stop₁ stop₂) (k left m : Nat)
    (kBulk : 16 ≤ left → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 159)
      (fun r => RE b k left r ∧ r 3#5 = wv (16 * (left / 16))) (Pn m))
    (kTail : left < 16 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 125) (RE b k left)
      (Pn m)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 123) (RE b k left) (Pn m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  have hl : left < 2 ^ 64 := by have := h1.sum; have := h1.small; omega
  refine go T code 123 (ex_ands64 3#5 23#5 (by decide) (by decide) 18446744073709551600#64)
    (ex_ands64 3#5 23#5 (by decide) (by decide) 18446744073709551600#64)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  rw [h1.cnt, h2.cnt, and_m16 hl]
  refine go T code 124 (ex_bcond .NE 140#64) (ex_bcond .NE 140#64) (by simp [leakedValues]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  have z : (wv (16 * (left / 16)) == 0#64) = decide (left < 16) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
      wv_toNat (show 16 * (left / 16) < 2 ^ 64 by omega), BitVec.toNat_ofNat]
    omega
  simp only [ConditionHolds, z, Bool.not_eq_true', decide_eq_false_iff_not]
  have R : ∀ (r : BitVec 5 → BitVec 64) (x : BitVec 64), RE b k left r →
      RE b k left (upd r 3#5 x) := fun r x h =>
    h.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  by_cases h : left < 16
  · rw [if_neg (not_not_intro h), A4]
    exact kTail h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (R r1 _ h1) (R r2 _ h2) e1 e2 hpb S1
      S2 M1 M2
  · rw [if_pos h, br _ _ 124 159 140#64 (by decide)]
    exact kBulk (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨R r1 _ h1, by simp⟩
      ⟨R r2 _ h2, by simp⟩ e1 e2 hpb S1 S2 M1 M2

set_option maxHeartbeats 1000000 in
/-- The last partial block: its key stream (indices 125–138). -/
theorem s125 (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m : Nat)
    (kStr : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 154) (fun r => r 27#5 = b.c)
      (Pn m))
    (kLoop : 0 < left → k + left = b.n → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 139)
      (PTail b k left 0) (Pn m)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 125) (RE b k left) (Pn m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  have hl : left < 2 ^ 64 := by have := h1.sum; have := h1.small; omega
  have l1 := S1.len
  have l2 := S2.len
  have x7 : r1 7#5 = b.inp + wv k := h1.inp
  have y7 : r2 7#5 = b.inp + wv k := h2.inp
  have W1 := M1.stkW64 112 (by omega)
  have W2 := M2.stkW64 112 (by omega)
  refine go T code 125 (ex_str64_sp 7#5 (by decide) 112#64 T.al (by exact W1.1))
    (ex_str64_sp 7#5 (by decide) 112#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [x7, y7] at C1 C2 ⊢
  have M1' := W1.2 (b.inp + wv k)
  have M2' := W2.2 (b.inp + wv k)
  have U1 := e1.keep (o := 112) (w := unpack64 (b.inp + wv k)) (by rw [unpack64_length]; omega)
    (by omega)
  have U2 := e2.keep (o := 112) (w := unpack64 (b.inp + wv k)) (by rw [unpack64_length]; omega)
    (by omega)
  have V1 := Slot.same stk1 112 (b.inp + wv k) (by omega)
  have V2 := Slot.same stk2 112 (b.inp + wv k) (by omega)
  have S1' := S1.local 112 (w := unpack64 (b.inp + wv k)) (by omega)
    (by rw [unpack64_length]; omega)
  have S2' := S2.local 112 (w := unpack64 (b.inp + wv k)) (by omega)
    (by rw [unpack64_length]; omega)
  generalize splice stk1 112 (unpack64 (b.inp + wv k)) = k1 at M1' U1 V1 S1'
  generalize splice stk2 112 (unpack64 (b.inp + wv k)) = k2 at M2' U2 V2 S2'
  generalize Memory.write64 m1 (b.fp + 112#64) (b.inp + wv k) = n1 at M1' C1 ⊢
  generalize Memory.write64 m2 (b.fp + 112#64) (b.inp + wv k) = n2 at M2' C2 ⊢
  refine go T code 126 (ex_cbz 23#5 (by decide) 112#64) (ex_cbz 23#5 (by decide) 112#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [h1.cnt, h2.cnt]
  by_cases h0 : wv left = 0#64
  · rw [if_pos h0, br _ _ 126 154 112#64 (by decide)]
    exact kStr _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 h1.c h2.c U1 U2 hpb S1' S2' M1' M2'
  rw [if_neg h0, A4]
  have lp : 0 < left := Nat.pos_of_ne_zero fun e => h0 (by rw [e])
  refine go T code 127 (ex_add_imm 19#5 27#5 (by decide) (by decide) 16#12)
    (ex_add_imm 19#5 27#5 (by decide) (by decide) 16#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 128 (ex_mov 2#5 21#5 (by decide) (by decide))
    (ex_mov 2#5 21#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 129 (ex_mov 1#5 19#5 (by decide) (by decide))
    (ex_mov 1#5 19#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 130 (ex_mov 0#5 27#5 (by decide) (by decide))
    (ex_mov 0#5 27#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 131 (ex_blr 20#5 (by decide)) (ex_blr 20#5 (by decide))
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.enc, h2.enc, h1.c, h2.c,
    h1.kp, h2.kp, show (16#12).zeroExtend 64 = 16#64 from rfl]
  refine call_block T g1 g2 C1 C2 (ret := A b.pl 0xed84 (131 + 1)) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) M1' M2' ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have F : ∀ (r t : BitVec 5 → BitVec 64) (x y z o : BitVec 64), RE b k left r →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
        upd (upd (upd (upd (upd r 19#5 (b.c + 16#64)) 2#5 y) 1#5 z) 0#5 x) 30#5 o j) →
      t 27#5 = b.c ∧ t 20#5 = lib.fnAddr b.pl "aes_v8_encrypt" ∧ t 21#5 = b.kp ∧
        t 23#5 = wv left ∧ t 26#5 = b.out + wv k ∧ t 19#5 = b.c + 16#64 := by
    intro r t x y z o h K
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [K 27#5 (by decide) (by decide)]; simp [h.c]
    · rw [K 20#5 (by decide) (by decide)]; simp [h.enc]
    · rw [K 21#5 (by decide) (by decide)]; simp [h.kp]
    · rw [K 23#5 (by decide) (by decide)]; simp [h.cnt]
    · rw [K 26#5 (by decide) (by decide)]; simp [h.out]
    · rw [K 19#5 (by decide) (by decide)]; simp
  obtain ⟨a27, a20, a21, a23, a26, a19⟩ := F _ _ _ _ _ _ h1 K1
  obtain ⟨b27, b20, b21, b23, b26, b19⟩ := F _ _ _ _ _ _ h2 K2
  clear K1 K2 F
  have l1' := S1'.len
  have l2' := S2'.len
  have Y1 := M1.stkR64 112 (b.inp + wv k) (by omega) V1
  have Y2 := M2.stkR64 112 (b.inp + wv k) (by omega) V2
  have Y1' := M1.stkRead 112 8 (by omega)
  have Y2' := M2.stkRead 112 8 (by omega)
  refine go T code 132 (ex_ldr64_sp 7#5 (by decide) 112#64 T.al (by exact Y1'))
    (ex_ldr64_sp 7#5 (by decide) 112#64 T.al (by exact Y2'))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, Y1, Y2]
  refine go T code 133 (ex_sub_imm 1#5 23#5 (by decide) (by decide) 1#12)
    (ex_sub_imm 1#5 23#5 (by decide) (by decide) 1#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a23, b23,
    show (1#12).zeroExtend 64 = wv 1 from rfl, wv_sub (show 1 ≤ left by omega)]
  have Z1 := M1.stkRead 108 4 (by omega)
  have Z2 := M2.stkRead 108 4 (by omega)
  refine go T code 134 (ex_ldrw_sp 0#5 (by decide) 108#64 T.al (by exact Z1))
    (ex_ldrw_sp 0#5 (by decide) 108#64 T.al (by exact Z2))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 135 (ex_movz64 2#5 (by decide) 0#16)
    (ex_movz64 2#5 (by decide) 0#16)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 136 (ex_add32_imm 0#5 0#5 (by decide) (by decide) 1#12)
    (ex_add32_imm 0#5 0#5 (by decide) (by decide) 1#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 137 (ex_rev32 0#5 0#5 (by decide) (by decide))
    (ex_rev32 0#5 0#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have X1 := M1.ctxW32 12 (by unfold Sec; omega)
  have X2 := M2.ctxW32 12 (by unfold Sec; omega)
  refine go T code 138 (ex_strw 0#5 27#5 (by decide) (by decide) 12#64 (by simp [a27]; exact X1.1))
    (ex_strw 0#5 27#5 (by decide) (by decide) 12#64 (by simp [b27]; exact X2.1))
    (by simp [leakedValues, evalAddrMode, a27, b27]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a27, b27] at C1 C2 ⊢
  refine kLoop lp h1.sum _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ?_ ?_ U1 U2 hpb S1' S2'
    (X1.2 _) (X2.2 _)
  · exact ⟨by simp [a27], by simp, by simp [a26], by simp [a19], by simp [a23], by simp,
      by simp⟩
  · exact ⟨by simp [b27], by simp, by simp [b26], by simp [b19], by simp [b23], by simp,
      by simp⟩

end

end AesGcmCtGcm.Dec
end

section
/-! # `CRYPTO_gcm128_decrypt`: the block loops -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.Dec

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.B
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- In the 3072-byte loop: bytes done `k`, left `left`. -/
structure RC (b : Pm) (k left : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  c : r 27#5 = b.c
  enc : r 20#5 = lib.fnAddr b.pl "aes_v8_encrypt"
  kp : r 21#5 = b.kp
  cnt : r 23#5 = wv left
  out : r 26#5 = b.out + wv k
  stop : r 28#5 = b.inp + wv (k + 3072)
  eki : r 22#5 = b.c + 16#64
  sum : k + left = b.n
  small : b.n ≤ 2 ^ 36

theorem RC.congr {b : Pm} {k left : Nat} {r t : BitVec 5 → BitVec 64} (h : RC b k left r)
    (e : ∀ j : BitVec 5, j = 27#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 23#5 ∨ j = 26#5 ∨ j = 28#5 ∨
      j = 22#5 → t j = r j) : RC b k left t :=
  ⟨(e _ (by decide)).trans h.c, (e _ (by decide)).trans h.enc, (e _ (by decide)).trans h.kp,
    (e _ (by decide)).trans h.cnt, (e _ (by decide)).trans h.out, (e _ (by decide)).trans h.stop,
    (e _ (by decide)).trans h.eki, h.sum, h.small⟩

/-- In the loop over the last whole blocks, `j` of `B` done. -/
structure RB (b : Pm) (k left j : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  re : RE b k left r
  x28 : r 28#5 = b.inp + wv (k + 16 * j)
  x19 : r 19#5 = b.out + wv (k + 16 * j)
  x3 : r 3#5 = b.out + wv (k + 16 * (left / 16))
  x6 : r 6#5 = wv (left / 16 - 1)
  x24 : r 24#5 = wv (left - 16)
  x22 : r 22#5 = b.c + 16#64

theorem sub_wv (p : BitVec 64) (a d : Nat) : p + wv (a + d) - wv d = p + wv a := by
  unfold wv
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 a = x
  generalize BitVec.ofNat 64 d = y
  bv_omega

section
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop}
  {r01 r02 : BitVec 5 → BitVec 64}

set_option maxHeartbeats 1000000 in
/-- The 192 blocks of one chunk (indices 95–114). -/
theorem blockLoop (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left : Nat)
    (hgt : 3071 < left)
    (kEnd : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 115)
      (fun r => RC b k left r ∧ r 7#5 = b.inp + wv (k + 3072)) (PnP b 0)) :
    ∀ d j, j + d = 192 → 0 < d → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 95)
      (fun r => RC b k left r ∧ r 19#5 = b.inp + wv (k + 16 * j) ∧
        r 25#5 = b.out + wv (k + 16 * j)) (PnP b 0) := by
  intro d
  induction d with
  | zero => intro j _ h; omega
  | succ d ih =>
    intro j hj _ c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1
      S2 M1 M2
    obtain ⟨h1, a19, a25⟩ := h1
    obtain ⟨h2, b19, b25⟩ := h2
    have sum := h1.sum
    have small := h1.small
    refine go T code 95 (ex_mov 1#5 22#5 (by decide) (by decide))
      (ex_mov 1#5 22#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [h1.eki, h2.eki]
    refine go T code 96 (ex_mov 0#5 27#5 (by decide) (by decide))
      (ex_mov 0#5 27#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c]
    refine go T code 97 (ex_mov 2#5 21#5 (by decide) (by decide))
      (ex_mov 2#5 21#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.kp, h2.kp]
    refine go T code 98 (ex_add32_imm 24#5 24#5 (by decide) (by decide) 1#12)
      (ex_add32_imm 24#5 24#5 (by decide) (by decide) 1#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 99 (ex_blr 20#5 (by decide)) (ex_blr 20#5 (by decide))
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.enc, h2.enc]
    refine call_block T g1 g2 C1 C2 (ret := A b.pl 0xed84 (99 + 1)) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) M1 M2 ?_
    intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
    have keep : ∀ (r t : BitVec 5 → BitVec 64) (x y z w o : BitVec 64),
        (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
          upd (upd (upd (upd (upd r 1#5 x) 0#5 y) 2#5 z) 24#5 w) 30#5 o j) →
        ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 24#5 → t j = r j := by
      intro r t x y z w o K j a c h24
      have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
        subst e; omega
      rw [K j a c]
      simp [h24, ne 1#5 (by decide), ne 0#5 (by decide), ne 2#5 (by decide),
        ne 30#5 (by decide)]
    have E1 := keep _ _ _ _ _ _ _ K1
    have E2 := keep _ _ _ _ _ _ _ K2
    clear K1 K2
    have R1 : RC b k left t1 := h1.congr (fun j hj => by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact E1 _ (by decide) (by decide) (by decide))
    have R2 : RC b k left t2 := h2.congr (fun j hj => by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact E2 _ (by decide) (by decide) (by decide))
    have c19 : t1 19#5 = b.inp + wv (k + 16 * j) :=
      (E1 _ (by decide) (by decide) (by decide)).trans a19
    have d19 : t2 19#5 = b.inp + wv (k + 16 * j) :=
      (E2 _ (by decide) (by decide) (by decide)).trans b19
    have c25 : t1 25#5 = b.out + wv (k + 16 * j) :=
      (E1 _ (by decide) (by decide) (by decide)).trans a25
    have d25 : t2 25#5 = b.out + wv (k + 16 * j) :=
      (E2 _ (by decide) (by decide) (by decide)).trans b25
    clear E1 E2
    have eP : ∀ p : BitVec 64, p + wv (k + 16 * j) + (16#12).zeroExtend 64 =
        p + wv (k + 16 * j + 16) := fun p => add_add_ofNat p (k + 16 * j) 16
    refine go T code 100 (ex_add_imm 19#5 19#5 (by decide) (by decide) 16#12)
      (ex_add_imm 19#5 19#5 (by decide) (by decide) 16#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [c19, d19, eP]
    refine go T code 101 (ex_rev32 0#5 24#5 (by decide) (by decide))
      (ex_rev32 0#5 24#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have W1 := M1.ctxW32 12 (by unfold Sec; omega)
    have W2 := M2.ctxW32 12 (by unfold Sec; omega)
    refine go T code 102 (ex_strw 0#5 27#5 (by decide) (by decide) 12#64 (by simp [R1.c]; exact W1.1))
      (ex_strw 0#5 27#5 (by decide) (by decide) 12#64 (by simp [R2.c]; exact W2.1))
      (by simp [leakedValues, evalAddrMode, R1.c, R2.c]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, R1.c, R2.c] at C1 C2 ⊢
    have M1' := fun v => W1.2 v
    have M2' := fun v => W2.2 v
    refine go T code 103 (ex_mov 7#5 28#5 (by decide) (by decide))
      (ex_mov 7#5 28#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, R1.stop, R2.stop]
    have K1a := fun v => (M1' v).ctxRead 16 8 (by omega)
    have K2a := fun v => (M2' v).ctxRead 16 8 (by omega)
    refine go T code 104 (ex_ldr64_gpr 1#5 27#5 (by decide) (by decide) 16#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, R1.c]; exact K1a _))
      (ex_ldr64_gpr 1#5 27#5 (by decide) (by decide) 16#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, R2.c]; exact K2a _))
      (by simp [leakedValues, evalAddrMode, R1.c, R2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 105 (ex_add_imm 25#5 25#5 (by decide) (by decide) 16#12)
      (ex_add_imm 25#5 25#5 (by decide) (by decide) 16#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, c25, d25, eP]
    have I1 := fun v => (M1' v).inRead T.ok1 (k + 16 * j) 8 (by omega)
    have I2 := fun v => (M2' v).inRead T.ok2 (k + 16 * j) 8 (by omega)
    refine go T code 106 (ex_ldur64 0#5 19#5 (by decide) (by decide) 18446744073709551600#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub16]; exact I1 _))
      (ex_ldur64 0#5 19#5 (by decide) (by decide) 18446744073709551600#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub16]; exact I2 _))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 107 (ex_eor64 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (ex_eor64 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have O1 := fun v => (M1' v).outW64 T.ok1 (k + 16 * j) (by omega)
    have O2 := fun v => (M2' v).outW64 T.ok2 (k + 16 * j) (by omega)
    refine go T code 108 (ex_stur64 0#5 25#5 (by decide) (by decide) 18446744073709551600#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub16]; exact (O1 _).1))
      (ex_stur64 0#5 25#5 (by decide) (by decide) 18446744073709551600#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub16]; exact (O2 _).1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub16] at C1 C2 ⊢
    have M1'' := fun v w => (O1 v).2 w
    have M2'' := fun v w => (O2 v).2 w
    have J1 := fun v w => (M1'' v w).inRead T.ok1 (k + 16 * j + 8) 8 (by omega)
    have J2 := fun v w => (M2'' v w).inRead T.ok2 (k + 16 * j + 8) 8 (by omega)
    refine go T code 109 (ex_ldur64 0#5 19#5 (by decide) (by decide) 18446744073709551608#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub8]; exact J1 _ _))
      (ex_ldur64 0#5 19#5 (by decide) (by decide) 18446744073709551608#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub8]; exact J2 _ _))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have L1 := fun v w => (M1'' v w).ctxRead 24 8 (by omega)
    have L2 := fun v w => (M2'' v w).ctxRead 24 8 (by omega)
    refine go T code 110 (ex_ldr64_gpr 1#5 27#5 (by decide) (by decide) 24#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, R1.c]; exact L1 _ _))
      (ex_ldr64_gpr 1#5 27#5 (by decide) (by decide) 24#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, R2.c]; exact L2 _ _))
      (by simp [leakedValues, evalAddrMode, R1.c, R2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 111 (ex_eor64 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (ex_eor64 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have Q1 := fun v w => (M1'' v w).outW64 T.ok1 (k + 16 * j + 8) (by omega)
    have Q2 := fun v w => (M2'' v w).outW64 T.ok2 (k + 16 * j + 8) (by omega)
    refine go T code 112 (ex_stur64 0#5 25#5 (by decide) (by decide) 18446744073709551608#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub8]; exact (Q1 _ _).1))
      (ex_stur64 0#5 25#5 (by decide) (by decide) 18446744073709551608#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub8]; exact (Q2 _ _).1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub8] at C1 C2 ⊢
    refine go T code 113 (ex_cmp_reg 19#5 28#5 (by decide) (by decide))
      (ex_cmp_reg 19#5 28#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, R1.stop, R2.stop]
    refine go T code 114 (ex_bcond .NE 18446744073709551540#64)
      (ex_bcond .NE 18446744073709551540#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    have ne : b.inp + wv (k + 16 * j + 16) ≠ b.inp + wv (k + 3072) ↔ j + 1 ≠ 192 := by
      rw [ptr_ne _ (by omega) (by omega)]; omega
    simp only [ne_cmp, ne, decide_eq_true_eq]
    have R : ∀ (r t : BitVec 5 → BitVec 64), RC b k left r →
        (∀ i : BitVec 5, i = 27#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 23#5 ∨ i = 26#5 ∨ i = 28#5 ∨
          i = 22#5 → t i = r i) → RC b k left t := fun r t h e => h.congr e
    by_cases h : j + 1 ≠ 192
    · rw [if_pos h, br _ _ 114 95 18446744073709551540#64 (by decide)]
      have en : k + 16 * j + 16 = k + 16 * (j + 1) := by omega
      refine ih (j + 1) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
        ⟨R t1 _ R1 (fun i hi => ?_), by simp [en], by simp [en]⟩
        ⟨R t2 _ R2 (fun i hi => ?_), by simp [en], by simp [en]⟩ e1 e2 hpb S1 S2
        ((Q1 _ _).2 _) ((Q2 _ _).2 _)
      · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [if_neg h, A4]
      have en : k + 16 * j + 16 = k + 3072 := by omega
      refine kEnd _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
        ⟨R t1 _ R1 (fun i hi => ?_), by simp⟩
        ⟨R t2 _ R2 (fun i hi => ?_), by simp⟩ e1 e2 hpb S1 S2
        ((Q1 _ _).2 _) ((Q2 _ _).2 _)
      · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 1000000 in
/-- The 3072-byte loop (indices 85–122). -/
theorem chunkLoop (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144)
    (kEnd : ∀ k left, left ≤ 3071 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 123)
      (RE b k left) (Pn 0)) :
    ∀ left k, 3071 < left → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 85) (RC b k left)
      (PnP b 0) := by
  intro left
  induction left using Nat.strong_induction_on with
  | _ left ih =>
    intro k hgt c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1
      S2 M1 M2
    have l1 := S1.len
    have l2 := S2.len
    have sum := h1.sum
    have small := h1.small
    have Z1 := M1.pair 112 _ _ (by omega) e1.2.1 e1.2.2
    have Z2 := M2.pair 112 _ _ (by omega) e2.2.1 e2.2.2
    refine go T code 85 (ex_ldp64_sp 1#5 0#5 (by decide) (by decide) 112#64 T.al (by exact Z1.1) (by exact Z1.2.1))
      (ex_ldp64_sp 1#5 0#5 (by decide) (by decide) 112#64 T.al (by exact Z2.1) (by exact Z2.2.1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, Z1.2.2.1, Z1.2.2.2,
      Z2.2.2.1, Z2.2.2.2]
    have es : ∀ p : BitVec 64, p + wv (k + 3072) - (3072#12).zeroExtend 64 = p + wv k :=
      fun p => sub_wv p k 3072
    refine go T code 86 (ex_sub_imm 19#5 28#5 (by decide) (by decide) 3072#12)
      (ex_sub_imm 19#5 28#5 (by decide) (by decide) 3072#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.stop, h2.stop, es]
    have P1 := M1.ghashPtr hpb
    have P2 := M2.ghashPtr hpb
    refine go T code 87 (ex_ldr64_gpr 5#5 27#5 (by decide) (by decide) 360#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c]; exact P1.1))
      (ex_ldr64_gpr 5#5 27#5 (by decide) (by decide) 360#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h2.c]; exact P2.1))
      (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, P1.2, P2.2]
    refine go T code 88 (ex_mov 2#5 19#5 (by decide) (by decide))
      (ex_mov 2#5 19#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    refine go T code 89 (ex_movz64 3#5 (by decide) 3072#16)
      (ex_movz64 3#5 (by decide) 3072#16)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 90 (ex_mov 25#5 26#5 (by decide) (by decide))
      (ex_mov 25#5 26#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.out, h2.out]
    refine go T code 91 (ex_blr 5#5 (by decide)) (ex_blr 5#5 (by decide))
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
    refine call_ghashBuf T g1 g2 C1 C2 (ret := A b.pl 0xed84 (91 + 1)) (by simp) (by simp)
      true k 3072 (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      M1 M2 ?_
    intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
    have F : ∀ (r t : BitVec 5 → BitVec 64) (x y z w u o q : BitVec 64), RC b k left r →
        (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
          upd (upd (upd (upd (upd (upd (upd (upd r 1#5 x) 0#5 y) 19#5 (b.inp + wv k)) 5#5 z) 2#5
            w) 3#5 u) 25#5 (b.out + wv k)) 30#5 o j) →
        RC b k left t ∧ t 19#5 = b.inp + wv k ∧ t 25#5 = b.out + wv k := by
      intro r t x y z w u o q h K
      refine ⟨?_, ?_, ?_⟩
      · refine h.congr (fun j hj => ?_)
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [K _ (by decide) (by decide)]; simp)
      · rw [K 19#5 (by decide) (by decide)]; simp
      · rw [K 25#5 (by decide) (by decide)]; simp
    obtain ⟨R1, c19, c25⟩ := F _ _ _ _ _ _ _ _ 0#64 h1 K1
    obtain ⟨R2, d19, d25⟩ := F _ _ _ _ _ _ _ _ 0#64 h2 K2
    clear K1 K2 F
    have Y1 := M1.stkRead 108 4 (by omega)
    have Y2 := M2.stkRead 108 4 (by omega)
    refine go T code 92 (ex_ldrw_sp 24#5 (by decide) 108#64 T.al (by exact Y1))
      (ex_ldrw_sp 24#5 (by decide) 108#64 T.al (by exact Y2))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 93 (ex_nop)
      (ex_nop)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 94 (ex_nop)
      (ex_nop)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have R : ∀ (r : BitVec 5 → BitVec 64) (x : BitVec 64), RC b k left r →
        RC b k left (upd r 24#5 x) := fun r x h =>
      h.congr (fun i hi => by rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    have after : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 115)
        (fun r => RC b k left r ∧ r 7#5 = b.inp + wv (k + 3072)) (PnP b 0) := by
      intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
      obtain ⟨h1, a7⟩ := h1
      obtain ⟨h2, b7⟩ := h2
      have l1 := S1.len
      have l2 := S2.len
      have Y1 := M1.stkRead 108 4 (by omega)
      have Y2 := M2.stkRead 108 4 (by omega)
      refine go T code 115 (ex_ldrw_sp 0#5 (by decide) 108#64 T.al (by exact Y1))
        (ex_ldrw_sp 0#5 (by decide) 108#64 T.al (by exact Y2))
        (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
      rw [A4]
      have e20 : wv left - (3072#12).zeroExtend 64 = wv (left - 3072) := by
        rw [show (3072#12).zeroExtend 64 = wv 3072 from rfl, wv_sub (by omega)]
      refine go T code 116 (ex_sub_imm 23#5 23#5 (by decide) (by decide) 3072#12)
        (ex_sub_imm 23#5 23#5 (by decide) (by decide) 3072#12)
        (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
      rw [A4]
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.cnt, h2.cnt, e20]
      have eP : ∀ p : BitVec 64, p + wv k + (3072#12).zeroExtend 64 = p + wv (k + 3072) :=
        fun p => add_add_ofNat p k 3072
      refine go T code 117 (ex_add_imm 26#5 26#5 (by decide) (by decide) 3072#12)
        (ex_add_imm 26#5 26#5 (by decide) (by decide) 3072#12)
        (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
      rw [A4]
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.out, h2.out, eP]
      have eQ : ∀ p : BitVec 64, p + wv (k + 3072) + (3072#12).zeroExtend 64 =
          p + wv (k + 3072 + 3072) := fun p => add_add_ofNat p (k + 3072) 3072
      refine go T code 118 (ex_add_imm 28#5 28#5 (by decide) (by decide) 3072#12)
        (ex_add_imm 28#5 28#5 (by decide) (by decide) 3072#12)
        (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
      rw [A4]
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.stop, h2.stop, eQ]
      refine go T code 119 (ex_add32_imm 0#5 0#5 (by decide) (by decide) 192#12)
        (ex_add32_imm 0#5 0#5 (by decide) (by decide) 192#12)
        (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
      rw [A4]
      have W1 := M1.stkW32 108 (by omega)
      have W2 := M2.stkW32 108 (by omega)
      refine go T code 120 (ex_strw_sp 0#5 (by decide) 108#64 T.al (by exact W1.1))
        (ex_strw_sp 0#5 (by decide) 108#64 T.al (by exact W2.1))
        (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
      simp only [A4, mkS_mem] at C1 C2 ⊢
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
      have M1' := fun v => W1.2 v
      have M2' := fun v => W2.2 v
      have U1 : ∀ v : BitVec 32, PnP b 0 (splice stk1 108 (leBytes 4 v)) := fun v =>
        ⟨e1.1.keep (by rw [leBytes_length]; omega) (by omega),
          e1.2.1.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega),
          e1.2.2.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega)⟩
      have U2 : ∀ v : BitVec 32, PnP b 0 (splice stk2 108 (leBytes 4 v)) := fun v =>
        ⟨e2.1.keep (by rw [leBytes_length]; omega) (by omega),
          e2.2.1.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega),
          e2.2.2.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega)⟩
      have S1' := fun v => S1.local 108 (w := leBytes 4 (v : BitVec 32)) (by omega)
        (by rw [leBytes_length]; omega)
      have S2' := fun v => S2.local 108 (w := leBytes 4 (v : BitVec 32)) (by omega)
        (by rw [leBytes_length]; omega)
      refine go T code 121 (ex_cmp_imm 23#5 (by decide) 3071#12)
        (ex_cmp_imm 23#5 (by decide) 3071#12)
        (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
      rw [A4]
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      refine go T code 122 (ex_bcond .HI 18446744073709551468#64)
        (ex_bcond .HI 18446744073709551468#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
        (fun _ _ => ?_)
      have hl : left - 3072 < 2 ^ 64 := by omega
      simp only [hi_cmp, wv_toNat hl, show ((3071#12).zeroExtend 64).toNat = 3071 from rfl,
        decide_eq_true_eq]
      by_cases h : 3071 < left - 3072
      · rw [if_pos h, br _ _ 122 85 18446744073709551468#64 (by decide)]
        refine ih (left - 3072) (by omega) (k + 3072) h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
          ?_ ?_ (U1 _) (U2 _) hpb (S1' _) (S2' _) (M1' _) (M2' _)
        · exact ⟨by simp [h1.c], by simp [h1.enc], by simp [h1.kp], by simp, by simp, by simp,
            by simp [h1.eki], by omega, small⟩
        · exact ⟨by simp [h2.c], by simp [h2.enc], by simp [h2.kp], by simp, by simp, by simp,
            by simp [h2.eki], by omega, small⟩
      · rw [if_neg h, A4]
        refine kEnd (k + 3072) (left - 3072) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
          ?_ ?_ (U1 _).1 (U2 _).1 hpb (S1' _) (S2' _) (M1' _) (M2' _)
        · exact ⟨by simp [h1.c], by simp [h1.enc], by simp [h1.kp], by simp, by simp [a7],
            by simp, by omega, small⟩
        · exact ⟨by simp [h2.c], by simp [h2.enc], by simp [h2.kp], by simp, by simp [b7],
            by simp, by omega, small⟩
    refine blockLoop (r01 := r01) (r02 := r02) T hN k left hgt after 192 0 (by omega) (by omega)
      _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨R _ _ R1, by simp [c19], by simp [c25]⟩
      ⟨R _ _ R2, by simp [d19], by simp [d25]⟩ e1 e2 hpb S1 S2 M1 M2

/-- The entry to the 3072-byte loop (indices 83, 84). -/
theorem pre83 (T : Two b s1 s2 stop₁ stop₂) (k left : Nat)
    (kChunk : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 85) (RC b k left) (PnP b 0)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 83) (RE b k left) (PnP b 0) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  have eP : ∀ p : BitVec 64, p + wv k + (3072#12).zeroExtend 64 = p + wv (k + 3072) :=
    fun p => add_add_ofNat p k 3072
  have x7 : r1 7#5 = b.inp + wv k := h1.inp
  have y7 : r2 7#5 = b.inp + wv k := h2.inp
  refine go T code 83 (ex_add_imm 28#5 7#5 (by decide) (by decide) 3072#12)
    (ex_add_imm 28#5 7#5 (by decide) (by decide) 3072#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [x7, y7, eP]
  refine go T code 84 (ex_add_imm 22#5 27#5 (by decide) (by decide) 16#12)
    (ex_add_imm 22#5 27#5 (by decide) (by decide) 16#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c,
    show (16#12).zeroExtend 64 = 16#64 from rfl]
  have R : ∀ r : BitVec 5 → BitVec 64, RE b k left r →
      RC b k left (upd (upd r 28#5 (b.inp + wv (k + 3072))) 22#5 (b.c + 16#64)) := fun r h =>
    ⟨by simp [h.c], by simp [h.enc], by simp [h.kp], by simp [h.cnt], by simp [h.out],
      by simp, by simp, h.sum, h.small⟩
  exact kChunk _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (R r1 h1) (R r2 h2) e1 e2 hpb S1 S2 M1 M2

/-- The stores of the two pointers before the last whole blocks (indices 159–162). -/
theorem pre159 (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m : Nat)
    (kBulk : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 163)
      (fun r => RE b k left r ∧ r 3#5 = wv (16 * (left / 16))) (PnP b m)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 159)
      (fun r => RE b k left r ∧ r 3#5 = wv (16 * (left / 16))) (Pn m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  obtain ⟨h1, a3⟩ := h1
  obtain ⟨h2, b3⟩ := h2
  have l1 := S1.len
  have l2 := S2.len
  refine go T code 159 (ex_add_imm 0#5 27#5 (by decide) (by decide) 96#12)
    (ex_add_imm 0#5 27#5 (by decide) (by decide) 96#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [h1.c, h2.c, show (96#12).zeroExtend 64 = 96#64 from rfl]
  have W1 := M1.stkW64 112 (by omega)
  have W2 := M2.stkW64 112 (by omega)
  refine go T code 160 (ex_str64_sp 0#5 (by decide) 112#64 T.al (by exact W1.1))
    (ex_str64_sp 0#5 (by decide) 112#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1' := W1.2 (b.c + 96#64)
  have M2' := W2.2 (b.c + 96#64)
  have U1 := e1.keep (o := 112) (w := unpack64 (b.c + 96#64)) (by rw [unpack64_length]; omega)
    (by omega)
  have U2 := e2.keep (o := 112) (w := unpack64 (b.c + 96#64)) (by rw [unpack64_length]; omega)
    (by omega)
  have V1 := Slot.same stk1 112 (b.c + 96#64) (by omega)
  have V2 := Slot.same stk2 112 (b.c + 96#64) (by omega)
  have S1' := S1.local 112 (w := unpack64 (b.c + 96#64)) (by omega)
    (by rw [unpack64_length]; omega)
  have S2' := S2.local 112 (w := unpack64 (b.c + 96#64)) (by omega)
    (by rw [unpack64_length]; omega)
  generalize splice stk1 112 (unpack64 (b.c + 96#64)) = k1 at M1' U1 V1 S1'
  generalize splice stk2 112 (unpack64 (b.c + 96#64)) = k2 at M2' U2 V2 S2'
  generalize Memory.write64 m1 (b.fp + 112#64) (b.c + 96#64) = n1 at M1' C1 ⊢
  generalize Memory.write64 m2 (b.fp + 112#64) (b.c + 96#64) = n2 at M2' C2 ⊢
  refine go T code 161 (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (ex_add_imm 0#5 27#5 (by decide) (by decide) 64#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c,
    show (64#12).zeroExtend 64 = 64#64 from rfl]
  have l1' := S1'.len
  have l2' := S2'.len
  have X1 := M1'.stkW64 120 (by omega)
  have X2 := M2'.stkW64 120 (by omega)
  refine go T code 162 (ex_str64_sp 0#5 (by decide) 120#64 T.al (by exact X1.1))
    (ex_str64_sp 0#5 (by decide) 120#64 T.al (by exact X2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have R : ∀ r : BitVec 5 → BitVec 64, RE b k left r →
      RE b k left (upd (upd r 0#5 (b.c + 96#64)) 0#5 (b.c + 64#64)) := fun r h =>
    h.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine kBulk _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨R r1 h1, by simp [a3]⟩
    ⟨R r2 h2, by simp [b3]⟩
    ⟨U1.keep (by rw [unpack64_length]; omega) (by omega),
      V1.keep (by rw [unpack64_length]; omega) (by rw [unpack64_length]; omega),
      Slot.same _ _ _ (by omega)⟩
    ⟨U2.keep (by rw [unpack64_length]; omega) (by omega),
      V2.keep (by rw [unpack64_length]; omega) (by rw [unpack64_length]; omega),
      Slot.same _ _ _ (by omega)⟩ hpb
    (S1'.local 120 (by omega) (by rw [unpack64_length]; omega))
    (S2'.local 120 (by omega) (by rw [unpack64_length]; omega)) (X1.2 _) (X2.2 _)

set_option maxHeartbeats 1000000 in
/-- One of the last whole blocks after another (indices 177–201). -/
theorem lastLoop (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m : Nat)
    (h16 : 16 ≤ left)
    (kEnd : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 202)
      (fun r => RB b k left (left / 16) r) (Pn m)) :
    ∀ d j, j + d = left / 16 → 0 < d →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 177) (RB b k left j) (Pn m) := by
  intro d
  induction d with
  | zero => intro j _ h; omega
  | succ d ih =>
    intro j hj _ c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1
      S2 M1 M2
    have sum := h1.re.sum
    have small := h1.re.small
    have l1 := S1.len
    have l2 := S2.len
    have W1 := M1.stkW64 112 (by omega)
    have W2 := M2.stkW64 112 (by omega)
    refine go T code 177 (ex_str64_sp 6#5 (by decide) 112#64 T.al (by exact W1.1))
      (ex_str64_sp 6#5 (by decide) 112#64 T.al (by exact W2.1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [h1.x6, h2.x6] at C1 C2 ⊢
    have M1a := W1.2 (wv (left / 16 - 1))
    have M2a := W2.2 (wv (left / 16 - 1))
    have S1a := S1.local 112 (w := unpack64 (wv (left / 16 - 1))) (by omega)
      (by rw [unpack64_length]; omega)
    have S2a := S2.local 112 (w := unpack64 (wv (left / 16 - 1))) (by omega)
      (by rw [unpack64_length]; omega)
    have A1a := Slot.same stk1 112 (wv (left / 16 - 1)) (by omega)
    have A2a := Slot.same stk2 112 (wv (left / 16 - 1)) (by omega)
    have U1a := e1.keep (o := 112) (w := unpack64 (wv (left / 16 - 1)))
      (by rw [unpack64_length]; omega) (by omega)
    have U2a := e2.keep (o := 112) (w := unpack64 (wv (left / 16 - 1)))
      (by rw [unpack64_length]; omega) (by omega)
    generalize splice stk1 112 (unpack64 (wv (left / 16 - 1))) = k1 at M1a S1a A1a U1a
    generalize splice stk2 112 (unpack64 (wv (left / 16 - 1))) = k2 at M2a S2a A2a U2a
    generalize Memory.write64 m1 (b.fp + 112#64) (wv (left / 16 - 1)) = n1 at M1a C1 ⊢
    generalize Memory.write64 m2 (b.fp + 112#64) (wv (left / 16 - 1)) = n2 at M2a C2 ⊢
    refine go T code 178 (ex_mov 1#5 22#5 (by decide) (by decide))
      (ex_mov 1#5 22#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [h1.x22, h2.x22]
    have l1a := S1a.len
    have l2a := S2a.len
    have X1 := M1a.stkW32 120 (by omega)
    have X2 := M2a.stkW32 120 (by omega)
    refine go T code 179 (ex_strw_sp 5#5 (by decide) 120#64 T.al (by exact X1.1))
      (ex_strw_sp 5#5 (by decide) 120#64 T.al (by exact X2.1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
    generalize BitVec.truncate 32 (r1 5#5) = w1 at C1 ⊢
    generalize BitVec.truncate 32 (r2 5#5) = w2 at C2 ⊢
    have M1b := X1.2 w1
    have M2b := X2.2 w2
    have S1b := S1a.local 120 (w := leBytes 4 w1) (by omega) (by rw [leBytes_length]; omega)
    have S2b := S2a.local 120 (w := leBytes 4 w2) (by omega) (by rw [leBytes_length]; omega)
    have A1b : Slot (splice k1 120 (leBytes 4 w1)) 112 (wv (left / 16 - 1)) :=
      A1a.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega)
    have A2b : Slot (splice k2 120 (leBytes 4 w2)) 112 (wv (left / 16 - 1)) :=
      A2a.keep (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega)
    have U1b := U1a.keep (o := 120) (w := leBytes 4 w1) (by rw [leBytes_length]; omega)
      (by omega)
    have U2b := U2a.keep (o := 120) (w := leBytes 4 w2) (by rw [leBytes_length]; omega)
      (by omega)
    generalize splice k1 120 (leBytes 4 w1) = j1 at M1b S1b A1b U1b
    generalize splice k2 120 (leBytes 4 w2) = j2 at M2b S2b A2b U2b
    generalize Memory.write32 n1 (b.fp + 120#64) w1 = p1 at M1b C1 ⊢
    generalize Memory.write32 n2 (b.fp + 120#64) w2 = p2 at M2b C2 ⊢
    refine go T code 180 (ex_mov 0#5 27#5 (by decide) (by decide))
      (ex_mov 0#5 27#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.re.c, h2.re.c]
    have x7 : r1 7#5 = b.inp + wv k := h1.re.inp
    have y7 : r2 7#5 = b.inp + wv k := h2.re.inp
    have l1b := S1b.len
    have l2b := S2b.len
    have Y1 := M1b.storePair 128 (by omega) (b.out + wv (k + 16 * (left / 16))) (b.inp + wv k)
    have Y2 := M2b.storePair 128 (by omega) (b.out + wv (k + 16 * (left / 16))) (b.inp + wv k)
    refine go T code 181 (ex_stp64_sp 3#5 7#5 (by decide) (by decide) 128#64 T.al (by exact Y1.1) (by exact Y1.2.1))
      (ex_stp64_sp 3#5 7#5 (by decide) (by decide) 128#64 T.al (by exact Y2.1) (by exact Y2.2.1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.x3, h2.x3, x7, y7] at C1 C2 ⊢
    have M1c := Y1.2.2
    have M2c := Y2.2.2
    have Q1 := slots2 j1 128 (b.out + wv (k + 16 * (left / 16))) (b.inp + wv k) (by omega)
    have Q2 := slots2 j2 128 (b.out + wv (k + 16 * (left / 16))) (b.inp + wv k) (by omega)
    dsimp only at Q1 Q2
    have S1c : SavedN b.N (splice (splice j1 128 (unpack64 (b.out + wv (k + 16 * (left / 16)))))
        (128 + 8) (unpack64 (b.inp + wv k))) r01 :=
      (S1b.local 128 (by omega) (by rw [unpack64_length]; omega)).local (128 + 8) (by omega)
        (by rw [unpack64_length]; omega)
    have S2c : SavedN b.N (splice (splice j2 128 (unpack64 (b.out + wv (k + 16 * (left / 16)))))
        (128 + 8) (unpack64 (b.inp + wv k))) r02 :=
      (S2b.local 128 (by omega) (by rw [unpack64_length]; omega)).local (128 + 8) (by omega)
        (by rw [unpack64_length]; omega)
    have U1c : Slot4 (splice (splice j1 128 (unpack64 (b.out + wv (k + 16 * (left / 16)))))
        (128 + 8) (unpack64 (b.inp + wv k))) 104 (BitVec.ofNat 32 m) :=
      (U1b.keep (o := 128) (w := unpack64 (b.out + wv (k + 16 * (left / 16))))
        (by rw [unpack64_length]; omega) (by omega)).keep (by
          rw [unpack64_length, splice_length _ _ _ (by rw [unpack64_length]; omega)]; omega)
        (by omega)
    have U2c : Slot4 (splice (splice j2 128 (unpack64 (b.out + wv (k + 16 * (left / 16)))))
        (128 + 8) (unpack64 (b.inp + wv k))) 104 (BitVec.ofNat 32 m) :=
      (U2b.keep (o := 128) (w := unpack64 (b.out + wv (k + 16 * (left / 16))))
        (by rw [unpack64_length]; omega) (by omega)).keep (by
          rw [unpack64_length, splice_length _ _ _ (by rw [unpack64_length]; omega)]; omega)
        (by omega)
    have A1c := Q1.2.2.2 _ _ (Or.inl (by omega)) A1b
    have A2c := Q2.2.2.2 _ _ (Or.inl (by omega)) A2b
    have B1c := And.intro Q1.2.1 Q1.2.2.1
    have B2c := And.intro Q2.2.1 Q2.2.2.1
    generalize splice (splice j1 128 (unpack64 (b.out + wv (k + 16 * (left / 16))))) (128 + 8)
      (unpack64 (b.inp + wv k)) = i1 at M1c S1c U1c A1c B1c
    generalize splice (splice j2 128 (unpack64 (b.out + wv (k + 16 * (left / 16))))) (128 + 8)
      (unpack64 (b.inp + wv k)) = i2 at M2c S2c U2c A2c B2c
    generalize Memory.write64 (Memory.write64 p1 (b.fp + 128#64)
      (b.out + wv (k + 16 * (left / 16)))) (b.fp + 128#64 + 8#64) (b.inp + wv k) = q1
      at M1c C1 ⊢
    generalize Memory.write64 (Memory.write64 p2 (b.fp + 128#64)
      (b.out + wv (k + 16 * (left / 16)))) (b.fp + 128#64 + 8#64) (b.inp + wv k) = q2
      at M2c C2 ⊢
    refine go T code 182 (ex_mov 2#5 21#5 (by decide) (by decide))
      (ex_mov 2#5 21#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.re.kp, h2.re.kp]
    have eP : ∀ p : BitVec 64, p + wv (k + 16 * j) + (16#12).zeroExtend 64 =
        p + wv (k + 16 * j + 16) := fun p => add_add_ofNat p (k + 16 * j) 16
    refine go T code 183 (ex_add_imm 19#5 19#5 (by decide) (by decide) 16#12)
      (ex_add_imm 19#5 19#5 (by decide) (by decide) 16#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.x19, h2.x19, eP]
    refine go T code 184 (ex_blr 20#5 (by decide)) (ex_blr 20#5 (by decide))
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.re.enc, h2.re.enc]
    refine call_block T g1 g2 C1 C2 (ret := A b.pl 0xed84 (184 + 1)) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) M1c M2c ?_
    intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
    have F : ∀ (r t : BitVec 5 → BitVec 64) (x y z w o : BitVec 64), RE b k left r →
        r 22#5 = b.c + 16#64 → r 28#5 = b.inp + wv (k + 16 * j) → r 24#5 = wv (left - 16) →
        (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
          upd (upd (upd (upd (upd r 1#5 x) 0#5 y) 2#5 z) 19#5 w) 30#5 o j) →
        t 27#5 = b.c ∧ t 20#5 = lib.fnAddr b.pl "aes_v8_encrypt" ∧ t 21#5 = b.kp ∧
          t 23#5 = wv left ∧ t 26#5 = b.out + wv k ∧ t 22#5 = b.c + 16#64 ∧
          t 28#5 = b.inp + wv (k + 16 * j) ∧ t 24#5 = wv (left - 16) ∧ t 19#5 = w := by
      intro r t x y z w o h h22 h28 h24 K
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [K 27#5 (by decide) (by decide)]; simp [h.c]
      · rw [K 20#5 (by decide) (by decide)]; simp [h.enc]
      · rw [K 21#5 (by decide) (by decide)]; simp [h.kp]
      · rw [K 23#5 (by decide) (by decide)]; simp [h.cnt]
      · rw [K 26#5 (by decide) (by decide)]; simp [h.out]
      · rw [K 22#5 (by decide) (by decide)]; simp [h22]
      · rw [K 28#5 (by decide) (by decide)]; simp [h28]
      · rw [K 24#5 (by decide) (by decide)]; simp [h24]
      · rw [K 19#5 (by decide) (by decide)]; simp
    obtain ⟨a27, a20, a21, a23, a26, a22, a28, a24, a19⟩ :=
      F _ _ _ _ _ _ _ h1.re h1.x22 h1.x28 h1.x24 K1
    obtain ⟨b27, b20, b21, b23, b26, b22, b28, b24, b19⟩ :=
      F _ _ _ _ _ _ _ h2.re h2.x22 h2.x28 h2.x24 K2
    clear K1 K2 F
    refine go T code 185 (ex_add_imm 28#5 28#5 (by decide) (by decide) 16#12)
      (ex_add_imm 28#5 28#5 (by decide) (by decide) 16#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [a28, b28, eP]
    have l1c := S1c.len
    have l2c := S2c.len
    have J1 := M1.stkRead 120 4 (by omega)
    have J2 := M2.stkRead 120 4 (by omega)
    refine go T code 186 (ex_ldrw_sp 5#5 (by decide) 120#64 T.al (by exact J1))
      (ex_ldrw_sp 5#5 (by decide) 120#64 T.al (by exact J2))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have I1 := M1.pair 128 _ _ (by omega) B1c.1 B1c.2
    have I2 := M2.pair 128 _ _ (by omega) B2c.1 B2c.2
    refine go T code 187 (ex_ldp64_sp 3#5 7#5 (by decide) (by decide) 128#64 T.al (by exact I1.1) (by exact I1.2.1))
      (ex_ldp64_sp 3#5 7#5 (by decide) (by decide) 128#64 T.al (by exact I2.1) (by exact I2.2.1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, I1.2.2.1, I1.2.2.2,
      I2.2.2.1, I2.2.2.2]
    refine go T code 188 (ex_add32_imm 5#5 5#5 (by decide) (by decide) 1#12)
      (ex_add32_imm 5#5 5#5 (by decide) (by decide) 1#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 189 (ex_rev32 0#5 5#5 (by decide) (by decide))
      (ex_rev32 0#5 5#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have V1 := M1.ctxW32 12 (by unfold Sec; omega)
    have V2 := M2.ctxW32 12 (by unfold Sec; omega)
    refine go T code 190 (ex_strw 0#5 27#5 (by decide) (by decide) 12#64 (by simp [a27]; exact V1.1))
      (ex_strw 0#5 27#5 (by decide) (by decide) 12#64 (by simp [b27]; exact V2.1))
      (by simp [leakedValues, evalAddrMode, a27, b27]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a27, b27] at C1 C2 ⊢
    have N1 := fun v => V1.2 v
    have N2 := fun v => V2.2 v
    have K1a := fun v => (N1 v).ctxRead 16 8 (by omega)
    have K2a := fun v => (N2 v).ctxRead 16 8 (by omega)
    refine go T code 191 (ex_ldr64_gpr 1#5 27#5 (by decide) (by decide) 16#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a27]; exact K1a _))
      (ex_ldr64_gpr 1#5 27#5 (by decide) (by decide) 16#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b27]; exact K2a _))
      (by simp [leakedValues, evalAddrMode, a27, b27]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have IA1 := fun v => (N1 v).inRead T.ok1 (k + 16 * j) 8 (by omega)
    have IA2 := fun v => (N2 v).inRead T.ok2 (k + 16 * j) 8 (by omega)
    refine go T code 192 (ex_ldur64 0#5 28#5 (by decide) (by decide) 18446744073709551600#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub16]; exact IA1 _))
      (ex_ldur64 0#5 28#5 (by decide) (by decide) 18446744073709551600#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub16]; exact IA2 _))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have T1 := fun v => (N1 v).stkR64 112 (wv (left / 16 - 1)) (by omega) A1c
    have T2 := fun v => (N2 v).stkR64 112 (wv (left / 16 - 1)) (by omega) A2c
    have T1' := fun v => (N1 v).stkRead 112 8 (by omega)
    have T2' := fun v => (N2 v).stkRead 112 8 (by omega)
    refine go T code 193 (ex_ldr64_sp 6#5 (by decide) 112#64 T.al (by exact T1' _))
      (ex_ldr64_sp 6#5 (by decide) 112#64 T.al (by exact T2' _))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, T1, T2]
    refine go T code 194 (ex_eor64 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (ex_eor64 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have O1 := fun v => (N1 v).outW64 T.ok1 (k + 16 * j) (by omega)
    have O2 := fun v => (N2 v).outW64 T.ok2 (k + 16 * j) (by omega)
    refine go T code 195 (ex_stur64 0#5 19#5 (by decide) (by decide) 18446744073709551600#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a19, sub16]; exact (O1 _).1))
      (ex_stur64 0#5 19#5 (by decide) (by decide) 18446744073709551600#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b19, sub16]; exact (O2 _).1))
      (by simp [leakedValues, evalAddrMode, a19, b19]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a19, b19, sub16] at C1 C2 ⊢
    have M1e := fun v w => (O1 v).2 w
    have M2e := fun v w => (O2 v).2 w
    have JA1 := fun v w => (M1e v w).inRead T.ok1 (k + 16 * j + 8) 8 (by omega)
    have JA2 := fun v w => (M2e v w).inRead T.ok2 (k + 16 * j + 8) 8 (by omega)
    refine go T code 196 (ex_ldur64 0#5 28#5 (by decide) (by decide) 18446744073709551608#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub8]; exact JA1 _ _))
      (ex_ldur64 0#5 28#5 (by decide) (by decide) 18446744073709551608#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, sub8]; exact JA2 _ _))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have L1 := fun v w => (M1e v w).ctxRead 24 8 (by omega)
    have L2 := fun v w => (M2e v w).ctxRead 24 8 (by omega)
    refine go T code 197 (ex_ldr64_gpr 1#5 27#5 (by decide) (by decide) 24#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a27]; exact L1 _ _))
      (ex_ldr64_gpr 1#5 27#5 (by decide) (by decide) 24#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b27]; exact L2 _ _))
      (by simp [leakedValues, evalAddrMode, a27, b27]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 198 (ex_eor64 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (ex_eor64 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have Qa1 := fun v w => (M1e v w).outW64 T.ok1 (k + 16 * j + 8) (by omega)
    have Qa2 := fun v w => (M2e v w).outW64 T.ok2 (k + 16 * j + 8) (by omega)
    refine go T code 199 (ex_stur64 0#5 19#5 (by decide) (by decide) 18446744073709551608#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a19, sub8]; exact (Qa1 _ _).1))
      (ex_stur64 0#5 19#5 (by decide) (by decide) 18446744073709551608#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b19, sub8]; exact (Qa2 _ _).1))
      (by simp [leakedValues, evalAddrMode, a19, b19]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a19, b19, sub8] at C1 C2 ⊢
    refine go T code 200 (ex_cmp_reg 19#5 3#5 (by decide) (by decide))
      (ex_cmp_reg 19#5 3#5 (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a19, b19]
    refine go T code 201 (ex_bcond .NE 18446744073709551520#64)
      (ex_bcond .NE 18446744073709551520#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    have ne : b.out + wv (k + 16 * j + 16) ≠ b.out + wv (k + 16 * (left / 16)) ↔
        j + 1 ≠ left / 16 := by
      rw [ptr_ne _ (by omega) (by omega)]; omega
    simp only [ne_cmp, ne, decide_eq_true_eq]
    have en : k + 16 * j + 16 = k + 16 * (j + 1) := by omega
    have R : ∀ t : BitVec 5 → BitVec 64,
        t 27#5 = b.c → t 20#5 = lib.fnAddr b.pl "aes_v8_encrypt" → t 21#5 = b.kp →
        t 23#5 = wv left → t 7#5 = b.inp + wv k → t 26#5 = b.out + wv k →
        t 28#5 = b.inp + wv (k + 16 * j + 16) → t 19#5 = b.out + wv (k + 16 * j + 16) →
        t 3#5 = b.out + wv (k + 16 * (left / 16)) → t 6#5 = wv (left / 16 - 1) →
        t 24#5 = wv (left - 16) → t 22#5 = b.c + 16#64 → RB b k left (j + 1) t := by
      intro t a1 a2 a3 a4 a5 a6 e28 e19 e3 e6 e24 e22
      exact ⟨⟨a1, a2, a3, a4, a5, a6, sum, small⟩, by rw [e28, en], by rw [e19, en], e3, e6,
        e24, e22⟩
    by_cases h : j + 1 ≠ left / 16
    · rw [if_pos h, br _ _ 201 177 18446744073709551520#64 (by decide)]
      refine ih (j + 1) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
        (R _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (R _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        U1c U2c hpb S1c S2c ((Qa1 _ _).2 _) ((Qa2 _ _).2 _)
      all_goals simp [a19, a20, a21, a22, a23, a24, a26, a27, b19, b20, b21, b22, b23, b24, b26,
        b27]
    · rw [if_neg h, A4]
      have eB : j + 1 = left / 16 := by omega
      rw [← eB] at kEnd
      refine kEnd _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
        (R _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (R _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        U1c U2c hpb S1c S2c ((Qa1 _ _).2 _) ((Qa2 _ _).2 _)
      all_goals simp [a19, a20, a21, a22, a23, a24, a26, a27, b19, b20, b21, b22, b23, b24, b26,
        b27]

set_option maxHeartbeats 1000000 in
/-- The last whole blocks: hash the input, then decrypt (indices 163–212). -/
theorem bulk (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 144) (k left m : Nat) (h16 : 16 ≤ left)
    (kEnd : ∀ k left, left < 16 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 125)
      (RE b k left) (Pn m)) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 163)
      (fun r => RE b k left r ∧ r 3#5 = wv (16 * (left / 16))) (PnP b m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
  obtain ⟨h1, a3⟩ := h1
  obtain ⟨h2, b3⟩ := h2
  have sum := h1.sum
  have small := h1.small
  have l1 := S1.len
  have l2 := S2.len
  have hl : left < 2 ^ 64 := by omega
  have x7 : r1 7#5 = b.inp + wv k := h1.inp
  have y7 : r2 7#5 = b.inp + wv k := h2.inp
  have Z1 := M1.pair 112 _ _ (by omega) e1.2.1 e1.2.2
  have Z2 := M2.pair 112 _ _ (by omega) e2.2.1 e2.2.2
  refine go T code 163 (ex_ldp64_sp 1#5 0#5 (by decide) (by decide) 112#64 T.al (by exact Z1.1) (by exact Z1.2.1))
    (ex_ldp64_sp 1#5 0#5 (by decide) (by decide) 112#64 T.al (by exact Z2.1) (by exact Z2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, Z1.2.2.1, Z1.2.2.2,
    Z2.2.2.1, Z2.2.2.2]
  refine go T code 164 (ex_mov 2#5 7#5 (by decide) (by decide))
    (ex_mov 2#5 7#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, x7, y7]
  have P1 := M1.ghashPtr hpb
  have P2 := M2.ghashPtr hpb
  refine go T code 165 (ex_ldr64_gpr 5#5 27#5 (by decide) (by decide) 360#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c]; exact P1.1))
    (ex_ldr64_gpr 5#5 27#5 (by decide) (by decide) 360#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, P1.2, P2.2]
  have W1 := M1.stkW64 112 (by omega)
  have W2 := M2.stkW64 112 (by omega)
  refine go T code 166 (ex_str64_sp 7#5 (by decide) 112#64 T.al (by exact W1.1))
    (ex_str64_sp 7#5 (by decide) 112#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, x7, y7] at C1 C2 ⊢
  have M1' := W1.2 (b.inp + wv k)
  have M2' := W2.2 (b.inp + wv k)
  have U1 := e1.1.keep (o := 112) (w := unpack64 (b.inp + wv k))
    (by rw [unpack64_length]; omega) (by omega)
  have U2 := e2.1.keep (o := 112) (w := unpack64 (b.inp + wv k))
    (by rw [unpack64_length]; omega) (by omega)
  have V1 := Slot.same stk1 112 (b.inp + wv k) (by omega)
  have V2 := Slot.same stk2 112 (b.inp + wv k) (by omega)
  have S1' := S1.local 112 (w := unpack64 (b.inp + wv k)) (by omega)
    (by rw [unpack64_length]; omega)
  have S2' := S2.local 112 (w := unpack64 (b.inp + wv k)) (by omega)
    (by rw [unpack64_length]; omega)
  generalize splice stk1 112 (unpack64 (b.inp + wv k)) = k1 at M1' U1 V1 S1'
  generalize splice stk2 112 (unpack64 (b.inp + wv k)) = k2 at M2' U2 V2 S2'
  generalize Memory.write64 m1 (b.fp + 112#64) (b.inp + wv k) = n1 at M1' C1 ⊢
  generalize Memory.write64 m2 (b.fp + 112#64) (b.inp + wv k) = n2 at M2' C2 ⊢
  have e8 : wv left - (16#12).zeroExtend 64 = wv (left - 16) := by
    rw [show (16#12).zeroExtend 64 = wv 16 from rfl, wv_sub h16]
  refine go T code 167 (ex_sub_imm 24#5 23#5 (by decide) (by decide) 16#12)
    (ex_sub_imm 24#5 23#5 (by decide) (by decide) 16#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.cnt, h2.cnt, e8]
  refine go T code 168 (ex_mov 19#5 26#5 (by decide) (by decide))
    (ex_mov 19#5 26#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.out, h2.out]
  refine go T code 169 (ex_add_imm 22#5 27#5 (by decide) (by decide) 16#12)
    (ex_add_imm 22#5 27#5 (by decide) (by decide) 16#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c,
    show (16#12).zeroExtend 64 = 16#64 from rfl]
  refine go T code 170 (ex_blr 5#5 (by decide)) (ex_blr 5#5 (by decide))
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  refine call_ghashBuf T g1 g2 C1 C2 (ret := A b.pl 0xed84 (170 + 1)) (by simp) (by simp)
    true k (16 * (left / 16)) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [a3]) (by simp [b3]) M1' M2' ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have F : ∀ (r t : BitVec 5 → BitVec 64) (x y z w u o : BitVec 64), RE b k left r →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
        upd (upd (upd (upd (upd (upd (upd (upd (upd r 1#5 x) 0#5 y) 2#5 z) 5#5 w) 24#5
          (wv (left - 16))) 19#5 (b.out + wv k)) 22#5 (b.c + 16#64)) 3#5 u) 30#5 o j) →
      t 27#5 = b.c ∧ t 20#5 = lib.fnAddr b.pl "aes_v8_encrypt" ∧ t 21#5 = b.kp ∧
        t 23#5 = wv left ∧ t 26#5 = b.out + wv k ∧ t 24#5 = wv (left - 16) ∧
        t 19#5 = b.out + wv k ∧ t 22#5 = b.c + 16#64 := by
    intro r t x y z w u o h K
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [K 27#5 (by decide) (by decide)]; simp [h.c]
    · rw [K 20#5 (by decide) (by decide)]; simp [h.enc]
    · rw [K 21#5 (by decide) (by decide)]; simp [h.kp]
    · rw [K 23#5 (by decide) (by decide)]; simp [h.cnt]
    · rw [K 26#5 (by decide) (by decide)]; simp [h.out]
    · rw [K 24#5 (by decide) (by decide)]; simp
    · rw [K 19#5 (by decide) (by decide)]; simp
    · rw [K 22#5 (by decide) (by decide)]; simp
  have K1' : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t1 j =
      upd (upd (upd (upd (upd (upd (upd (upd (upd r1 1#5 (b.c + 96#64)) 0#5 (b.c + 64#64)) 2#5
        (b.inp + wv k)) 5#5 (lib.fnAddr b.pl "gcm_ghash_v8")) 24#5 (wv (left - 16))) 19#5
        (b.out + wv k)) 22#5 (b.c + 16#64)) 3#5 (r1 3#5)) 30#5 (A b.pl 0xed84 (170 + 1)) j := by
    intro j a c
    rw [K1 j a c]
    have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    simp [ne 3#5 (by decide)]
  have K2' : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t2 j =
      upd (upd (upd (upd (upd (upd (upd (upd (upd r2 1#5 (b.c + 96#64)) 0#5 (b.c + 64#64)) 2#5
        (b.inp + wv k)) 5#5 (lib.fnAddr b.pl "gcm_ghash_v8")) 24#5 (wv (left - 16))) 19#5
        (b.out + wv k)) 22#5 (b.c + 16#64)) 3#5 (r2 3#5)) 30#5 (A b.pl 0xed84 (170 + 1)) j := by
    intro j a c
    rw [K2 j a c]
    have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    simp [ne 3#5 (by decide)]
  obtain ⟨a27, a20, a21, a23, a26, a24, a19, a22⟩ := F _ _ _ _ _ _ _ _ h1 K1'
  obtain ⟨b27, b20, b21, b23, b26, b24, b19, b22⟩ := F _ _ _ _ _ _ _ _ h2 K2'
  clear K1 K2 K1' K2' F
  have l1' := S1'.len
  have l2' := S2'.len
  have Y1 := M1.stkR64 112 (b.inp + wv k) (by omega) V1
  have Y2 := M2.stkR64 112 (b.inp + wv k) (by omega) V2
  have Y1' := M1.stkRead 112 8 (by omega)
  have Y2' := M2.stkRead 112 8 (by omega)
  refine go T code 171 (ex_ldr64_sp 7#5 (by decide) 112#64 T.al (by exact Y1'))
    (ex_ldr64_sp 7#5 (by decide) 112#64 T.al (by exact Y2'))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, Y1, Y2]
  have e4 : wv left >>> 4 = wv (left / 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, wv_toNat hl, wv_toNat (by omega), Nat.shiftRight_eq_div_pow]
  refine go T code 172 (ex_lsr64 0#5 23#5 (by decide) (by decide))
    (ex_lsr64 0#5 23#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a23, b23, e4]
  have Z1' := M1.stkRead 108 4 (by omega)
  have Z2' := M2.stkRead 108 4 (by omega)
  refine go T code 173 (ex_ldrw_sp 5#5 (by decide) 108#64 T.al (by exact Z1'))
    (ex_ldrw_sp 5#5 (by decide) 108#64 T.al (by exact Z2'))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have e10 : wv (left / 16) - (1#12).zeroExtend 64 = wv (left / 16 - 1) := by
    rw [show (1#12).zeroExtend 64 = wv 1 from rfl, wv_sub (by omega)]
  refine go T code 174 (ex_sub_imm 6#5 0#5 (by decide) (by decide) 1#12)
    (ex_sub_imm 6#5 0#5 (by decide) (by decide) 1#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, e10]
  have e7 : b.out + wv k + shift64 (wv (left / 16)) .LSL 4 =
      b.out + wv (k + 16 * (left / 16)) := by
    have : shift64 (wv (left / 16)) .LSL 4 = wv (16 * (left / 16)) := by
      show wv (left / 16) <<< 4 = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, wv_toNat (by omega), wv_toNat (by omega), Nat.shiftLeft_eq]
      omega
    rw [this]
    exact add_add_ofNat _ k _
  refine go T code 175 (ex_add_shift 3#5 26#5 0#5 (by decide) (by decide) (by decide) .LSL 4)
    (ex_add_shift 3#5 26#5 0#5 (by decide) (by decide) (by decide) .LSL 4)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a26, b26, e7]
  refine go T code 176 (ex_mov 28#5 7#5 (by decide) (by decide))
    (ex_mov 28#5 7#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  have after : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 202)
      (fun r => RB b k left (left / 16) r) (Pn m) := by
    intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
    have l1 := S1.len
    have l2 := S2.len
    have Y1 := M1.stkRead 108 4 (by omega)
    have Y2 := M2.stkRead 108 4 (by omega)
    refine go T code 202 (ex_ldrw_sp 1#5 (by decide) 108#64 T.al (by exact Y1))
      (ex_ldrw_sp 1#5 (by decide) 108#64 T.al (by exact Y2))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have eB : 16 * ((left - 16) / 16) = 16 * (left / 16 - 1) := by omega
    refine go T code 203 (ex_and_imm 0#5 24#5 (by decide) (by decide) 18446744073709551600#64)
      (ex_and_imm 0#5 24#5 (by decide) (by decide) 18446744073709551600#64)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.x24, h2.x24,
      and_m16 (show left - 16 < 2 ^ 64 by omega), eB]
    have x7 : r1 7#5 = b.inp + wv k := h1.re.inp
    have y7 : r2 7#5 = b.inp + wv k := h2.re.inp
    have x26 : r1 26#5 = b.out + wv k := h1.re.out
    have y26 : r2 26#5 = b.out + wv k := h2.re.out
    have eP : ∀ p : BitVec 64, p + wv k + (16#12).zeroExtend 64 = p + wv (k + 16) :=
      fun p => add_add_ofNat p k 16
    refine go T code 204 (ex_add_imm 7#5 7#5 (by decide) (by decide) 16#12)
      (ex_add_imm 7#5 7#5 (by decide) (by decide) 16#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, x7, y7, eP]
    refine go T code 205 (ex_add_imm 26#5 26#5 (by decide) (by decide) 16#12)
      (ex_add_imm 26#5 26#5 (by decide) (by decide) 16#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, x26, y26, eP]
    refine go T code 206 (ex_add32_imm 25#5 1#5 (by decide) (by decide) 1#12)
      (ex_add32_imm 25#5 1#5 (by decide) (by decide) 1#12)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have eS : ∀ p : BitVec 64, p + wv (k + 16) + shift64 (wv (16 * (left / 16 - 1))) .LSL 0 =
        p + wv (k + 16 * (left / 16)) := fun p => by
      rw [show shift64 (wv (16 * (left / 16 - 1))) .LSL 0 = wv (16 * (left / 16 - 1)) from
        BitVec.shiftLeft_zero _]
      refine (add_add_ofNat p (k + 16) _).trans ?_
      unfold wv
      congr 2; omega
    refine go T code 207 (ex_add_shift 7#5 7#5 0#5 (by decide) (by decide) (by decide) .LSL 0)
      (ex_add_shift 7#5 7#5 0#5 (by decide) (by decide) (by decide) .LSL 0)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, eS]
    refine go T code 208 (ex_add_shift 26#5 26#5 0#5 (by decide) (by decide) (by decide) .LSL 0)
      (ex_add_shift 26#5 26#5 0#5 (by decide) (by decide) (by decide) .LSL 0)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, eS]
    refine go T code 209 (ex_and_imm 23#5 23#5 (by decide) (by decide) 15#64)
      (ex_and_imm 23#5 23#5 (by decide) (by decide) 15#64)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.re.cnt, h2.re.cnt,
      and_15 (show left < 2 ^ 64 by omega)]
    refine go T code 210 (ex_add32 0#5 25#5 6#5 (by decide) (by decide) (by decide))
      (ex_add32 0#5 25#5 6#5 (by decide) (by decide) (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have W1 := M1.stkW32 108 (by omega)
    have W2 := M2.stkW32 108 (by omega)
    refine go T code 211 (ex_strw_sp 0#5 (by decide) 108#64 T.al (by exact W1.1))
      (ex_strw_sp 0#5 (by decide) 108#64 T.al (by exact W2.1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem] at C1 C2 ⊢
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
    refine go T code 212 (ex_b 18446744073709551268#64)
      (ex_b 18446744073709551268#64)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [br _ _ (211 + 1) 125 18446744073709551268#64 (by decide)]
    have R : ∀ r : BitVec 5 → BitVec 64, RE b k left r → ∀ t : BitVec 5 → BitVec 64,
        t 27#5 = r 27#5 → t 20#5 = r 20#5 → t 21#5 = r 21#5 → t 23#5 = wv (left % 16) →
        t 7#5 = b.inp + wv (k + 16 * (left / 16)) →
        t 26#5 = b.out + wv (k + 16 * (left / 16)) →
        RE b (k + 16 * (left / 16)) (left % 16) t := by
      intro r h t a1 a2 a3 a4 a5 a6
      exact ⟨a1.trans h.c, a2.trans h.enc, a3.trans h.kp, a4, a5, a6, by
        have := h.sum; omega, h.small⟩
    refine kEnd (k + 16 * (left / 16)) (left % 16) (Nat.mod_lt _ (by omega)) _ _ _ _ _ _ _ _ _ _
      pb _ _ g1 g2 C1 C2 (R r1 h1.re _ ?_ ?_ ?_ ?_ ?_ ?_) (R r2 h2.re _ ?_ ?_ ?_ ?_ ?_ ?_)
      (e1.keep (by rw [leBytes_length]; omega) (by omega))
      (e2.keep (by rw [leBytes_length]; omega) (by omega)) hpb
      (S1.local 108 (by omega) (by rw [leBytes_length]; omega))
      (S2.local 108 (by omega) (by rw [leBytes_length]; omega)) (W1.2 _) (W2.2 _)
    all_goals simp
  have R : ∀ t : BitVec 5 → BitVec 64,
      t 27#5 = b.c → t 20#5 = lib.fnAddr b.pl "aes_v8_encrypt" → t 21#5 = b.kp →
      t 23#5 = wv left → t 7#5 = b.inp + wv k → t 26#5 = b.out + wv k →
      t 28#5 = b.inp + wv k → t 19#5 = b.out + wv k →
      t 3#5 = b.out + wv (k + 16 * (left / 16)) → t 6#5 = wv (left / 16 - 1) →
      t 24#5 = wv (left - 16) → t 22#5 = b.c + 16#64 → RB b k left 0 t := by
    intro t a1 a2 a3 a4 a5 a6 e28 e19 e3 e6 e24 e22
    exact ⟨⟨a1, a2, a3, a4, a5, a6, sum, small⟩, by simpa using e28, by simpa using e19, e3, e6,
      e24, e22⟩
  refine lastLoop (r01 := r01) (r02 := r02) T hN k left m h16 after (left / 16) 0 (by omega)
    (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
    (R _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (R _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    U1 U2 hpb S1' S2' M1 M2
  all_goals simp [a19, a20, a21, a22, a23, a24, a26, a27, b19, b20, b21, b22, b23, b24, b26, b27]

end

end AesGcmCtGcm.Dec
end

section
/-! # From the contract of an encryption or decryption call to the walk of the two runs -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- The memory one run starts from, taken apart. -/
theorem entry_mem {pl : Placement} {ex : String → Option (State → State)} {ctr : Bool}
    {frame N : Nat} (hN : N ≤ frame) (hfr : frame < 2 ^ 64) {c : State}
    {kp : BitVec 64} {cb ks x o : List (BitVec 8)} {roK : Bool} {io : Option Bool}
    {F : SepProp}
    (h : c.mem ⊨ gcmCryptPre ctr frame pl ((kp, cb, roK, ks), io, x, o) c ∗ lib.dataInit pl ∗ F)
    (c0 inp out : BitVec 64) (e0 : c.regs.regs 0#5 = c0) (e1 : c.regs.regs 1#5 = inp)
    (e2 : c.regs.regs 2#5 = out) :
    (c.regs.regs 3#5).toNat = x.length ∧
    (ctr = true → c.regs.regs 4#5 = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" ∨
      c.regs.regs 4#5 = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3") ∧
    KsOk ks ∧ (io = none → inp = out) ∧ PbOk pl kp (ctxPubBytes cb) ∧
    ∃ stk : List (BitVec 8), stk.length = N ∧
      Mem ⟨pl, ex, c0, inp, out, kp, c.sp, x.length, N, io, roK, roundsOf ks⟩
        ⟨x, ks, memRegion (c.sp - BitVec.ofNat 64 frame) (frame - N) ∗ F⟩ (ctxPubBytes cb) stk
        c.mem := by
  unfold gcmCryptPre gcmCtx at h
  dsimp only at h
  have r0 : c.readReg64 .x0 = c0 := e0
  have r1 : c.readReg64 .x1 = inp := e1
  have r2 : c.readReg64 .x2 = out := e2
  rw [r0, r1, r2, show c.readReg64 .x3 = c.regs.regs 3#5 from rfl,
    show c.readReg64 .x4 = c.regs.regs 4#5 from rfl] at h
  simp only [sepConj_assoc] at h
  rw [sat_pure_sep] at h
  obtain ⟨⟨h3, ho, h4⟩, h⟩ := h
  rw [sat_pure_sep] at h
  obtain ⟨⟨hc, hk⟩, h⟩ := h
  -- the buffers
  have io1 : ∃ y : List (BitVec 8), y.length = x.length ∧ (io = none → inp = out) ∧
      (c.mem ⊨ (c0 ↦ₛ cb) ∗ bytesIn roK kp ks ∗ ioPost io inp out x y ∗ stackFrame c frame ∗
        lib.dataInit pl ∗ F) := by
    cases io with
    | none =>
      unfold ioPre at h
      dsimp only at h
      have h' : c.mem ⊨ ⌜inp = out⌝ ∗ ((c0 ↦ₛ cb) ∗ bytesIn roK kp ks ∗ (inp ↦ₛ x) ∗
          stackFrame c frame ∗ lib.dataInit pl ∗ F) := Satisfies.of_eq h (by ac_rfl)
      rw [sat_pure_sep] at h'
      exact ⟨x, rfl, fun _ => h'.1, h'.2⟩
    | some ro =>
      unfold ioPre at h
      dsimp only at h
      exact ⟨o, ho, fun e => by simp at e, Satisfies.of_eq h (by simp only [ioPost]; try ac_rfl)⟩
  obtain ⟨y, hy, hplace, h⟩ := io1
  -- the stack frame
  have split : stackFrame c frame ⊢ memRegion (c.sp - BitVec.ofNat 64 frame) (frame - N) ∗
      memRegion (c.sp - BitVec.ofNat 64 N) N := by
    unfold stackFrame
    have e : c.sp - BitVec.ofNat 64 N =
        c.sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 (frame - N) := by
      rw [show BitVec.ofNat 64 frame = BitVec.ofNat 64 (frame - N) + BitVec.ofNat 64 N by
        rw [← BitVec.ofNat_add]; congr 1; omega]
      generalize BitVec.ofNat 64 (frame - N) = p
      generalize BitVec.ofNat 64 N = q
      bv_omega
    rw [e]
    intro hp hh
    have := memRegion_split (c.sp - BitVec.ofNat 64 frame) (frame - N) N (by omega) hp
      (by rwa [show frame - N + N = frame by omega])
    exact this
  have h' : c.mem ⊨ stackFrame c frame ∗ ((c0 ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      ioPost io inp out x y ∗ lib.dataInit pl ∗ F) := Satisfies.of_eq h (by ac_rfl)
  have h2 := sat_sep_mono h' split
  have h3' : c.mem ⊨ memRegion (c.sp - BitVec.ofNat 64 N) N ∗
      (memRegion (c.sp - BitVec.ofNat 64 frame) (frame - N) ∗ (c0 ↦ₛ cb) ∗ bytesIn roK kp ks ∗
        ioPost io inp out x y ∗ lib.dataInit pl ∗ F) := Satisfies.of_eq h2 (by ac_rfl)
  have h4' := sat_sep_mono h3' (memRegion_entails_bytes _ N (by omega))
  rw [sepExists_sepConj, sat_sepExists] at h4'
  obtain ⟨stk, h5⟩ := h4'
  rw [sepConj_assoc, sat_pure_sep] at h5
  obtain ⟨hl, h6⟩ := h5
  have pb : PbOk pl kp (ctxPubBytes cb) := by
    obtain ⟨cl, c360, c368, c384, c392, c376, c380⟩ := hc
    refine ⟨pub_length cb cl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← pub_uAt cb cl 8 360 16 (by omega)]; exact c360
    · rw [← pub_uAt cb cl 8 368 24 (by omega)]; exact c368
    · rw [← pub_uAt cb cl 8 384 40 (by omega)]; exact c384
    · rw [← pub_uAt cb cl 8 392 48 (by omega)]; exact c392
    · rw [← pub_uAt cb cl 4 376 32 (by omega)]; exact c376
    · rw [← pub_uAt cb cl 4 380 36 (by omega)]; exact c380
  refine ⟨h3, h4, hk, hplace, pb, stk, hl, cb, y, hc.1, rfl, hy, ?_⟩
  have h7 : c.mem ⊨ (c0 ↦ₛ cb) ∗ ((c.sp - BitVec.ofNat 64 N) ↦ₛ stk) ∗
      ioPost io inp out x y ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (memRegion (c.sp - BitVec.ofNat 64 frame) (frame - N) ∗ F) :=
    Satisfies.of_eq h6 (by ac_rfl)
  exact h7

/-- The memory one run ends with, as the post-condition wants it. -/
theorem exit_mem {b : Pm} {s : Sc} {pb stk : List (BitVec 8)} {m : Memory} {frame : Nat}
    (hN : b.N ≤ frame) (hfr : frame < 2 ^ 64) {F : SepProp} {c : State} (hsp : c.sp = b.sp)
    (hF : s.F = memRegion (b.sp - BitVec.ofNat 64 frame) (frame - b.N) ∗ F)
    (ok : Ok b s) (hpb : PbOk b.pl b.kp pb) (hl : stk.length = b.N)
    (M : Mem b s pb stk m) :
    ∃ cb y : List (BitVec 8), ctxPubBytes cb = pb ∧ y.length = s.x.length ∧
      (m ⊨ (gcmCtx b.pl b.c (b.kp, cb, b.roK, s.ks) ∗ ioPost b.io b.inp b.out s.x y ∗
        stackFrame c frame) ∗ lib.dataInit b.pl ∗ F) := by
  obtain ⟨cb, y, hc, hp, hy, h⟩ := M
  refine ⟨cb, y, hp, hy.trans ok.xl.symm, ?_⟩
  have ctx : CtxOk b.pl b.kp cb := by
    refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pub_uAt cb hc 8 360 16 (by omega), hp]; exact hpb.ghash
    · rw [pub_uAt cb hc 8 368 24 (by omega), hp]; exact hpb.gmult
    · rw [pub_uAt cb hc 8 384 40 (by omega), hp]; exact hpb.enc
    · rw [pub_uAt cb hc 8 392 48 (by omega), hp]; exact hpb.key
    · rw [pub_uAt cb hc 4 376 32 (by omega), hp]; exact hpb.mres
    · rw [pub_uAt cb hc 4 380 36 (by omega), hp]; exact hpb.ares
  have merge : memRegion (b.sp - BitVec.ofNat 64 frame) (frame - b.N) ∗ (b.fp ↦ₛ stk) ⊢
      stackFrame c frame := by
    have e : b.fp = b.sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 (frame - b.N) := by
      unfold Pm.fp
      rw [show BitVec.ofNat 64 frame = BitVec.ofNat 64 (frame - b.N) + BitVec.ofNat 64 b.N by
        rw [← BitVec.ofNat_add]; congr 1; omega]
      generalize BitVec.ofNat 64 (frame - b.N) = p
      generalize BitVec.ofNat 64 b.N = q
      bv_omega
    intro hp' hh
    have h1 := sepConj_mono (P := memRegion (b.sp - BitVec.ofNat 64 frame) (frame - b.N))
      (fun _ x => x) (bytes_entails_memRegion b.fp stk) hp' hh
    rw [hl] at h1
    have h2 := memRegion_merge (b.sp - BitVec.ofNat 64 frame) b.fp (frame - b.N) b.N e
      (by omega) (by omega) hp' h1
    unfold stackFrame
    rw [hsp]
    rwa [show frame - b.N + b.N = frame by omega] at h2
  rw [hF] at h
  have h' : m ⊨ (memRegion (b.sp - BitVec.ofNat 64 frame) (frame - b.N) ∗ (b.fp ↦ₛ stk)) ∗
      ((b.c ↦ₛ cb) ∗ bytesIn b.roK b.kp s.ks ∗ ioPost b.io b.inp b.out s.x y ∗
        lib.dataInit b.pl ∗ F) := Satisfies.of_eq h (by ac_rfl)
  have h2 := sat_sep_mono h' merge
  unfold gcmCtx
  dsimp only
  simp only [sepConj_assoc]
  rw [sat_pure_sep]
  exact ⟨⟨ctx, ok.ks⟩, Satisfies.of_eq h2 (by ac_rfl)⟩

/-- The contract of `CRYPTO_gcm128_{en,de}crypt[_ctr32]` from a walk of the two runs, from the
entry to the final continuation `Fin`. -/
theorem crypt_top {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {a : BitVec 64} {n : Nat} {ctr : Bool} {frame N : Nat} (hn : 4 ≤ n)
    (hn4 : ctr = true → 5 ≤ n) (hN : N ≤ frame) (hfr : frame < 2 ^ 64) (hN16 : N % 16 = 0)
    (walk : ∀ (stop₁ stop₂ : State → Prop) (b : Pm) (s1 s2 : Sc) (c1 c2 : State)
      (pb stk1 stk2 : List (BitVec 8)), b.pl = pl → b.ex = ex → b.N = N →
      Two b s1 s2 stop₁ stop₂ → c1.status = .Running → c2.status = .Running →
      (P b.pl b.ex).CodeLoaded c1.mem → (P b.pl b.ex).CodeLoaded c2.mem →
      c1.pc = a → c2.pc = a → c1.sp = b.sp → c2.sp = b.sp →
      c1.regs.regs 30#5 = c2.regs.regs 30#5 →
      c1.regs.regs 0#5 = b.c → c2.regs.regs 0#5 = b.c →
      c1.regs.regs 1#5 = b.inp → c2.regs.regs 1#5 = b.inp →
      c1.regs.regs 2#5 = b.out → c2.regs.regs 2#5 = b.out →
      c1.regs.regs 3#5 = wv b.n → c2.regs.regs 3#5 = wv b.n →
      (ctr = true → c1.regs.regs 4#5 = c2.regs.regs 4#5 ∧
        (c1.regs.regs 4#5 = lib.fnAddr b.pl "aes_v8_ctr32_encrypt_blocks" ∨
          c1.regs.regs 4#5 = lib.fnAddr b.pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")) →
      PbOk b.pl b.kp pb → stk1.length = N → stk2.length = N →
      Mem b s1 pb stk1 c1.mem → Mem b s2 pb stk2 c2.mem →
      (∃ G1, s1.F = memRegion (b.sp - BitVec.ofNat 64 frame) (frame - N) ∗ G1) →
      (∃ G2, s2.F = memRegion (b.sp - BitVec.ofNat 64 frame) (frame - N) ∗ G2) →
      Fin b s1 s2 stop₁ stop₂ (c1.regs.regs 30#5) c1.regs.regs c2.regs.regs →
      ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ c1 c2) :
    CallCT pl ex a n (gcmCryptPre ctr frame) gcmCryptPub (gcmCryptPost frame pl) := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨⟨kp, cb1, roK, ks1⟩, io, x, o1⟩ := x1
  obtain ⟨⟨kp', cb2, roK', ks2⟩, io', x', o2⟩ := x2
  obtain ⟨⟨hkp, hcb, hro, hrounds⟩, hio⟩ := hpub
  subst hkp hro hio
  have a0 := hargs 0#5 (by simp; omega)
  have a1 := hargs 1#5 (by simp; omega)
  have a2 := hargs 2#5 (by simp; omega)
  have a3 := hargs 3#5 (by simp; omega)
  have E1 := entry_mem (ex := ex) hN hfr hm1 _ _ _ rfl rfl rfl
  have E2 := entry_mem (ex := ex) hN hfr hm2 _ _ _ a0.symm a1.symm a2.symm
  obtain ⟨h31, h41, hk1, hpl1, pb1, stk1, l1, M1⟩ := E1
  obtain ⟨h32, _, hk2, _, _, stk2, l2, M2⟩ := E2
  have hlen : x'.length = x.length := by rw [← h31, ← h32, a3]
  rw [← hent.sp, hlen, ← hrounds, ← hcb] at M2
  let b : Pm := ⟨pl, ex, c1.regs.regs 0#5, c1.regs.regs 1#5, c1.regs.regs 2#5, kp, c1.sp,
    x.length, N, io, roK, roundsOf ks1⟩
  let s1 : Sc := ⟨x, ks1, memRegion (c1.sp - BitVec.ofNat 64 frame) (frame - N) ∗ F1⟩
  let s2 : Sc := ⟨x', ks2, memRegion (c1.sp - BitVec.ofNat 64 frame) (frame - N) ∗ F2⟩
  have nlt : x.length < 2 ^ 64 := by rw [← h31]; exact (c1.regs.regs 3#5).isLt
  have ok1 : Ok b s1 := ⟨rfl, hk1, rfl, nlt, hpl1⟩
  have ok2 : Ok b s2 := ⟨hlen, hk2, hrounds.symm, nlt, hpl1⟩
  have al : (b.fp &&& 0b1111#64) = 0#64 := al16_sub c1.sp N hN16 (by omega) hent.al
  have T : Two b s1 s2 stop1 stop2 := ⟨hc, hE, ok1, ok2, al⟩
  have n3 : c1.regs.regs 3#5 = wv b.n := by
    show _ = BitVec.ofNat 64 x.length
    rw [← h31, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine walk stop1 stop2 b s1 s2 c1 c2 (ctxPubBytes cb1) stk1 stk2 rfl rfl rfl T hent.run₁
    hent.run₂ hent.code₁ hent.code₂ hent.pc₁ hent.pc₂ rfl hent.sp.symm hent.lr rfl a0.symm rfl
    a1.symm rfl a2.symm n3 (a3.symm.trans n3) (fun h => ⟨hargs 4#5 (by
      have := hn4 h
      simp; omega), h41 h⟩) pb1 l1 l2 M1 M2 ⟨F1, rfl⟩ ⟨F2, rfl⟩ ?_
  intro d1 d2 t1 t2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 K1 K2 h0 hpb l1 l2 M1 M2
  have X1 := exit_mem (b := b) (s := s1) (frame := frame) hN hfr (F := F1) (c := c1) rfl rfl ok1
    hpb l1 M1
  have X2 := exit_mem (b := b) (s := s2) (frame := frame) hN hfr (F := F2) (c := c2) hent.sp.symm
    rfl ok2 hpb l2 M2
  obtain ⟨cc1, y1, p1, e1, Q1⟩ := X1
  obtain ⟨cc2, y2, p2, e2, Q2⟩ := X2
  refine hk _ _ ⟨rfl, rfl, g1, C1, K1⟩ ⟨hent.lr, hent.sp, g2, C2, K2⟩ ?_
  refine ⟨h0, cc1, cc2, y1, y2, p1.trans p2.symm, e1, e2, Q1, ?_⟩
  rw [show c2.readReg64 .x0 = c1.regs.regs 0#5 from a0.symm,
    show c2.readReg64 .x1 = c1.regs.regs 1#5 from a1.symm,
    show c2.readReg64 .x2 = c1.regs.regs 2#5 from a2.symm]
  exact Q2

end AesGcmCtGcm.B
end

section
/-! # `CRYPTO_gcm128_decrypt` is constant-time -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.Dec

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.B
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

set_option maxHeartbeats 1000000 in
/-- The two runs from the joins of the function. -/
theorem body {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop}
    {r01 r02 : BitVec 5 → BitVec 64} {lr : BitVec 64} (T : Two b s1 s2 stop₁ stop₂)
    (hN : b.N = 144) (hlr1 : r01 30#5 = lr) (hlr2 : r02 30#5 = lr)
    (fin : Fin b s1 s2 stop₁ stop₂ lr r01 r02) :
    ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 21)
        (fun r => RE b 0 b.n r ∧ r 3#5 = wv b.n) (fun _ => True) ∧
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 45)
        (fun r => RE b 0 b.n r ∧ r 3#5 = wv b.n) (fun _ => True) := by
  have hn : b.n < 2 ^ 64 := T.ok1.nlt
  have epi : ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 27) (fun _ => True)
      (fun _ => True) := epiA T hN hlr1 hlr2 fin
  have s157 : ∀ m, m < 48 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 157)
      (fun r => r 27#5 = b.c ∧ r 3#5 = wv m) (fun _ => True) := fun m hm => str157 T m hm epi
  have s154 : ∀ m, m < 48 → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 154)
      (fun r => r 27#5 = b.c) (Pn m) := fun m hm => str154 T hN m hm epi
  have j125 : ∀ k left m, m < 48 → m % 16 = 0 → left < 16 →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 125) (RE b k left) (Pn m) := by
    intro k left m hm hm16 hl
    refine s125 T hN k left m (s154 m hm) (fun lp hsum => ?_)
    refine tailLoop T hN k left m hsum hl (by omega) ?_ left 0 (by omega) lp
    exact tailEnd T hN m left (by omega) (by omega) (s154 (m + left) (by omega))
  have blk : ∀ k left m, m < 48 → m % 16 = 0 → 16 ≤ left →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 163)
        (fun r => RE b k left r ∧ r 3#5 = wv (16 * (left / 16))) (PnP b m) := by
    intro k left m hm hm16 h
    exact bulk T hN k left m h (fun k left h => j125 k left m hm hm16 h)
  have j123 : ∀ k left m, m < 48 → m % 16 = 0 →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 123) (RE b k left) (Pn m) := by
    intro k left m hm hm16
    exact s123 T k left m (fun h => pre159 T hN k left m (blk k left m hm hm16 h))
      (fun h => j125 k left m hm hm16 h)
  have chunk : ∀ k left, 3071 < left → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 85)
      (RC b k left) (PnP b 0) := fun k left h =>
    chunkLoop T hN (fun k left _ => j123 k left 0 (by omega) (by omega)) left k h
  have s83 : ∀ k left, 3071 < left → ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 83)
      (RE b k left) (PnP b 0) := fun k left h => pre83 T k left (chunk k left h)
  have j77 : ∀ k left m, m < 48 → m % 16 = 0 → (m = 0 ∨ left ≤ 15) →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 77) (RE b k left) (Pn m) := by
    intro k left m hm hm16 hmm
    exact join77 T hN k left m hmm (fun _ => j123 k left m hm hm16) (fun h => s83 k left h)
  have mrg : ∀ k left m, m < 48 → m % 16 = 0 →
      ContS b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xed84 223)
        (fun r => RE b k left r ∧ r 0#5 = wv (if m = 0 then 0 else 1)) (Pn m) := by
    intro k left m hm hm16
    exact merge T hN k left m hm hm16 (fun h => j77 k left m hm hm16 h)
      (fun h => s83 k left h) (fun h => blk k left 0 (by omega) (by omega) h)
  constructor
  · refine ares T hn (fun _ => ?_) epi
    exact pend T hN 0 b.n (mrg 0 b.n 16 (by omega) (by omega))
  · refine headE T hN hn (fun m hm h16 => c121 T hN 0 b.n m hm (mrg 0 b.n m hm h16))
      (fun m hm => s157 m hm) (fun m hm h16 hn0 => ?_)
    have loop := headLoop (r01 := r01) (r02 := r02) T hN m hm (fun i hi hq => by
      refine headH T hN (i + 1) (b.n - (i + 1)) (m + i + 1) ((m % 16 + i + 1) % 16)
        (Nat.mod_lt _ (by omega)) (fun h => by omega) (fun h => by omega) (s157 _)
        (fun _ => j77 (i + 1) (b.n - (i + 1)) 0 (by omega) (by omega) (Or.inl rfl)))
      b.n 0 (by omega) (by omega) (by omega)
    intro d1 d2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2
    exact loop _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 h1 h2 e1 e2 hpb S1 S2 M1 M2

set_option maxHeartbeats 4000000 in
/-- The two runs from the entry. -/
theorem entry {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop}
    {r01 r02 : BitVec 5 → BitVec 64} {lr : BitVec 64} (T : Two b s1 s2 stop₁ stop₂)
    (hN : b.N = 144) (hlr1 : r01 30#5 = lr) (hlr2 : r02 30#5 = lr)
    (fin : Fin b s1 s2 stop₁ stop₂ lr r01 r02)
    (a10 : r01 0#5 = b.c) (a20 : r02 0#5 = b.c) (a11 : r01 1#5 = b.inp) (a21 : r02 1#5 = b.inp)
    (a12 : r01 2#5 = b.out) (a22 : r02 2#5 = b.out) (a13 : r01 3#5 = wv b.n)
    (a23 : r02 3#5 = wv b.n)
    {c1 c2 : State} {ps1 ps2 : PState} {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
    {pb stk1 stk2 : List (BitVec 8)}
    (g1 : c1.status = .Running) (g2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (hpb : PbOk b.pl b.kp pb) (l1 : stk1.length = 144) (l2 : stk2.length = 144)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 (A b.pl 0xed84 0) r01 b.sp ps1 m1 v1)
      (mkS c2 (A b.pl 0xed84 0) r02 b.sp ps2 m2 v2) := by
  have hn : b.n < 2 ^ 64 := T.ok1.nlt
  obtain ⟨kAres, kNo⟩ := body T hN hlr1 hlr2 fin
  have efp : b.sp + 18446744073709551472#64 = b.fp := by
    simp only [Pm.fp, hN]; bv_omega
  have hal : (b.sp &&& 0b1111#64) = 0#64 := by
    have : b.sp = b.fp + BitVec.ofNat 64 144 := by simp only [Pm.fp, hN]; bv_omega
    rw [al16_iff, this, BitVec.toNat_add]
    have := (al16_iff b.fp).mp T.al
    simp only [BitVec.toNat_ofNat]; omega
  have z0 : b.fp + BitVec.ofNat 64 0 = b.fp := BitVec.add_zero _
  refine go T code 0 (ex_hint _)
    (ex_hint _)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have P1 := M1.storePair 0 (by omega) (r01 29#5) (r01 30#5)
  have P2 := M2.storePair 0 (by omega) (r02 29#5) (r02 30#5)
  rw [z0] at P1 P2
  refine go T code 1 (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 18446744073709551472#64
      hal (by rw [efp]; exact P1.1) (by rw [efp]; exact P1.2.1))
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 18446744073709551472#64 hal
      (by rw [efp]; exact P2.1) (by rw [efp]; exact P2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, efp] at C1 C2 ⊢
  have M1 := P1.2.2
  have M2 := P2.2.2
  have S1a := slots2 stk1 0 (r01 29#5) (r01 30#5) (by omega)
  have S2a := slots2 stk2 0 (r02 29#5) (r02 30#5) (by omega)
  dsimp only at S1a S2a
  generalize splice (splice stk1 0 (unpack64 (r01 29#5))) (0 + 8) (unpack64 (r01 30#5)) = k1
    at M1 S1a
  generalize splice (splice stk2 0 (unpack64 (r02 29#5))) (0 + 8) (unpack64 (r02 30#5)) = k2
    at M2 S2a
  generalize Memory.write64 (Memory.write64 m1 b.fp (r01 29#5)) (b.fp + 8#64) (r01 30#5) = n1
    at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 m2 b.fp (r02 29#5)) (b.fp + 8#64) (r02 30#5) = n2
    at M2 C2 ⊢
  refine go T code 2 (ex_mov 7#5 1#5 (by decide) (by decide))
    (ex_mov 7#5 1#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a11, a21]
  refine go T code 3 (ex_orr_imm_xzr 1#5 (by decide) 68719476704#64)
    (ex_orr_imm_xzr 1#5 (by decide) 68719476704#64)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 4 (ex_add_gpr_sp 29#5 (by decide) 0#12)
    (ex_add_gpr_sp 29#5 (by decide) 0#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have Q1 := M1.storePair 16 (by have := S1a.1; omega) (r01 19#5) (r01 20#5)
  have Q2 := M2.storePair 16 (by have := S2a.1; omega) (r02 19#5) (r02 20#5)
  refine go T code 5 (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 16#64 T.al (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 16#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1b := slots2 k1 16 (r01 19#5) (r01 20#5) (by have := S1a.1; omega)
  have S2b := slots2 k2 16 (r02 19#5) (r02 20#5) (by have := S2a.1; omega)
  dsimp only at S1b S2b
  generalize splice (splice k1 16 (unpack64 (r01 19#5))) (16 + 8) (unpack64 (r01 20#5)) = k1b
    at M1 S1b
  generalize splice (splice k2 16 (unpack64 (r02 19#5))) (16 + 8) (unpack64 (r02 20#5)) = k2b
    at M2 S2b
  generalize Memory.write64 (Memory.write64 n1 (b.fp + BitVec.ofNat 64 16) (r01 19#5))
    (b.fp + BitVec.ofNat 64 16 + 8#64) (r01 20#5) = n1b at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2 (b.fp + BitVec.ofNat 64 16) (r02 19#5))
    (b.fp + BitVec.ofNat 64 16 + 8#64) (r02 20#5) = n2b at M2 C2 ⊢
  have Q1 := M1.storePair 32 (by have := S1a.1; have := S1b.1; omega) (r01 21#5) (r01 22#5)
  have Q2 := M2.storePair 32 (by have := S2a.1; have := S2b.1; omega) (r02 21#5) (r02 22#5)
  refine go T code 6 (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 32#64 T.al (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 32#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1c := slots2 k1b 32 (r01 21#5) (r01 22#5) (by have := S1a.1; have := S1b.1; omega)
  have S2c := slots2 k2b 32 (r02 21#5) (r02 22#5) (by have := S2a.1; have := S2b.1; omega)
  dsimp only at S1c S2c
  generalize splice (splice k1b 32 (unpack64 (r01 21#5))) (32 + 8) (unpack64 (r01 22#5)) = k1c
    at M1 S1c
  generalize splice (splice k2b 32 (unpack64 (r02 21#5))) (32 + 8) (unpack64 (r02 22#5)) = k2c
    at M2 S2c
  generalize Memory.write64 (Memory.write64 n1b (b.fp + BitVec.ofNat 64 32) (r01 21#5))
    (b.fp + BitVec.ofNat 64 32 + 8#64) (r01 22#5) = n1c at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2b (b.fp + BitVec.ofNat 64 32) (r02 21#5))
    (b.fp + BitVec.ofNat 64 32 + 8#64) (r02 22#5) = n2c at M2 C2 ⊢
  have L1 : k1c.length = 144 := by have := S1a.1; have := S1b.1; have := S1c.1; omega
  have L2 : k2c.length = 144 := by have := S2a.1; have := S2b.1; have := S2c.1; omega
  have Q1 := M1.storePair 80 (by omega) (r01 27#5) (r01 28#5)
  have Q2 := M2.storePair 80 (by omega) (r02 27#5) (r02 28#5)
  refine go T code 7 (ex_stp64_sp 27#5 28#5 (by decide) (by decide) 80#64 T.al (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 27#5 28#5 (by decide) (by decide) 80#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1d := slots2 k1c 80 (r01 27#5) (r01 28#5) (by omega)
  have S2d := slots2 k2c 80 (r02 27#5) (r02 28#5) (by omega)
  dsimp only at S1d S2d
  generalize splice (splice k1c 80 (unpack64 (r01 27#5))) (80 + 8) (unpack64 (r01 28#5)) = k1d
    at M1 S1d
  generalize splice (splice k2c 80 (unpack64 (r02 27#5))) (80 + 8) (unpack64 (r02 28#5)) = k2d
    at M2 S2d
  generalize Memory.write64 (Memory.write64 n1c (b.fp + BitVec.ofNat 64 80) (r01 27#5))
    (b.fp + BitVec.ofNat 64 80 + 8#64) (r01 28#5) = n1d at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2c (b.fp + BitVec.ofNat 64 80) (r02 27#5))
    (b.fp + BitVec.ofNat 64 80 + 8#64) (r02 28#5) = n2d at M2 C2 ⊢
  have SA : ∀ (k kb kc kd : List (BitVec 8)) (r : BitVec 5 → BitVec 64),
      (k.length = 144 ∧ Slot k 0 (r 29#5) ∧ Slot k (0 + 8) (r 30#5)) →
      (kb.length = k.length ∧ Slot kb 16 (r 19#5) ∧ Slot kb (16 + 8) (r 20#5) ∧
        ∀ o u, o + 8 ≤ 16 ∨ 16 + 16 ≤ o → Slot k o u → Slot kb o u) →
      (kc.length = kb.length ∧ Slot kc 32 (r 21#5) ∧ Slot kc (32 + 8) (r 22#5) ∧
        ∀ o u, o + 8 ≤ 32 ∨ 32 + 16 ≤ o → Slot kb o u → Slot kc o u) →
      (kd.length = kc.length ∧ Slot kd 80 (r 27#5) ∧ Slot kd (80 + 8) (r 28#5) ∧
        ∀ o u, o + 8 ≤ 80 ∨ 80 + 16 ≤ o → Slot kc o u → Slot kd o u) → SavedA 144 kd r := by
    intro k kb kc kd r ⟨la, a0, a8⟩ ⟨lb, b0, b8, kkb⟩ ⟨lc, c0, c8, kkc⟩ ⟨ld, d0, d8, kkd⟩
    exact ⟨by omega, kkd _ _ (by omega) (kkc _ _ (by omega) (kkb _ _ (by omega) a0)),
      kkd _ _ (by omega) (kkc _ _ (by omega) (kkb _ _ (by omega) a8)),
      kkd _ _ (by omega) (kkc _ _ (by omega) b0), kkd _ _ (by omega) (kkc _ _ (by omega) b8),
      kkd _ _ (by omega) c0, kkd _ _ (by omega) c8, d0, d8⟩
  have SB1 : SavedA 144 k1d r01 := SA k1 k1b k1c k1d r01
    ⟨by rw [S1a.1]; omega, S1a.2.1, S1a.2.2.1⟩ S1b S1c S1d
  have SB2 : SavedA 144 k2d r02 := SA k2 k2b k2c k2d r02
    ⟨by rw [S2a.1]; omega, S2a.2.1, S2a.2.2.1⟩ S2b S2c S2d
  clear S1a S1b S1c S1d S2a S2b S2c S2d
  refine go T code 8 (ex_mov 27#5 0#5 (by decide) (by decide))
    (ex_mov 27#5 0#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a10, a20]
  have E1 := M1.encPtr hpb
  have E2 := M2.encPtr hpb
  have K1 := M1.keyPtr hpb
  have K2 := M2.keyPtr hpb
  have e84 : b.c + 384#64 + 8#64 = b.c + 392#64 := by bv_omega
  refine go T code 9 (ex_ldp64_gpr 20#5 21#5 0#5 (by decide) (by decide) (by decide) 384#64
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a10]; exact E1.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a10, e84]; exact K1.1))
    (ex_ldp64_gpr 20#5 21#5 0#5 (by decide) (by decide) (by decide) 384#64
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a20]; exact E2.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a20, e84]; exact K2.1))
    (by simp [leakedValues, evalAddrMode, a10, a20]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a10, a20, e84, E1.2, E2.2, K1.2,
    K2.2]
  have LA1 := M1.pubR64 56 8 (by omega)
  have LA2 := M2.pubR64 56 8 (by omega)
  have V1 : n1d.read64 (b.c + 56#64) = BitVec.ofNat 64 (uAt 8 pb 8) := by
    rw [← LA1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have V2 : n2d.read64 (b.c + 56#64) = BitVec.ofNat 64 (uAt 8 pb 8) := by
    rw [← LA2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine go T code 10 (ex_ldr64_gpr 0#5 0#5 (by decide) (by decide) 56#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a10]; exact LA1.1))
    (ex_ldr64_gpr 0#5 0#5 (by decide) (by decide) 56#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a20]; exact LA2.1))
    (by simp [leakedValues, evalAddrMode, a10, a20]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a10, a20, V1, V2]
  generalize BitVec.ofNat 64 (uAt 8 pb 8) = Ln
  refine go T code 11 (ex_adds 0#5 0#5 3#5 (by decide) (by decide) (by decide))
    (ex_adds 0#5 0#5 3#5 (by decide) (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a13, a23]
  refine go T code 12 (ex_ccmp 0#5 1#5 (by decide) (by decide) 2#4 .CC)
    (ex_ccmp 0#5 1#5 (by decide) (by decide) 2#4 .CC)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  refine go T code 13 (ex_bcond .HI 932#64) (ex_bcond .HI 932#64) (by simp [leakedValues]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  have chk := @len_check Ln (wv b.n) 68719476704#64
  generalize (if ConditionHolds .CC (AddWithCarry64 Ln (wv b.n) false).2 = true then
      (AddWithCarry64 (AddWithCarry64 Ln (wv b.n) false).1 (~~~68719476704#64) true).2
    else PState.ofBits4 2#4) = fl at chk ⊢
  generalize (AddWithCarry64 Ln (wv b.n) false).1 = sum0
  by_cases hhi : ConditionHolds .HI fl = true
  · rw [if_pos hhi, br _ _ 13 246 932#64 (by decide)]
    refine go T code 246 (ex_movn32 0#5 (by decide))
      (ex_movn32 0#5 (by decide))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 247 (ex_b 18446744073709550748#64)
      (ex_b 18446744073709550748#64)
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [br _ _ (246 + 1) 30 18446744073709550748#64 (by decide)]
    refine epiB T hN hlr1 hlr2 fin g1 g2 C1 C2 (by simp) ?_ ?_ hpb (hN ▸ SB1) (hN ▸ SB2) M1 M2
    · simp
    · simp
  rw [if_neg hhi, A4]
  have small : b.n ≤ 2 ^ 36 := by
    have := chk hhi
    rw [wv_toNat hn, show (68719476704#64).toNat = 68719476704 from rfl] at this
    omega
  have L1 : k1d.length = 144 := SB1.len
  have L2 : k2d.length = 144 := SB2.len
  have Q1 := M1.storePair 48 (by omega) (r01 23#5) (r01 24#5)
  have Q2 := M2.storePair 48 (by omega) (r02 23#5) (r02 24#5)
  refine go T code 14 (ex_stp64_sp 23#5 24#5 (by decide) (by decide) 48#64 T.al (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 23#5 24#5 (by decide) (by decide) 48#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1e := slots2 k1d 48 (r01 23#5) (r01 24#5) (by omega)
  have S2e := slots2 k2d 48 (r02 23#5) (r02 24#5) (by omega)
  dsimp only at S1e S2e
  generalize splice (splice k1d 48 (unpack64 (r01 23#5))) (48 + 8) (unpack64 (r01 24#5)) = k1e
    at M1 S1e
  generalize splice (splice k2d 48 (unpack64 (r02 23#5))) (48 + 8) (unpack64 (r02 24#5)) = k2e
    at M2 S2e
  generalize Memory.write64 (Memory.write64 n1d (b.fp + BitVec.ofNat 64 48) (r01 23#5))
    (b.fp + BitVec.ofNat 64 48 + 8#64) (r01 24#5) = n1e at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2d (b.fp + BitVec.ofNat 64 48) (r02 23#5))
    (b.fp + BitVec.ofNat 64 48 + 8#64) (r02 24#5) = n2e at M2 C2 ⊢
  refine go T code 15 (ex_mov 23#5 3#5 (by decide) (by decide))
    (ex_mov 23#5 3#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a13, a23]
  have Q1 := M1.storePair 64 (by have := S1e.1; omega) (r01 25#5) (r01 26#5)
  have Q2 := M2.storePair 64 (by have := S2e.1; omega) (r02 25#5) (r02 26#5)
  refine go T code 16 (ex_stp64_sp 25#5 26#5 (by decide) (by decide) 64#64 T.al (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 25#5 26#5 (by decide) (by decide) 64#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1f := slots2 k1e 64 (r01 25#5) (r01 26#5) (by have := S1e.1; omega)
  have S2f := slots2 k2e 64 (r02 25#5) (r02 26#5) (by have := S2e.1; omega)
  dsimp only at S1f S2f
  generalize splice (splice k1e 64 (unpack64 (r01 25#5))) (64 + 8) (unpack64 (r01 26#5)) = k1f
    at M1 S1f
  generalize splice (splice k2e 64 (unpack64 (r02 25#5))) (64 + 8) (unpack64 (r02 26#5)) = k2f
    at M2 S2f
  generalize Memory.write64 (Memory.write64 n1e (b.fp + BitVec.ofNat 64 64) (r01 25#5))
    (b.fp + BitVec.ofNat 64 64 + 8#64) (r01 26#5) = n1f at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2e (b.fp + BitVec.ofNat 64 64) (r02 25#5))
    (b.fp + BitVec.ofNat 64 64 + 8#64) (r02 26#5) = n2f at M2 C2 ⊢
  have SV : ∀ (k e f : List (BitVec 8)) (r : BitVec 5 → BitVec 64), SavedA 144 k r →
      (e.length = k.length ∧ Slot e 48 (r 23#5) ∧ Slot e (48 + 8) (r 24#5) ∧
        ∀ o u, o + 8 ≤ 48 ∨ 48 + 16 ≤ o → Slot k o u → Slot e o u) →
      (f.length = e.length ∧ Slot f 64 (r 25#5) ∧ Slot f (64 + 8) (r 26#5) ∧
        ∀ o u, o + 8 ≤ 64 ∨ 64 + 16 ≤ o → Slot e o u → Slot f o u) → SavedN b.N f r := by
    intro k e f r h ⟨le, a, b', ke⟩ ⟨lf, c, d, kf⟩
    have k2 : ∀ o u, o + 8 ≤ 48 ∨ 80 ≤ o → Slot k o u → Slot f o u :=
      fun o u h1 s => kf _ _ (by omega) (ke _ _ (by omega) s)
    rw [hN]
    exact ⟨⟨by have := h.len; omega, k2 _ _ (by omega) h.s29, k2 _ _ (by omega) h.s30,
      k2 _ _ (by omega) h.s19, k2 _ _ (by omega) h.s20, k2 _ _ (by omega) h.s21,
      k2 _ _ (by omega) h.s22, k2 _ _ (by omega) h.s27, k2 _ _ (by omega) h.s28⟩,
      kf _ _ (by omega) a, kf _ _ (by omega) b', c, d⟩
  have S1 := SV k1d k1e k1f r01 SB1 S1e S1f
  have S2 := SV k2d k2e k2f r02 SB2 S2e S2f
  refine go T code 17 (ex_mov 26#5 2#5 (by decide) (by decide))
    (ex_mov 26#5 2#5 (by decide) (by decide))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a12, a22]
  have A1 := M1.pubR32 380 36 (by omega)
  have A2 := M2.pubR32 380 36 (by omega)
  have ha := hpb.ares
  generalize hae : uAt 4 pb 36 = a at A1 A2 ha
  refine go T code 18 (ex_ldrw 1#5 27#5 (by decide) (by decide) 380#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact A1.1))
    (ex_ldrw 1#5 27#5 (by decide) (by decide) 380#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact A2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, A1.2, A2.2,
    zext32_ofNat (show a < 2 ^ 32 by omega)]
  have W1 := M1.pubW64 56 8 (by omega)
  have W2 := M2.pubW64 56 8 (by omega)
  refine go T code 19 (ex_str64_gpr 0#5 27#5 (by decide) (by decide) 56#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact W1.1))
    (ex_str64_gpr 0#5 27#5 (by decide) (by decide) 56#64 (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem] at C1 C2 ⊢
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  refine go T code 20 (ex_cbz32 1#5 (by decide) 100#64) (ex_cbz32 1#5 (by decide) 100#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  have z : ∀ p : BitVec 64, p = p + wv 0 := fun p => (BitVec.add_zero p).symm
  have R : ∀ (r t : BitVec 5 → BitVec 64), t 27#5 = b.c →
      t 20#5 = lib.fnAddr b.pl "aes_v8_encrypt" → t 21#5 = b.kp → t 23#5 = wv b.n →
      t 7#5 = b.inp → t 26#5 = b.out → RE b 0 b.n t := fun _ t h1 h2 h3 h4 h5 h6 =>
    ⟨h1, h2, h3, h4, h5.trans (z _), h6.trans (z _), by omega, small⟩
  have hpb' := hpb.len64 sum0
  by_cases ha0 : (wv a).truncate 32 = 0#32
  · rw [if_pos ha0, br _ _ 20 45 100#64 (by decide)]
    refine kNo _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 ⟨R r01 _ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
      ⟨R r02 _ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩ trivial trivial hpb' S1 S2 (W1.2 _) (W2.2 _)
    all_goals simp [a13, a23]
  · rw [if_neg ha0, A4]
    refine kAres _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 ⟨R r01 _ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
      ⟨R r02 _ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩ trivial trivial hpb' S1 S2 (W1.2 _) (W2.2 _)
    all_goals simp [a13, a23]

theorem decrypt_proof :
    ctPublicCallOk "CRYPTO_gcm128_decrypt" 4 (gcmCryptPre false 144) gcmCryptPub
      (gcmCryptPost 144) := by
  refine publicCallOk_intro 0xed84 (by unfold lib opensslDebianAesGcmCtLib; decide +kernel)
    (by decide +kernel) fun pl ex hE => ?_
  refine crypt_top hE (N := 144) (by decide) (fun h => by simp at h) (by decide) (by decide)
    (by decide) ?_
  intro stop₁ stop₂ b s1 s2 c1 c2 pb stk1 stk2 _ _ hN T g1 g2 C1 C2 pc1 pc2 sp1 sp2 hlr a10 a20
    a11 a21 a12 a22 a13 a23 _ hpb l1 l2 M1 M2 _ _ fin
  have e1 : c1 = mkS c1 (A b.pl 0xed84 0) c1.regs.regs b.sp c1.pstate c1.mem c1.vregs.regs := by
    conv_lhs => rw [← mkS_self c1]
    rw [pc1, sp1, show b.pl = pl by assumption]
    rfl
  have e2 : c2 = mkS c2 (A b.pl 0xed84 0) c2.regs.regs b.sp c2.pstate c2.mem c2.vregs.regs := by
    conv_lhs => rw [← mkS_self c2]
    rw [pc2, sp2, show b.pl = pl by assumption]
    rfl
  have := entry (r01 := c1.regs.regs) (r02 := c2.regs.regs) (lr := c1.regs.regs 30#5)
    T hN rfl hlr.symm fin a10 a20 a11 a21 a12 a22 a13 a23 (c1 := c1) (c2 := c2)
    (ps1 := c1.pstate) (ps2 := c2.pstate) (v1 := c1.vregs.regs) (v2 := c2.vregs.regs) g1 g2 C1
    C2 hpb l1 l2 M1 M2
  rwa [← e1, ← e2] at this

end AesGcmCtGcm.Dec
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_gcm128_decrypt" 4 (gcmCryptPre false 144) gcmCryptPub
      (gcmCryptPost 144) :=
  AesGcmCtGcm.Dec.decrypt_proof
