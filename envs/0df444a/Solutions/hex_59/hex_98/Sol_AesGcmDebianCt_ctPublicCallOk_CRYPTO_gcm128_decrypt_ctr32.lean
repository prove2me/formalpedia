-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_decrypt_ctr32
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T02:14:47.796719+00:00
-- url     : https://prove2.me/submissions/12ddad27-c4a0-4a41-a0e9-8d94477a1841

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_35.hex_56.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_gmult_v8
import Theorems.hex_35.hex_ed.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_ghash_v8
import Theorems.hex_7c.hex_c2.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_encrypt
import Theorems.hex_45.hex_f0.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_ctr32_encrypt_blocks
import Theorems.hex_62.hex_c1.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_ctr32_encrypt_blocks_unroll12_eor3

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

theorem pure_sepConj_eq (φ : Prop) (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  ext h; rw [pure_sepConj_holds]; exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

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

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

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

theorem cut3 (a : BitVec 64) (bs : List (BitVec 8)) (k len : Nat) (h : k + len ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take k) ∗ ((a + BitVec.ofNat 64 k) ↦ₛ (bs.drop k).take len) ∗
      ((a + BitVec.ofNat 64 (k + len)) ↦ₛ bs.drop (k + len)) := by
  rw [pointsToBytes_split a bs k (by omega),
    pointsToBytes_split _ (bs.drop k) len (by simp; omega), List.drop_drop, add_add_ofNat]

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
/-! # The call of the counter-mode routine on two runs -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- A segment of the buffers, as the callee's `ioPre`, and back from its `ioPost`. -/
theorem io_seg {b : Pm} {s : Sc} (ok : Ok b s) {y : List (BitVec 8)} (hy : y.length = b.n)
    (off L : Nat) (hL : off + L ≤ b.n) :
    ∃ (xs os : List (BitVec 8)) (R : SepProp), xs.length = L ∧ os.length = L ∧
      ioPost b.io b.inp b.out s.x y =
        ioPre b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs os ∗ R ∧
      ∀ y' : List (BitVec 8), y'.length = L →
        ioPost b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs y' ∗ R =
          ioPost b.io b.inp b.out s.x (splice y off y') := by
  have hx := ok.xl
  have hp := ok.place
  unfold io_place at hp
  cases h : b.io with
  | none =>
    have e : b.inp = b.out := hp h
    refine ⟨(y.drop off).take L, (y.drop off).take L,
      (b.inp ↦ₛ y.take off) ∗ ((b.inp + BitVec.ofNat 64 (off + L)) ↦ₛ y.drop (off + L)),
      sl_len _ _ _ (by omega), sl_len _ _ _ (by omega), ?_, fun y' hy' => ?_⟩
    · simp only [ioPost, ioPre, ← e]
      rw [cut3 b.inp y off L (by omega),
        pure_sepConj_eq True trivial]
      ac_rfl
    · simp only [ioPost]
      rw [join3 b.inp y y' off L (by omega) hy']
      ac_rfl
  | some ro =>
    refine ⟨(s.x.drop off).take L, (y.drop off).take L,
      bytesIn ro b.inp (s.x.take off) ∗
        bytesIn ro (b.inp + BitVec.ofNat 64 (off + L)) (s.x.drop (off + L)) ∗
        (b.out ↦ₛ y.take off) ∗ ((b.out + BitVec.ofNat 64 (off + L)) ↦ₛ y.drop (off + L)),
      sl_len _ _ _ (by omega), sl_len _ _ _ (by omega), ?_, fun y' hy' => ?_⟩
    · simp only [ioPost, ioPre]
      rw [cut3 b.out y off L (by omega), bytesIn_cut3 ro b.inp s.x off L (by omega)]
      ac_rfl
    · simp only [ioPost]
      rw [join3 b.out y y' off L (by omega) hy', bytesIn_cut3 ro b.inp s.x off L (by omega)]
      ac_rfl

/-- The low part of the callee frame region, beside a frame of `fr` bytes. -/
theorem region_split (sp : BitVec 64) (lo fr : Nat) (h : lo + fr = 192) :
    ∃ R : SepProp, (memRegion (sp - 304#64) 192 ⊢ memRegion (sp - 112#64 - BitVec.ofNat 64 fr) fr ∗ R) ∧
      (memRegion (sp - 112#64 - BitVec.ofNat 64 fr) fr ∗ R ⊢ memRegion (sp - 304#64) 192) := by
  have e : sp - 112#64 - BitVec.ofNat 64 fr = sp - 304#64 + BitVec.ofNat 64 lo := by
    have : BitVec.ofNat 64 fr = 192#64 - BitVec.ofNat 64 lo := by
      rw [show (192#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl, ofNat_sub' (by omega)]
      congr 1; omega
    rw [this]
    generalize BitVec.ofNat 64 lo = z
    bv_omega
  refine ⟨memRegion (sp - 304#64) lo, ?_, ?_⟩
  · intro hp hh
    rw [e]
    have := memRegion_split (sp - 304#64) lo fr (by omega) hp (by rwa [h])
    rwa [sepConj_comm] at this
  · intro hp hh
    rw [e, sepConj_comm] at hh
    have := memRegion_merge (sp - 304#64) _ lo fr rfl (by omega) (by omega) hp hh
    rwa [h] at this

section
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop} {c1 c2 : State} {ret : BitVec 64}
  {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
  {v1 v2 : BitVec 5 → BitVec 128} {pb stk1 stk2 : List (BitVec 8)}

theorem call_ctr_gen (T : Two b s1 s2 stop₁ stop₂) {name : String} {fr lo : Nat}
    (hfr : lo + fr = 192) (hfr0 : 0 < fr)
    (h : ctPublicCallOk name 5 (ctr32Pre fr) ctr32Pub (ctr32Post fr))
    (hfp : b.fp = b.sp - 112#64)
    (G1 G2 : SepProp) (F1 : s1.F = memRegion (b.sp - 304#64) 192 ∗ G1)
    (F2 : s2.F = memRegion (b.sp - 304#64) 192 ∗ G2)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (lr1 : r1 30#5 = ret) (lr2 : r2 30#5 = ret)
    (off blocks : Nat) (hb : 1 ≤ blocks) (hL : off + 16 * blocks ≤ b.n)
    (h36 : 16 * blocks ≤ 2 ^ 36)
    (a10 : r1 0#5 = b.inp + BitVec.ofNat 64 off) (a20 : r2 0#5 = b.inp + BitVec.ofNat 64 off)
    (a11 : r1 1#5 = b.out + BitVec.ofNat 64 off) (a21 : r2 1#5 = b.out + BitVec.ofNat 64 off)
    (a12 : r1 2#5 = BitVec.ofNat 64 blocks) (a22 : r2 2#5 = BitVec.ofNat 64 blocks)
    (a13 : r1 3#5 = b.kp) (a23 : r2 3#5 = b.kp)
    (a14 : r1 4#5 = b.c) (a24 : r2 4#5 = b.c)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2)
    (k : After b s1 s2 stop₁ stop₂ ret r1 r2 pb stk1 stk2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂
      (mkS c1 (lib.fnAddr b.pl name) r1 b.fp ps1 m1 v1)
      (mkS c2 (lib.fnAddr b.pl name) r2 b.fp ps2 m2 v2) := by
  obtain ⟨cb1, y1, hc1, hp1, hy1, h1⟩ := M1
  obtain ⟨cb2, y2, hc2, hp2, hy2, h2⟩ := M2
  obtain ⟨xs1, os1, I1, hxs1, hos1, i1, j1⟩ := io_seg T.ok1 hy1 off (16 * blocks) hL
  obtain ⟨xs2, os2, I2, hxs2, hos2, i2, j2⟩ := io_seg T.ok2 hy2 off (16 * blocks) hL
  obtain ⟨R, split, merge⟩ := region_split b.sp lo fr hfr
  have n2 : (BitVec.ofNat 64 blocks).toNat = blocks := by
    rw [BitVec.toNat_ofNat]; omega
  have ivs : ∀ cb : List (BitVec 8), cb.length = 448 →
      (b.c ↦ₛ cb) = (b.c ↦ₛ cb.take 16) ∗ ((b.c + 16#64) ↦ₛ cb.drop 16) := fun cb hc =>
    pointsToBytes_split b.c cb 16 (by omega)
  have pre : ∀ (c : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (ks xs os ivb : List (BitVec 8)) (F : SepProp),
      r 0#5 = b.inp + BitVec.ofNat 64 off → r 1#5 = b.out + BitVec.ofNat 64 off →
      r 2#5 = BitVec.ofNat 64 blocks → r 3#5 = b.kp → r 4#5 = b.c → KsOk ks →
      xs.length = 16 * blocks → os.length = 16 * blocks → ivb.length = 16 →
      (m ⊨ ioPre b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs os ∗
        bytesIn b.roK b.kp ks ∗ (b.c ↦ₛ ivb) ∗ memRegion (b.fp - BitVec.ofNat 64 fr) fr ∗
        lib.dataInit b.pl ∗ F) →
      m ⊨ ctr32Pre fr b.pl (b.io, b.roK, false, ks, xs, os, ivb)
        (mkS c (lib.fnAddr b.pl name) r b.fp ps m v) ∗ lib.dataInit b.pl ∗ F := by
    intro c r ps m v ks xs os ivb F h0 h1 h2 h3 h4 hk lx lo' lv hm
    unfold ctr32Pre; dsimp only
    simp only [
      show (mkS c (lib.fnAddr b.pl name) r b.fp ps m v).readReg64 .x0 = r 0#5 from rfl,
      show (mkS c (lib.fnAddr b.pl name) r b.fp ps m v).readReg64 .x1 = r 1#5 from rfl,
      show (mkS c (lib.fnAddr b.pl name) r b.fp ps m v).readReg64 .x2 = r 2#5 from rfl,
      show (mkS c (lib.fnAddr b.pl name) r b.fp ps m v).readReg64 .x3 = r 3#5 from rfl,
      show (mkS c (lib.fnAddr b.pl name) r b.fp ps m v).readReg64 .x4 = r 4#5 from rfl,
      h0, h1, h2, h3, h4, sepConj_assoc, stackFrame, mkS_sp]
    rw [sat_pure_sep]
    refine ⟨⟨hk, by omega, by omega, by omega, by omega, lv⟩, ?_⟩
    simp only [bytesIn_false]
    exact Satisfies.of_eq hm (by ac_rfl)
  have prep : ∀ (m : Memory) (cb stk ks xs os : List (BitVec 8)) (I G : SepProp),
      cb.length = 448 →
      (m ⊨ (b.c ↦ₛ cb) ∗ (b.fp ↦ₛ stk) ∗
        (ioPre b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs os ∗ I) ∗
        bytesIn b.roK b.kp ks ∗ lib.dataInit b.pl ∗ memRegion (b.sp - 304#64) 192 ∗ G) →
      m ⊨ ioPre b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs os ∗
        bytesIn b.roK b.kp ks ∗ (b.c ↦ₛ cb.take 16) ∗
        memRegion (b.fp - BitVec.ofNat 64 fr) fr ∗ lib.dataInit b.pl ∗
        (R ∗ ((b.c + 16#64) ↦ₛ cb.drop 16) ∗ (b.fp ↦ₛ stk) ∗ I ∗ G) := by
    intro m cb stk ks xs os I G hc hm
    rw [ivs cb hc] at hm
    have hm' : m ⊨ memRegion (b.sp - 304#64) 192 ∗ ((b.c ↦ₛ cb.take 16) ∗
        ((b.c + 16#64) ↦ₛ cb.drop 16) ∗ (b.fp ↦ₛ stk) ∗
        ioPre b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs os ∗ I ∗
        bytesIn b.roK b.kp ks ∗ lib.dataInit b.pl ∗ G) := Satisfies.of_eq hm (by ac_rfl)
    have := sat_sep_mono hm' split
    rw [← hfp] at this
    exact Satisfies.of_eq this (by ac_rfl)
  rw [F1, i1] at h1
  rw [F2, i2] at h2
  refine call_gen T h run1 run2 C1 C2 lr1 lr2
    (b.io, b.roK, false, s1.ks, xs1, os1, cb1.take 16)
    (b.io, b.roK, false, s2.ks, xs2, os2, cb2.take 16)
    (R ∗ ((b.c + 16#64) ↦ₛ cb1.drop 16) ∗ (b.fp ↦ₛ stk1) ∗ I1 ∗ G1)
    (R ∗ ((b.c + 16#64) ↦ₛ cb2.drop 16) ∗ (b.fp ↦ₛ stk2) ∗ I2 ∗ G2)
    ⟨rfl, rfl, rfl, T.ok1.rounds.trans T.ok2.rounds.symm⟩
    (argsEq_n (by omega) fun k hk hlt => ?_)
    (pre _ _ _ _ _ _ _ _ _ _ a10 a11 a12 a13 a14 T.ok1.ks hxs1 hos1 (by simp; omega)
      (prep _ _ _ _ _ _ _ _ hc1 h1))
    (pre _ _ _ _ _ _ _ _ _ _ a20 a21 a22 a23 a24 T.ok2.ks hxs2 hos2 (by simp; omega)
      (prep _ _ _ _ _ _ _ _ hc2 h2)) ?_
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a10.trans a20.symm
    · exact a11.trans a21.symm
    · exact a12.trans a22.symm
    · exact a13.trans a23.symm
    · exact a14.trans a24.symm
    · exact absurd hlt (by decide)
  intro d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1' G2' K1 K2 hpost
  simp only [ctr32Post, ctr32Ret, Returns,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x0 = r 0#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x1 = r 1#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x3 = r 3#5 from
      fun _ _ _ _ _ _ => rfl,
    show ∀ (c : State) m r ps mm v, (mkS c m r b.fp ps mm v).readReg64 .x4 = r 4#5 from
      fun _ _ _ _ _ _ => rfl, a10, a11, a13, a14, a20, a21, a23, a24, bytesIn_false, mkS_mem,
    stackFrame, mkS_sp] at hpost
  obtain ⟨⟨u1, hu1, Q1⟩, ⟨u2, hu2, Q2⟩⟩ := hpost
  have post : ∀ (m : Memory) (cb stk ks xs u y : List (BitVec 8)) (I G : SepProp) (sc : Sc),
      cb.length = 448 → u.length = 16 * blocks →
      (∀ y' : List (BitVec 8), y'.length = 16 * blocks →
        ioPost b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs y' ∗ I =
          ioPost b.io b.inp b.out sc.x (splice y off y')) →
      (m ⊨ (ioPost b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs u ∗
        bytesIn b.roK b.kp ks ∗ (b.c ↦ₛ cb.take 16) ∗
        memRegion (b.fp - BitVec.ofNat 64 fr) fr) ∗ lib.dataInit b.pl ∗
        (R ∗ ((b.c + 16#64) ↦ₛ cb.drop 16) ∗ (b.fp ↦ₛ stk) ∗ I ∗ G)) →
      m ⊨ (b.c ↦ₛ cb) ∗ (b.fp ↦ₛ stk) ∗ ioPost b.io b.inp b.out sc.x (splice y off u) ∗
        bytesIn b.roK b.kp ks ∗ lib.dataInit b.pl ∗ memRegion (b.sp - 304#64) 192 ∗ G := by
    intro m cb stk ks xs u y I G sc hc hu j hm
    rw [← j u hu, ivs cb hc]
    rw [hfp] at hm
    have hm' : m ⊨ (memRegion (b.sp - 112#64 - BitVec.ofNat 64 fr) fr ∗ R) ∗
        (ioPost b.io (b.inp + BitVec.ofNat 64 off) (b.out + BitVec.ofNat 64 off) xs u ∗
        bytesIn b.roK b.kp ks ∗ (b.c ↦ₛ cb.take 16) ∗ lib.dataInit b.pl ∗
        ((b.c + 16#64) ↦ₛ cb.drop 16) ∗ (b.fp ↦ₛ stk) ∗ I ∗ G) := by
      rw [hfp]; exact Satisfies.of_eq hm (by ac_rfl)
    have := sat_sep_mono hm' merge
    exact Satisfies.of_eq this (by ac_rfl)
  refine k d1 d2 t1 t2 qs1 qs2 q1 q2 w1 w2 g1 g2 G1' G2' K1 K2
    ⟨cb1, splice y1 off u1, hc1, hp1, by rw [splice_length _ _ _ (by omega), hy1], ?_⟩
    ⟨cb2, splice y2 off u2, hc2, hp2, by rw [splice_length _ _ _ (by omega), hy2], ?_⟩
  · rw [F1]
    exact post _ _ _ _ _ _ _ _ _ _ hc1 (hu1.trans hxs1) j1 Q1
  · rw [F2]
    exact post _ _ _ _ _ _ _ _ _ _ hc2 (hu2.trans hxs2) j2 Q2

/-- `(*stream)(in + off, out + off, blocks, key, ivec)`, `stream` either counter-mode routine. -/
theorem call_ctr (T : Two b s1 s2 stop₁ stop₂) {stream : BitVec 64}
    (hs : stream = lib.fnAddr b.pl "aes_v8_ctr32_encrypt_blocks" ∨
      stream = lib.fnAddr b.pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")
    (hfp : b.fp = b.sp - 112#64)
    (G1 G2 : SepProp) (F1 : s1.F = memRegion (b.sp - 304#64) 192 ∗ G1)
    (F2 : s2.F = memRegion (b.sp - 304#64) 192 ∗ G2)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (lr1 : r1 30#5 = ret) (lr2 : r2 30#5 = ret)
    (off blocks : Nat) (hb : 1 ≤ blocks) (hL : off + 16 * blocks ≤ b.n)
    (h36 : 16 * blocks ≤ 2 ^ 36)
    (a10 : r1 0#5 = b.inp + BitVec.ofNat 64 off) (a20 : r2 0#5 = b.inp + BitVec.ofNat 64 off)
    (a11 : r1 1#5 = b.out + BitVec.ofNat 64 off) (a21 : r2 1#5 = b.out + BitVec.ofNat 64 off)
    (a12 : r1 2#5 = BitVec.ofNat 64 blocks) (a22 : r2 2#5 = BitVec.ofNat 64 blocks)
    (a13 : r1 3#5 = b.kp) (a23 : r2 3#5 = b.kp)
    (a14 : r1 4#5 = b.c) (a24 : r2 4#5 = b.c)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2)
    (k : After b s1 s2 stop₁ stop₂ ret r1 r2 pb stk1 stk2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 stream r1 b.fp ps1 m1 v1)
      (mkS c2 stream r2 b.fp ps2 m2 v2) := by
  rcases hs with rfl | rfl
  · exact call_ctr_gen T (fr := 16) (lo := 176) rfl (by omega)
      AesGcmDebianCt.ctPublicCallOk_aes_v8_ctr32_encrypt_blocks hfp G1 G2 F1 F2 run1 run2 C1 C2
      lr1 lr2 off blocks hb hL h36 a10 a20 a11 a21 a12 a22 a13 a23 a14 a24 M1 M2 k
  · exact call_ctr_gen T (fr := 192) (lo := 0) rfl (by omega)
      AesGcmDebianCt.ctPublicCallOk_aes_v8_ctr32_encrypt_blocks_unroll12_eor3 hfp G1 G2 F1 F2
      run1 run2 C1 C2 lr1 lr2 off blocks hb hL h36 a10 a20 a11 a21 a12 a22 a13 a23 a14 a24 M1 M2 k

end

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

theorem take_drop_flat {W : List (BitVec 32)} :
    ∀ (k : Nat) (W : List (BitVec 32)),
      (W.flatMap bytesOfWordLE).drop (4 * k) = (W.drop k).flatMap bytesOfWordLE
  | 0, W => by simp
  | k + 1, [] => by simp
  | k + 1, w :: W => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (bytesOfWordLE w).length + 4 * k by
        rw [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left, List.drop_succ_cons]
    exact take_drop_flat (W := W) k W

theorem take_flat :
    ∀ (k : Nat) (W : List (BitVec 32)),
      (W.flatMap bytesOfWordLE).take (4 * k) = (W.take k).flatMap bytesOfWordLE
  | 0, W => by simp
  | k + 1, [] => by simp
  | k + 1, w :: W => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (bytesOfWordLE w).length + 4 * k by
        rw [length_bytesOfWordLE]; omega,
      List.take_length_add_append, List.take_succ_cons, List.flatMap_cons, take_flat k W]

theorem slice_sub {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k : Nat)
    (V : List (BitVec 32)) {G : Nat} (hG : G = F + 4 * k) (hk : k + V.length ≤ W.length)
    (hV : (W.drop k).take V.length = V) : Slice G V := by
  unfold Slice at S ⊢
  have e : (AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode.drop G).take (4 * V.length) =
      (((AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length)).drop
        (4 * k)).take (4 * V.length) := by
    rw [List.drop_take, List.take_take, List.drop_drop, ← hG,
      Nat.min_eq_left (by omega)]
  rw [e, S, take_drop_flat (W := W), take_flat, hV]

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

theorem jmp (pl : Placement) (F k : Nat) (off : BitVec 64) (F' j : Nat)
    (h : BitVec.ofNat 64 (F + 4 * k) + off = BitVec.ofNat 64 (F' + 4 * j)) :
    A pl F k + off = A pl F' j := by
  unfold A
  rw [BitVec.add_assoc, h]

/-- The words `W` are the text at offset `F`, with no relocation. -/
structure Cd (F : Nat) (W : List (BitVec 32)) : Prop where
  S : Slice F W
  al : F % 4 = 0
  len : F + 4 * W.length ≤ 67272
  rel : (opensslDebianAesGcmCtText.relocs.all fun r =>
    decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true

theorem Cd.sub {F : Nat} {W : List (BitVec 32)} (C : Cd F W) (s : Nat) (V : List (BitVec 32))
    {G : Nat} (hG : G = F + 4 * s) (hs : s + V.length ≤ W.length)
    (hV : (W.drop s).take V.length = V) : Cd G V := by
  refine ⟨slice_sub C.S s V hG hs hV, by have := C.al; omega, by have := C.len; omega, ?_⟩
  refine List.all_eq_true.mpr fun r hr => ?_
  have := of_decide_eq_true (List.all_eq_true.mp C.rel r hr)
  exact decide_eq_true (by omega)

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
/-! # The two `ctr32` functions: shared state and the epilogue -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- The registers the loops carry: `k` bytes done, `rem` left; `ri`, `ro` hold the input and
output pointers. -/
structure Rg (b : Pm) (stream : BitVec 64) (ri ro : BitVec 5) (k rem : Nat)
    (r : BitVec 5 → BitVec 64) : Prop where
  c : r 19#5 = b.c
  cnt : r 20#5 = wv rem
  inp : r ri = b.inp + wv k
  out : r ro = b.out + wv k
  st : r 25#5 = stream
  kp : r 26#5 = b.kp
  sum : k + rem = b.n
  small : b.n ≤ 2 ^ 36

/-- `x21` and `x22`, one holding the input pointer and one the output pointer. -/
def IO22 (ri ro : BitVec 5) : Prop := (ri = 22#5 ∧ ro = 21#5) ∨ (ri = 21#5 ∧ ro = 22#5)

theorem Rg.congr {b : Pm} {stream : BitVec 64} {ri ro : BitVec 5} {k rem : Nat}
    {r t : BitVec 5 → BitVec 64} (hio : IO22 ri ro) (h : Rg b stream ri ro k rem r)
    (e19 : t 19#5 = r 19#5) (e20 : t 20#5 = r 20#5) (e21 : t 21#5 = r 21#5)
    (e22 : t 22#5 = r 22#5) (e25 : t 25#5 = r 25#5) (e26 : t 26#5 = r 26#5) :
    Rg b stream ri ro k rem t := by
  have ei : t ri = r ri := by rcases hio with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have eo : t ro = r ro := by rcases hio with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  exact ⟨e19.trans h.c, e20.trans h.cnt, ei.trans h.inp, eo.trans h.out, e25.trans h.st,
    e26.trans h.kp, h.sum, h.small⟩

/-- `Rg` after writes to other registers. -/
theorem Rg.kept {b : Pm} {stream : BitVec 64} {ri ro : BitVec 5} {k rem : Nat}
    {r t : BitVec 5 → BitVec 64} (hio : IO22 ri ro) (h : Rg b stream ri ro k rem r)
    (e : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j = r j) :
    Rg b stream ri ro k rem t :=
  h.congr hio (e _ (by decide) (by decide)) (e _ (by decide) (by decide))
    (e _ (by decide) (by decide)) (e _ (by decide) (by decide)) (e _ (by decide) (by decide))
    (e _ (by decide) (by decide))

/-! ## The saved registers -/

/-- The eight registers saved on every path. -/
structure SavedB (stk : List (BitVec 8)) (r0 : BitVec 5 → BitVec 64) : Prop where
  len : stk.length = 112
  s29 : Slot stk 0 (r0 29#5)
  s30 : Slot stk 8 (r0 30#5)
  s19 : Slot stk 16 (r0 19#5)
  s20 : Slot stk 24 (r0 20#5)
  s21 : Slot stk 32 (r0 21#5)
  s22 : Slot stk 40 (r0 22#5)
  s25 : Slot stk 64 (r0 25#5)
  s26 : Slot stk 72 (r0 26#5)

structure Saved (stk : List (BitVec 8)) (r0 : BitVec 5 → BitVec 64) : Prop
    extends SavedB stk r0 where
  s23 : Slot stk 48 (r0 23#5)
  s24 : Slot stk 56 (r0 24#5)
  s27 : Slot stk 80 (r0 27#5)
  s28 : Slot stk 88 (r0 28#5)

/-- A store into the two spill slots. -/
theorem Saved.spill {stk w : List (BitVec 8)} {r0 : BitVec 5 → BitVec 64} (h : Saved stk r0)
    (o : Nat) (ho : 96 ≤ o) (hl : o + w.length ≤ 112) : Saved (splice stk o w) r0 := by
  have l := h.len
  have k : ∀ off v, off + 8 ≤ 96 → Slot stk off v → Slot (splice stk o w) off v :=
    fun off v h' s => s.keep (by omega) (by omega)
  exact ⟨⟨by rw [splice_length _ _ _ (by omega), l], k _ _ (by omega) h.s29,
    k _ _ (by omega) h.s30, k _ _ (by omega) h.s19, k _ _ (by omega) h.s20,
    k _ _ (by omega) h.s21, k _ _ (by omega) h.s22, k _ _ (by omega) h.s25,
    k _ _ (by omega) h.s26⟩, k _ _ (by omega) h.s23, k _ _ (by omega) h.s24,
    k _ _ (by omega) h.s27, k _ _ (by omega) h.s28⟩

/-- Both runs are at `pc` with registers satisfying `Q`, the memory in shape and the registers saved:
they cannot be told apart. -/
abbrev Cont (b : Pm) (s1 s2 : Sc) (stop₁ stop₂ : State → Prop)
    (r01 r02 : BitVec 5 → BitVec 64) (pc : BitVec 64)
    (Q : (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ (c1 c2 : State) (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (pb stk1 stk2 : List (BitVec 8)),
    c1.status = .Running → c2.status = .Running →
    (P b.pl b.ex).CodeLoaded m1 → (P b.pl b.ex).CodeLoaded m2 →
    Q r1 → Q r2 → PbOk b.pl b.kp pb → Saved stk1 r01 → Saved stk2 r02 →
    Mem b s1 pb stk1 m1 → Mem b s2 pb stk2 m2 →
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 pc r1 b.fp ps1 m1 v1)
      (mkS c2 pc r2 b.fp ps2 m2 v2)

/-! ## The epilogue -/

def epiBW : List (BitVec 32) :=
  [0xa94153f3#32, 0xa9425bf5#32, 0xa9446bf9#32, 0xa8c77bfd#32, 0xd50323bf#32, 0xd2800001#32,
    0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800010#32, 0xd2800011#32,
    0xd65f03c0#32]

def epiAW : List (BitVec 32) := [0xa94363f7#32, 0x52800000#32, 0xa94573fb#32]

section epi
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop} {G : Nat}
  {lr : BitVec 64} {r01 r02 : BitVec 5 → BitVec 64}

theorem epiB (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 112) (C : Cd G epiBW)
    (hlr1 : r01 30#5 = lr) (hlr2 : r02 30#5 = lr) (fin : Fin b s1 s2 stop₁ stop₂ lr r01 r02)
    {c1 c2 : State} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {pb stk1 stk2 : List (BitVec 8)}
    (g1 : c1.status = .Running) (g2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (h0 : r1 0#5 = r2 0#5)
    (k1 : r1 23#5 = r01 23#5 ∧ r1 24#5 = r01 24#5 ∧ r1 27#5 = r01 27#5 ∧ r1 28#5 = r01 28#5)
    (k2 : r2 23#5 = r02 23#5 ∧ r2 24#5 = r02 24#5 ∧ r2 27#5 = r02 27#5 ∧ r2 28#5 = r02 28#5)
    (hpb : PbOk b.pl b.kp pb) (S1 : SavedB stk1 r01) (S2 : SavedB stk2 r02)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 (A b.pl G 0) r1 b.fp ps1 m1 v1)
      (mkS c2 (A b.pl G 0) r2 b.fp ps2 m2 v2) := by
  have l1 := S1.len
  have l2 := S2.len
  have A1 := M1.pair 16 _ _ (by omega) S1.s19 S1.s20
  have A2 := M2.pair 16 _ _ (by omega) S2.s19 S2.s20
  have B1 := M1.pair 32 _ _ (by omega) S1.s21 S1.s22
  have B2 := M2.pair 32 _ _ (by omega) S2.s21 S2.s22
  have C1' := M1.pair 64 _ _ (by omega) S1.s25 S1.s26
  have C2' := M2.pair 64 _ _ (by omega) S2.s25 S2.s26
  have D1 := M1.pair 0 _ _ (by omega) S1.s29 S1.s30
  have D2 := M2.pair 0 _ _ (by omega) S2.s29 S2.s30
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at D1 D2
  refine go T C 0 (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 16#64 T.al A1.1 A1.2.1)
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 16#64 T.al A2.1 A2.2.1) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4, A1.2.2.1, A1.2.2.2, A2.2.2.1, A2.2.2.2]
  refine go T C 1 (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 32#64 T.al B1.1 B1.2.1)
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 32#64 T.al B2.1 B2.2.1) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4, B1.2.2.1, B1.2.2.2, B2.2.2.1, B2.2.2.2]
  refine go T C 2 (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 64#64 T.al C1'.1 C1'.2.1)
    (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 64#64 T.al C2'.1 C2'.2.1) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4, C1'.2.2.1, C1'.2.2.2, C2'.2.2.1, C2'.2.2.2]
  refine go T C 3 (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 112#64 T.al D1.1 D1.2.1)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 112#64 T.al D2.1 D2.2.1) (by simp [leakedValues, evalAddrMode]) rfl g1 g2
    C1 C2 (fun _ _ => ?_)
  rw [A4, D1.2.2.1, D1.2.2.2, D2.2.2.1, D2.2.2.2,
    show b.fp + 112#64 = b.sp by simp only [Pm.fp, hN]; bv_omega]
  refine go T C 4 (ex_hint _) (ex_hint _) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 5 (ex_movz64 1#5 (by decide) 0#16) (ex_movz64 1#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 6 (ex_movz64 2#5 (by decide) 0#16) (ex_movz64 2#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 7 (ex_movz64 3#5 (by decide) 0#16) (ex_movz64 3#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 8 (ex_movz64 4#5 (by decide) 0#16) (ex_movz64 4#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 9 (ex_movz64 5#5 (by decide) 0#16) (ex_movz64 5#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 10 (ex_movz64 16#5 (by decide) 0#16) (ex_movz64 16#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 11 (ex_movz64 17#5 (by decide) 0#16) (ex_movz64 17#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 12 ex_ret ex_ret (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  have e1 : ∀ (r : BitVec 5 → BitVec 64) (v : BitVec 64), r 30#5 = v → r 30#5 = v := fun _ _ h => h
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, hlr1, hlr2]
  refine fin _ _ _ _ _ _ _ _ _ _ pb stk1 stk2 g1 g2 C1 C2 (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
    ?_ hpb (by rw [hN]; exact l1) (by rw [hN]; exact l2) M1 M2
  · rcases kept_cases k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [k1]
  · rcases kept_cases k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [k2]
  · simpa using h0

theorem epiA (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 112) (C : Cd G epiAW)
    (CB : Cd (G + 4 * 3) epiBW)
    (hlr1 : r01 30#5 = lr) (hlr2 : r02 30#5 = lr) (fin : Fin b s1 s2 stop₁ stop₂ lr r01 r02) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0) (fun _ => True) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 _ _ hpb S1 S2 M1 M2
  have l1 := S1.len
  have l2 := S2.len
  have A1 := M1.pair 48 _ _ (by omega) S1.s23 S1.s24
  have A2 := M2.pair 48 _ _ (by omega) S2.s23 S2.s24
  have B1 := M1.pair 80 _ _ (by omega) S1.s27 S1.s28
  have B2 := M2.pair 80 _ _ (by omega) S2.s27 S2.s28
  refine go T C 0 (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 48#64 T.al A1.1 A1.2.1)
    (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 48#64 T.al A2.1 A2.2.1) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4, A1.2.2.1, A1.2.2.2, A2.2.2.1, A2.2.2.2]
  refine go T C 1 (ex_movz32' 0#5 (by decide) 0#16) (ex_movz32' 0#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 2 (ex_ldp64_sp 27#5 28#5 (by decide) (by decide) 80#64 T.al B1.1 B1.2.1)
    (ex_ldp64_sp 27#5 28#5 (by decide) (by decide) 80#64 T.al B2.1 B2.2.1) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4, B1.2.2.1, B1.2.2.2, B2.2.2.1, B2.2.2.2,
    show A b.pl G (0 + 1 + 1 + 1) = A b.pl (G + 4 * 3) 0 from rfl]
  refine epiB T hN CB hlr1 hlr2 fin g1 g2 C1 C2 ?_ ?_ ?_ hpb S1.toSavedB S2.toSavedB M1 M2
  · simp
  · simp
  · simp

end epi

end AesGcmCtGcm.B
end

section
/-! # The straight-line parts the two `ctr32` functions share -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- A branch inside a piece of code. -/
theorem br (pl : Placement) (G k j : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (4 * k) + off = BitVec.ofNat 64 (4 * j)) :
    A pl G k + off = A pl G j := by
  unfold A
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, h]

/-! ## The states at the joins -/

/-- At a join with `m` bytes of `Xn` (`x23`). -/
abbrev PE (b : Pm) (st : BitVec 64) (ri ro : BitVec 5) (k left m : Nat) :
    (BitVec 5 → BitVec 64) → Prop :=
  fun r => Rg b st ri ro k left r ∧ r 23#5 = wv m

/-- At the head of the 3072-byte loop. -/
abbrev PChunk (b : Pm) (st : BitVec 64) (ri ro : BitVec 5) (k left : Nat) :
    (BitVec 5 → BitVec 64) → Prop :=
  fun r => Rg b st ri ro k left r ∧ r 23#5 = wv 0 ∧ r 27#5 = b.c + 64#64 ∧
    r 28#5 = b.c + 96#64

/-- Before the last whole blocks. -/
abbrev PBulk (b : Pm) (st : BitVec 64) (ri ro : BitVec 5) (k left : Nat) :
    (BitVec 5 → BitVec 64) → Prop :=
  fun r => Rg b st ri ro k left r ∧ r 23#5 = wv 0 ∧ r 27#5 = b.c + 64#64 ∧
    r 28#5 = b.c + 96#64 ∧ r 5#5 = wv (16 * (left / 16))

/-- In the loop over the last partial block. -/
abbrev PTailL (b : Pm) (ri ro : BitVec 5) (k left m j : Nat) : (BitVec 5 → BitVec 64) → Prop :=
  fun r => r 19#5 = b.c ∧ r 20#5 = wv left ∧ r ri = b.inp + wv k ∧ r ro = b.out + wv k ∧
    r 25#5 = b.c + 16#64 ∧ r 0#5 = wv j ∧ r 1#5 = wv (left - 1) ∧ r 23#5 = wv m

section
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop} {G : Nat}
  {r01 r02 : BitVec 5 → BitVec 64} {st : BitVec 64} {ri ro : BitVec 5}

/-! ## `len == 0` with pending AAD, and the entry to the path with pending AAD -/

def aresW (w : BitVec 32) : List (BitVec 32) :=
  [w, 0xf940ba62#32, 0x91018261#32, 0x91010260#32, 0xd63f0040#32, 0xb9017e7f#32]

theorem segAres (T : Two b s1 s2 stop₁ stop₂) {w : BitVec 32} (C : Cd G (aresW w))
    {off : BitVec 64} (hd : decode w = some (.cbz .W64 true (.gpr 3#5) off))
    {Tp : BitVec 64} (hj : A b.pl G 0 + off = Tp) (hio : IO22 ri ro) (hn : b.n < 2 ^ 64)
    (kPend : b.n ≠ 0 → Cont b s1 s2 stop₁ stop₂ r01 r02 Tp (Rg b st ri ro 0 b.n))
    (kEpi : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 6) (fun _ => True)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0)
      (fun r => Rg b st ri ro 0 b.n r ∧ r 3#5 = wv b.n) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  obtain ⟨h1, e13⟩ := h1
  obtain ⟨h2, e23⟩ := h2
  refine go T C 0 (ex_cbnz64 3#5 (by decide) off) (ex_cbnz64 3#5 (by decide) off) (by simp [leakedValues, evalAddrMode]) hd
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [e13, e23]
  by_cases h0 : wv b.n = 0#64
  swap
  · rw [if_neg h0, hj]
    refine kPend (fun e => h0 (by rw [e])) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 h1 h2
      hpb S1 S2 M1 M2
  rw [if_pos h0, A4]
  have P1 := M1.gmultPtr hpb
  have P2 := M2.gmultPtr hpb
  refine go T C 1 (ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) 368#64
      (by rw [h1.c]; exact P1.1))
    (ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) 368#64 (by rw [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.c, h2.c, P1.2, P2.2]
  refine go T C 2 (ex_add_imm 1#5 19#5 (by decide) (by decide) 96#12)
    (ex_add_imm 1#5 19#5 (by decide) (by decide) 96#12) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 3 (ex_add_imm 0#5 19#5 (by decide) (by decide) 64#12)
    (ex_add_imm 0#5 19#5 (by decide) (by decide) 64#12) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 4 (ex_blr 2#5 (by decide)) (ex_blr 2#5 (by decide)) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  refine call_gmult T g1 g2 C1 C2 (ret := A b.pl G (4 + 1)) (by simp) (by simp)
    (by simp [h1.c]) (by simp [h2.c]) (by simp [h1.c]) (by simp [h2.c]) M1 M2 ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have e1 : t1 19#5 = b.c := by rw [K1 19#5 (by decide) (by decide)]; simp [h1.c]
  have e2 : t2 19#5 = b.c := by rw [K2 19#5 (by decide) (by decide)]; simp [h2.c]
  have W1 := M1.pubW32 380 36 (by omega)
  have W2 := M2.pubW32 380 36 (by omega)
  refine go T C 5 (ex_strw_xzr 19#5 (by decide) 380#64 (by rw [e1]; exact W1.1))
    (ex_strw_xzr 19#5 (by decide) 380#64 (by rw [e2]; exact W2.1))
    (by simp [leakedValues, evalAddrMode, e1, e2]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, e1, e2] at C1 C2 ⊢
  exact kEpi _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 trivial trivial
    (hpb.ares32 0#32 (by decide)) S1 S2 (W1.2 _) (W2.2 _)

/-! ## The three epilogue entries and the path with pending bytes -/

def tailEndW (w : BitVec 32) : List (BitVec 32) :=
  [0x110006f7#32, 0x0b0102f7#32, 0xb9017a77#32, w]

theorem segStr23 (T : Two b s1 s2 stop₁ stop₂) {w : BitVec 32} (C : Cd G (tailEndW w))
    {off : BitVec 64} (hd : decode w = some (.b off))
    {Te : BitVec 64} (hj : A b.pl G 3 + off = Te) (m : Nat) (hm : m < 48)
    (kEpi : Cont b s1 s2 stop₁ stop₂ r01 r02 Te (fun _ => True)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 2) (fun r => r 19#5 = b.c ∧ r 23#5 = wv m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have W1 := M1.pubW32 376 32 (by omega)
  have W2 := M2.pubW32 376 32 (by omega)
  refine go T C 2 (ex_strw 23#5 19#5 (by decide) (by decide) 376#64 (by rw [h1.1]; exact W1.1))
    (ex_strw 23#5 19#5 (by decide) (by decide) 376#64 (by rw [h2.1]; exact W2.1))
    (by simp [leakedValues, evalAddrMode, h1.1, h2.1]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, h1.1, h2.1, h1.2, h2.2] at C1 C2 ⊢
  refine go T C 3 (ex_b off) (ex_b off) (by simp [leakedValues, evalAddrMode]) hd g1 g2 C1 C2 (fun _ _ => ?_)
  rw [show A b.pl G (2 + 1) + off = Te from hj]
  exact kEpi _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 trivial trivial
    (hpb.mres32 _ (by rw [wv_trunc (by omega), BitVec.toNat_ofNat]; omega)) S1 S2
    (W1.2 _) (W2.2 _)

theorem segTailEnd (T : Two b s1 s2 stop₁ stop₂) {w : BitVec 32} (C : Cd G (tailEndW w))
    {off : BitVec 64} (hd : decode w = some (.b off))
    {Te : BitVec 64} (hj : A b.pl G 3 + off = Te) (m left : Nat) (hl : 1 ≤ left)
    (hm : m + left < 48)
    (kEpi : Cont b s1 s2 stop₁ stop₂ r01 r02 Te (fun _ => True)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0)
      (fun r => r 19#5 = b.c ∧ r 23#5 = wv m ∧ r 1#5 = wv (left - 1)) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  refine go T C 0 (ex_add32_imm 23#5 23#5 (by decide) (by decide) 1#12)
    (ex_add32_imm 23#5 23#5 (by decide) (by decide) 1#12) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 1 (ex_add32 23#5 23#5 1#5 (by decide) (by decide) (by decide))
    (ex_add32 23#5 23#5 1#5 (by decide) (by decide) (by decide)) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  have val : ∀ r : BitVec 5 → BitVec 64, r 23#5 = wv m → r 1#5 = wv (left - 1) →
      (((upd r 23#5 (((r 23#5).truncate 32 + (1#12).zeroExtend 32).zeroExtend 64) 23#5).truncate 32 +
        (upd r 23#5 (((r 23#5).truncate 32 + (1#12).zeroExtend 32).zeroExtend 64)
          1#5).truncate 32).zeroExtend 64) = wv (m + left) := by
    intro r e1 e2
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, e1, e2]
    rw [show (1#12).zeroExtend 32 = (wv 1).truncate 32 from rfl, wv_add32 (by omega),
      wv_add32 (by omega)]
    congr 1; omega
  refine segStr23 T C hd hj (m + left) hm kEpi _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 ?_ ?_ hpb
    S1 S2 M1 M2
  · exact ⟨by simp [h1.1], (upd_same _ _ _).trans (val r1 h1.2.1 h1.2.2)⟩
  · exact ⟨by simp [h2.1], (upd_same _ _ _).trans (val r2 h2.2.1 h2.2.2)⟩

/-! ## `case` of the 70/72 join: more than 3071 bytes left or not -/

def s70W (w : BitVec 32) : List (BitVec 32) :=
  [0x9101827c#32, 0x9101027b#32, 0xf12ffe9f#32, w]

theorem seg70 (T : Two b s1 s2 stop₁ stop₂) {w : BitVec 32} (C : Cd G (s70W w))
    {off : BitVec 64} (hd : decode w = some (.bCond .LS off))
    {Tl : BitVec 64} (hj : A b.pl G 3 + off = Tl) (hio : IO22 ri ro) (k left m : Nat)
    (hm : m = 0 ∨ left ≤ 15)
    (kLow : left ≤ 3071 → Cont b s1 s2 stop₁ stop₂ r01 r02 Tl (PE b st ri ro k left m))
    (kHigh : 3071 < left → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 4)
      (PChunk b st ri ro k left)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0) (PE b st ri ro k left m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have n19 : ri ≠ 28#5 ∧ ri ≠ 27#5 ∧ ro ≠ 28#5 ∧ ro ≠ 27#5 := by
    rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hl : left < 2 ^ 64 := by have := h1.1.sum; have := h1.1.small; omega
  refine go T C 0 (ex_add_imm 28#5 19#5 (by decide) (by decide) 96#12)
    (ex_add_imm 28#5 19#5 (by decide) (by decide) 96#12) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 1 (ex_add_imm 27#5 19#5 (by decide) (by decide) 64#12)
    (ex_add_imm 27#5 19#5 (by decide) (by decide) 64#12) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 2 (ex_cmp_imm 20#5 (by decide) 3071#12) (ex_cmp_imm 20#5 (by decide) 3071#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 3 (ex_bcond .LS off) (ex_bcond .LS off) (by simp [leakedValues, evalAddrMode]) hd g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.1.cnt, h2.1.cnt, ls_cmp,
    wv_toNat hl, show ((3071#12).zeroExtend 64).toNat = 3071 from rfl, decide_eq_true_eq]
  have R : ∀ r : BitVec 5 → BitVec 64, Rg b st ri ro k left r →
      Rg b st ri ro k left (upd (upd r 28#5 (r 19#5 + (96#12).zeroExtend 64)) 27#5
        (upd r 28#5 (r 19#5 + (96#12).zeroExtend 64) 19#5 + (64#12).zeroExtend 64)) := fun r h =>
    h.congr hio (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  by_cases h : left ≤ 3071
  · rw [if_pos h, show A b.pl G (2 + 1) + off = Tl from hj]
    exact kLow h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
      ⟨R r1 h1.1, by simp [h1.2]⟩ ⟨R r2 h2.1, by simp [h2.2]⟩ hpb S1 S2 M1 M2
  · rw [if_neg h, A4]
    have m0 : m = 0 := by omega
    subst m0
    refine kHigh (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
      ⟨R r1 h1.1, by simp [h1.2], ?_, ?_⟩ ⟨R r2 h2.1, by simp [h2.2], ?_, ?_⟩ hpb S1 S2 M1 M2
    all_goals simp [h1.1.c, h2.1.c]

end

section pend
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop} {G : Nat}
  {r01 r02 : BitVec 5 → BitVec 64} {st : BitVec 64} {ri ro : BitVec 5}

def pendW (w1 w2 w3 w4 : BitVec 32) : List (BitVec 32) :=
  [0xa9441664#32, 0x52800020#32, 0x52800203#32, 0xa9047e7f#32, 0xb9400e78#32, 0xb9017e7f#32,
    0xa9191664#32, 0x5ac00b18#32, 0x7100001f#32, 0xfa4f1a80#32, 0x54000249#32, 0xf940b664#32,
    0x9101827c#32, 0x9101027b#32, 0x2a0303e3#32, 0xaa1c03e1#32, 0xaa1b03e0#32, 0x91064262#32,
    0xd63f0080#32, 0xf12ffe9f#32, 0x54000149#32, 0x52800017#32, w1, 0x7100007f#32,
    0x1a9f07e0#32, 0x17ffffef#32, 0xb9017a63#32, w2, 0x2a0303f7#32, w3, 0x927cee85#32,
    0x52800017#32, w4]

set_option maxHeartbeats 2000000 in
/-- The joined path (`cmp w0, #0; ccmp x20, #15, #0, ne`). -/
theorem segMerge (T : Two b s1 s2 stop₁ stop₂) {w1 w2 w3 w4 : BitVec 32}
    (C : Cd G (pendW w1 w2 w3 w4)) {o1 o3 o4 : BitVec 64}
    (d1 : decode w1 = some (.b o1)) (d3 : decode w3 = some (.b o3))
    (d4 : decode w4 = some (.b o4)) {Tc T70 Tb : BitVec 64}
    (j1 : A b.pl G 22 + o1 = Tc) (j3 : A b.pl G 29 + o3 = T70) (j4 : A b.pl G 32 + o4 = Tb)
    (hio : IO22 ri ro) (k left m : Nat) (hm : m < 48) (hm16 : m % 16 = 0)
    (kJoin : (m = 0 ∨ left ≤ 15) →
      Cont b s1 s2 stop₁ stop₂ r01 r02 T70 (PE b st ri ro k left m))
    (kHigh : 3071 < left → Cont b s1 s2 stop₁ stop₂ r01 r02 Tc (PChunk b st ri ro k left))
    (kBulk : 16 ≤ left → Cont b s1 s2 stop₁ stop₂ r01 r02 Tb (PBulk b st ri ro k left)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 8)
      (fun r => Rg b st ri ro k left r ∧ r 3#5 = wv m ∧
        r 0#5 = wv (if m = 0 then 0 else 1)) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  obtain ⟨h1, a13, a10⟩ := h1
  obtain ⟨h2, a23, a20⟩ := h2
  have nr : ri ≠ 23#5 ∧ ro ≠ 23#5 := by
    rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hl : left < 2 ^ 64 := by have := h1.sum; have := h1.small; omega
  refine go T C 8 (ex_cmp32_imm' 0#5 (by decide) 0#12) (ex_cmp32_imm' 0#5 (by decide) 0#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, a10, a20]
  refine go T C 9 (ex_ccmp_imm 20#5 (by decide) 15#5 0#4 .NE)
    (ex_ccmp_imm 20#5 (by decide) 15#5 0#4 .NE) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.cnt, h2.cnt]
  refine go T C 10 (ex_bcond .LS 72#64) (ex_bcond .LS 72#64) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  have w0 : ((wv (if m = 0 then 0 else 1)).truncate 32 = 0#32) ↔ m = 0 := by
    by_cases h : m = 0
    · rw [if_pos h]; exact iff_of_true rfl h
    · rw [if_neg h]; exact iff_of_false (by decide) h
  simp only [ls_ccmp, wv_toNat hl, w0, decide_eq_true_eq]
  by_cases h : m = 0 ∨ left ≤ 15
  · rw [if_pos h, br _ _ 10 28 72#64 (by decide)]
    refine go T C 28 (ex_mov32 23#5 3#5 (by decide) (by decide))
      (ex_mov32 23#5 3#5 (by decide) (by decide)) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T C 29 (ex_b o3) (ex_b o3) (by simp [leakedValues, evalAddrMode]) d3 g1 g2 C1 C2 (fun _ _ => ?_)
    rw [show A b.pl G (28 + 1) + o3 = T70 from j3]
    have z : ((wv m).truncate 32).zeroExtend 64 = wv m := by
      rw [wv_trunc (by omega), zext32_ofNat (by omega)]
    exact kJoin h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
      ⟨h1.congr hio (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        by simp only [upd_same, a13, z]⟩
      ⟨h2.congr hio (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        by simp only [upd_same, a23, z]⟩ hpb S1 S2 M1 M2
  rw [if_neg h, A4]
  have P1 := M1.ghashPtr hpb
  have P2 := M2.ghashPtr hpb
  refine go T C 11 (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 360#64
      (by rw [h1.c]; exact P1.1))
    (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 360#64 (by rw [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.c, h2.c, P1.2, P2.2]
  refine go T C 12 (ex_add_imm 28#5 19#5 (by decide) (by decide) 96#12)
    (ex_add_imm 28#5 19#5 (by decide) (by decide) 96#12) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 13 (ex_add_imm 27#5 19#5 (by decide) (by decide) 64#12)
    (ex_add_imm 27#5 19#5 (by decide) (by decide) 64#12) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 14 (ex_mov32 3#5 3#5 (by decide) (by decide))
    (ex_mov32 3#5 3#5 (by decide) (by decide)) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 15 (ex_mov 1#5 28#5 (by decide) (by decide))
    (ex_mov 1#5 28#5 (by decide) (by decide)) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 16 (ex_mov 0#5 27#5 (by decide) (by decide))
    (ex_mov 0#5 27#5 (by decide) (by decide)) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 17 (ex_add_imm 2#5 19#5 (by decide) (by decide) 400#12)
    (ex_add_imm 2#5 19#5 (by decide) (by decide) 400#12) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 18 (ex_blr 4#5 (by decide)) (ex_blr 4#5 (by decide)) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  have z : ((wv m).truncate 32).zeroExtend 64 = wv m := by
    rw [wv_trunc (by omega), zext32_ofNat (by omega)]
  refine call_ghashXn T g1 g2 C1 C2 (ret := A b.pl G (18 + 1)) (by simp) (by simp) m
    (by omega) (by omega) hm16 (by simp [h1.c]) (by simp [h2.c]) (by simp [h1.c])
    (by simp [h2.c]) (by simp [h1.c]) (by simp [h2.c])
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a13, z])
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a23, z]) M1 M2 ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have F : ∀ (r t : BitVec 5 → BitVec 64), Rg b st ri ro k left r →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 28#5 → j ≠ 27#5 → t j = r j) →
      Rg b st ri ro k left t := by
    intro r t h K
    have ne : ri ≠ 28#5 ∧ ri ≠ 27#5 ∧ ro ≠ 28#5 ∧ ro ≠ 27#5 := by
      rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine h.congr hio ?_ ?_ ?_ ?_ ?_ ?_ <;>
      exact K _ (by decide) (by decide) (by decide) (by decide)
  have R1 : Rg b st ri ro k left t1 := F r1 t1 h1 (fun j a c d e => by
    rw [K1 j a c]
    have : ∀ i : BitVec 5, i.toNat < 19 → j ≠ i := fun i hi e => by subst e; omega
    simp [d, e, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide),
      this 3#5 (by decide), this 4#5 (by decide),
      show j ≠ 30#5 from fun e => by subst e; exact absurd c (by decide)])
  have R2 : Rg b st ri ro k left t2 := F r2 t2 h2 (fun j a c d e => by
    rw [K2 j a c]
    have : ∀ i : BitVec 5, i.toNat < 19 → j ≠ i := fun i hi e => by subst e; omega
    simp [d, e, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide),
      this 3#5 (by decide), this 4#5 (by decide),
      show j ≠ 30#5 from fun e => by subst e; exact absurd c (by decide)])
  have a27 : t1 27#5 = b.c + 64#64 := by
    rw [K1 27#5 (by decide) (by decide)]; simp [h1.c]
  have b27 : t2 27#5 = b.c + 64#64 := by
    rw [K2 27#5 (by decide) (by decide)]; simp [h2.c]
  have a28 : t1 28#5 = b.c + 96#64 := by
    rw [K1 28#5 (by decide) (by decide)]; simp [h1.c]
  have b28 : t2 28#5 = b.c + 96#64 := by
    rw [K2 28#5 (by decide) (by decide)]; simp [h2.c]
  refine go T C 19 (ex_cmp_imm 20#5 (by decide) 3071#12) (ex_cmp_imm 20#5 (by decide) 3071#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, R1.cnt, R2.cnt]
  refine go T C 20 (ex_bcond .LS 40#64) (ex_bcond .LS 40#64) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [ls_cmp, wv_toNat hl, show ((3071#12).zeroExtend 64).toNat = 3071 from rfl,
    decide_eq_true_eq]
  by_cases hh : left ≤ 3071
  · rw [if_pos hh, br _ _ 20 30 40#64 (by decide)]
    refine go T C 30 (ex_and_imm 5#5 20#5 (by decide) (by decide) 18446744073709551600#64)
      (ex_and_imm 5#5 20#5 (by decide) (by decide) 18446744073709551600#64) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    rw [A4]
    refine go T C 31 (ex_movz32' 23#5 (by decide) 0#16) (ex_movz32' 23#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode])
      rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T C 32 (ex_b o4) (ex_b o4) (by simp [leakedValues, evalAddrMode]) d4 g1 g2 C1 C2 (fun _ _ => ?_)
    rw [show A b.pl G (31 + 1) + o4 = Tb from j4]
    have Q : ∀ t : BitVec 5 → BitVec 64, Rg b st ri ro k left t → t 27#5 = b.c + 64#64 →
        t 28#5 = b.c + 96#64 → PBulk b st ri ro k left
          (upd (upd t 5#5 (t 20#5 &&& 18446744073709551600#64)) 23#5
            ((0#16).zeroExtend 64)) := fun t h e7 e8 =>
      ⟨h.congr hio (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), by simp,
        by simp [e7], by simp [e8], by simp [h.cnt, and_m16 hl]⟩
    exact kBulk (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (Q t1 R1 a27 a28)
      (Q t2 R2 b27 b28) hpb S1 S2 M1 M2
  · rw [if_neg hh, A4]
    refine go T C 21 (ex_movz32' 23#5 (by decide) 0#16) (ex_movz32' 23#5 (by decide) 0#16) (by simp [leakedValues, evalAddrMode])
      rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T C 22 (ex_b o1) (ex_b o1) (by simp [leakedValues, evalAddrMode]) d1 g1 g2 C1 C2 (fun _ _ => ?_)
    rw [show A b.pl G (21 + 1) + o1 = Tc from j1]
    have Q : ∀ t : BitVec 5 → BitVec 64, Rg b st ri ro k left t → t 27#5 = b.c + 64#64 →
        t 28#5 = b.c + 96#64 → PChunk b st ri ro k left (upd t 23#5 ((0#16).zeroExtend 64)) :=
      fun t h e7 e8 =>
      ⟨h.congr hio (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), by simp,
        by simp [e7], by simp [e8]⟩
    exact kHigh (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (Q t1 R1 a27 a28)
      (Q t2 R2 b27 b28) hpb S1 S2 M1 M2

/-- Pending AAD and data: hash the AAD's partial block later, with the data. -/
theorem segPend (T : Two b s1 s2 stop₁ stop₂) {w1 w2 w3 w4 : BitVec 32}
    (C : Cd G (pendW w1 w2 w3 w4)) (hio : IO22 ri ro) (k left : Nat)
    (kMerge : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 8)
      (fun r => Rg b st ri ro k left r ∧ r 3#5 = wv 16 ∧
        r 0#5 = wv (if (16 : Nat) = 0 then 0 else 1))) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0) (Rg b st ri ro k left) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ j = 24#5 → ri ≠ j ∧ ro ≠ j := fun j hj => by
    rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> intro e <;> subst e <;>
      simp at hj
  have e8 : b.c + 64#64 + 8#64 = b.c + 72#64 := by bv_omega
  have e9 : b.c + 400#64 + 8#64 = b.c + 408#64 := by bv_omega
  have a1 := M1.ctxRead 64 8 (by omega)
  have a2 := M2.ctxRead 64 8 (by omega)
  have b1 := M1.ctxRead 72 8 (by omega)
  have b2 := M2.ctxRead 72 8 (by omega)
  refine go T C 0 (ex_ldp64_gpr 4#5 5#5 19#5 (by decide) (by decide) (by decide) 64#64
      (by rw [h1.c]; exact a1) (by rw [h1.c, e8]; exact b1))
    (ex_ldp64_gpr 4#5 5#5 19#5 (by decide) (by decide) (by decide) 64#64
      (by rw [h2.c]; exact a2) (by rw [h2.c, e8]; exact b2))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 1 (ex_movz32' 0#5 (by decide) 1#16) (ex_movz32' 0#5 (by decide) 1#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 2 (ex_movz32' 3#5 (by decide) 16#16) (ex_movz32' 3#5 (by decide) 16#16) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have W1 := M1.ctxW64 64 (by unfold Sec; omega)
  have W2 := M2.ctxW64 64 (by unfold Sec; omega)
  have W1' := (W1.2 0#64).ctxW64 72 (by unfold Sec; omega)
  have W2' := (W2.2 0#64).ctxW64 72 (by unfold Sec; omega)
  have U1 := (M1.ctxW64 72 (by unfold Sec; omega)).1
  have U2 := (M2.ctxW64 72 (by unfold Sec; omega)).1
  refine go T C 3 (ex_stp64_xzr 19#5 (by decide) 64#64 (by simp [h1.c]; exact W1.1)
      (by simp [h1.c, e8]; exact U1))
    (ex_stp64_xzr 19#5 (by decide) 64#64 (by simp [h2.c]; exact W2.1)
      (by simp [h2.c, e8]; exact U2))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, e8,
    mkS_mem] at C1 C2 ⊢
  have M1 := W1'.2 0#64
  have M2 := W2'.2 0#64
  generalize Memory.write64 (Memory.write64 m1 (b.c + 64#64) 0#64) (b.c + 72#64) 0#64 = n1
    at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 m2 (b.c + 64#64) 0#64) (b.c + 72#64) 0#64 = n2
    at M2 C2 ⊢
  have y1 := M1.ctxRead 12 4 (by omega)
  have y2 := M2.ctxRead 12 4 (by omega)
  refine go T C 4 (ex_ldrw 24#5 19#5 (by decide) (by decide) 12#64 (by simp [h1.c]; exact y1))
    (ex_ldrw 24#5 19#5 (by decide) (by decide) 12#64 (by simp [h2.c]; exact y2))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  have Z1 := M1.pubW32 380 36 (by omega)
  have Z2 := M2.pubW32 380 36 (by omega)
  refine go T C 5 (ex_strw_xzr 19#5 (by decide) 380#64 (by simp [h1.c]; exact Z1.1))
    (ex_strw_xzr 19#5 (by decide) 380#64 (by simp [h2.c]; exact Z2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, mkS_mem] at C1 C2 ⊢
  have M1 := Z1.2 0#32
  have M2 := Z2.2 0#32
  have hpb' := hpb.ares32 0#32 (by decide)
  generalize Memory.write32 n1 (b.c + 380#64) 0#32 = q1 at M1 C1 ⊢
  generalize Memory.write32 n2 (b.c + 380#64) 0#32 = q2 at M2 C2 ⊢
  generalize splice pb 36 (leBytes 4 0#32) = pb' at M1 M2 hpb'
  have X1 := M1.ctxW64 400 (by unfold Sec; omega)
  have X2 := M2.ctxW64 400 (by unfold Sec; omega)
  refine go T C 6 (ex_stp64_gpr 4#5 5#5 19#5 (by decide) (by decide) (by decide) 400#64
      (by simp [h1.c]; exact X1.1)
      (by simp [h1.c, e9]; exact (M1.ctxW64 408 (by unfold Sec; omega)).1))
    (ex_stp64_gpr 4#5 5#5 19#5 (by decide) (by decide) (by decide) 400#64
      (by simp [h2.c]; exact X2.1)
      (by simp [h2.c, e9]; exact (M2.ctxW64 408 (by unfold Sec; omega)).1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, e9,
    mkS_mem] at C1 C2 ⊢
  have M1' : ∀ x y : BitVec 64, Mem b s1 pb' stk1
      ((q1.write64 (b.c + 400#64) x).write64 (b.c + 408#64) y) := fun x y =>
    (((M1.ctxW64 400 (by unfold Sec; omega)).2 x).ctxW64 408 (by unfold Sec; omega)).2 y
  have M2' : ∀ x y : BitVec 64, Mem b s2 pb' stk2
      ((q2.write64 (b.c + 400#64) x).write64 (b.c + 408#64) y) := fun x y =>
    (((M2.ctxW64 400 (by unfold Sec; omega)).2 x).ctxW64 408 (by unfold Sec; omega)).2 y
  refine go T C 7 (ex_rev32 24#5 24#5 (by decide) (by decide))
    (ex_rev32 24#5 24#5 (by decide) (by decide)) (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine kMerge _ _ _ _ _ _ _ _ _ _ pb' _ _ g1 g2 C1 C2 ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hpb' S1 S2
    (M1' _ _) (M2' _ _)
  · exact h1.congr hio (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · simp <;> rfl
  · simp <;> rfl
  · exact h2.congr hio (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · simp <;> rfl
  · simp <;> rfl

/-- No pending AAD and a whole number of blocks pending. -/
theorem seg121 (T : Two b s1 s2 stop₁ stop₂) {w1 w2 w3 w4 : BitVec 32}
    (C : Cd G (pendW w1 w2 w3 w4)) (hio : IO22 ri ro) (k left m : Nat) (hm : m < 48)
    (kMerge : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 8)
      (fun r => Rg b st ri ro k left r ∧ r 3#5 = wv m ∧
        r 0#5 = wv (if m = 0 then 0 else 1))) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 23)
      (fun r => Rg b st ri ro k left r ∧ r 3#5 = wv m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have ne : ∀ j : BitVec 5, j.toNat < 19 → ri ≠ j ∧ ro ≠ j := fun j hj => by
    rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> intro e <;> subst e <;>
      simp at hj
  refine go T C 23 (ex_cmp32_imm' 3#5 (by decide) 0#12) (ex_cmp32_imm' 3#5 (by decide) 0#12)
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.2, h2.2]
  refine go T C 24 (ex_csinc32 0#5 (by decide) .EQ) (ex_csinc32 0#5 (by decide) .EQ) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 25 (ex_b 18446744073709551548#64) (ex_b 18446744073709551548#64) (by simp [leakedValues, evalAddrMode]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [br _ _ (24 + 1) 8 _ (by decide)]
  have v : (if ConditionHolds .EQ (AddWithCarry32 ((wv m).truncate 32)
      (~~~(((0#12).zeroExtend 64).truncate 32)) true).2 = true then (0#64) else 1#64) =
      wv (if m = 0 then 0 else 1) := by
    rw [show (((0#12).zeroExtend 64).truncate 32 : BitVec 32) = 0#32 from rfl]
    simp only [ConditionHolds, cmp32_z, decide_eq_true_eq]
    have : (wv m).truncate 32 = 0#32 ↔ m = 0 := by
      rw [wv_trunc (by omega), ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      simp
    simp only [this]
    split <;> rfl
  refine kMerge _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hpb S1 S2
    M1 M2
  · exact h1.1.congr hio (by simp) (by simp) (by simp [(ne 0#5 (by decide))])
      (by simp [(ne 0#5 (by decide))]) (by simp) (by simp)
  · simp [h1.2]
  · rw [upd_same]; exact v
  · exact h2.1.congr hio (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · simp [h2.2]
  · rw [upd_same]; exact v

/-- Store `mres` (still in `w3`) and return. -/
theorem segHeadStr (T : Two b s1 s2 stop₁ stop₂) {w1 w2 w3 w4 : BitVec 32}
    (C : Cd G (pendW w1 w2 w3 w4)) {o2 : BitVec 64} (d2 : decode w2 = some (.b o2))
    {Te : BitVec 64} (j2 : A b.pl G 27 + o2 = Te) (m : Nat) (hm : m < 48)
    (kEpi : Cont b s1 s2 stop₁ stop₂ r01 r02 Te (fun _ => True)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 26) (fun r => r 19#5 = b.c ∧ r 3#5 = wv m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have W1 := M1.pubW32 376 32 (by omega)
  have W2 := M2.pubW32 376 32 (by omega)
  refine go T C 26 (ex_strw 3#5 19#5 (by decide) (by decide) 376#64 (by rw [h1.1]; exact W1.1))
    (ex_strw 3#5 19#5 (by decide) (by decide) 376#64 (by rw [h2.1]; exact W2.1))
    (by simp [leakedValues, evalAddrMode, h1.1, h2.1]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, h1.1, h2.1, h1.2, h2.2] at C1 C2 ⊢
  refine go T C 27 (ex_b o2) (ex_b o2) (by simp [leakedValues, evalAddrMode]) d2 g1 g2 C1 C2 (fun _ _ => ?_)
  rw [show A b.pl G (26 + 1) + o2 = Te from j2]
  exact kEpi _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 trivial trivial
    (hpb.mres32 _ (by rw [wv_trunc (by omega), BitVec.toNat_ofNat]; omega)) S1 S2
    (W1.2 _) (W2.2 _)

end pend

end AesGcmCtGcm.B
end

section
/-! # The two `ctr32` functions: states of the loops -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- The stream routine is one of the two counter-mode routines. -/
def Stream (b : Pm) (st : BitVec 64) : Prop :=
  st = lib.fnAddr b.pl "aes_v8_ctr32_encrypt_blocks" ∨
    st = lib.fnAddr b.pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3"

/-- Both runs' secrets carry the callee frame region. -/
structure Frames (b : Pm) (s1 s2 : Sc) : Prop where
  fp : b.fp = b.sp - 112#64
  one : ∃ G, s1.F = memRegion (b.sp - 304#64) 192 ∗ G
  two : ∃ G, s2.F = memRegion (b.sp - 304#64) 192 ∗ G

/-- At the head of the first byte loop, `i` bytes done: `mres` was `m`. -/
abbrev PHead (b : Pm) (st : BitVec 64) (ri ro : BitVec 5) (m i left : Nat) :
    (BitVec 5 → BitVec 64) → Prop :=
  fun r => Rg b st ri ro i left r ∧ r 3#5 = wv (m + i) ∧ r 23#5 = wv (m % 16 + i)

/-- After the first byte loop. -/
abbrev PHeadEnd (b : Pm) (st : BitVec 64) (ri ro : BitVec 5) (k left m q : Nat) :
    (BitVec 5 → BitVec 64) → Prop :=
  fun r => Rg b st ri ro k left r ∧ r 3#5 = wv m ∧ r 23#5 = wv q

end AesGcmCtGcm.B
end

section
/-! # The two `ctr32` functions: entry, the head, and the entry to the last partial block -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.B

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop} {G : Nat}
  {r01 r02 : BitVec 5 → BitVec 64} {st : BitVec 64} {ri ro : BitVec 5}

/-! ## The head: `mres` and the counter -/

def headEW (w48 w49 : BitVec 32) : List (BitVec 32) :=
  [0xb9417a63#32, 0xb9400e78#32, 0x72000c77#32, 0x5ac00b18#32, w48, w49]

set_option maxHeartbeats 1000000 in
theorem segHeadE (T : Two b s1 s2 stop₁ stop₂) {w48 w49 : BitVec 32}
    (C : Cd G (headEW w48 w49)) {o48 o49 : BitVec 64}
    (d48 : decode w48 = some (.bCond .EQ o48))
    (d49 : decode w49 = some (.cbz .W64 false (.gpr 20#5) o49))
    {T121 Ts : BitVec 64} (j48 : A b.pl G 4 + o48 = T121) (j49 : A b.pl G 5 + o49 = Ts)
    (hio : IO22 ri ro) (hn : b.n < 2 ^ 64)
    (k121 : ∀ m, m < 48 → m % 16 = 0 → Cont b s1 s2 stop₁ stop₂ r01 r02 T121
      (fun r => Rg b st ri ro 0 b.n r ∧ r 3#5 = wv m))
    (kStr : ∀ m, m < 48 → Cont b s1 s2 stop₁ stop₂ r01 r02 Ts
      (fun r => r 19#5 = b.c ∧ r 3#5 = wv m))
    (kLoop : ∀ m, m < 48 → m % 16 ≠ 0 → b.n ≠ 0 →
      Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 6)
        (fun r => Rg b st ri ro 0 b.n r ∧ r 3#5 = wv m ∧ r 23#5 = wv (m % 16))) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0)
      (fun r => Rg b st ri ro 0 b.n r ∧ r 3#5 = wv b.n) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  obtain ⟨h1, -⟩ := h1
  obtain ⟨h2, -⟩ := h2
  have P1 := M1.pubR32 376 32 (by omega)
  have P2 := M2.pubR32 376 32 (by omega)
  have hm := hpb.mres
  generalize hmm : uAt 4 pb 32 = m at P1 P2 hm
  refine go T C 0 (ex_ldrw 3#5 19#5 (by decide) (by decide) 376#64 (by rw [h1.c]; exact P1.1))
    (ex_ldrw 3#5 19#5 (by decide) (by decide) 376#64 (by rw [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.c, h2.c, P1.2, P2.2, zext32_ofNat (by omega : m < 2 ^ 32)]
  have y1 := M1.ctxRead 12 4 (by omega)
  have y2 := M2.ctxRead 12 4 (by omega)
  refine go T C 1 (ex_ldrw 24#5 19#5 (by decide) (by decide) 12#64 (by simp [h1.c]; exact y1))
    (ex_ldrw 24#5 19#5 (by decide) (by decide) 12#64 (by simp [h2.c]; exact y2))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 2 (ex_ands32 23#5 3#5 (by decide) (by decide) 64424509455#64)
    (ex_ands32 23#5 3#5 (by decide) (by decide) 64424509455#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false,
    wv_and15 (show m < 2 ^ 32 by omega), zext32_ofNat (show m % 16 < 2 ^ 32 by omega)]
  refine go T C 3 (ex_rev32 24#5 24#5 (by decide) (by decide))
    (ex_rev32 24#5 24#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  refine go T C 4 (ex_bcond .EQ o48) (ex_bcond .EQ o48) (by simp [leakedValues]) d48 g1 g2 C1 C2
    (fun _ _ => ?_)
  have z : (BitVec.ofNat 32 (m % 16) == 0#32) = decide (m % 16 = 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega
  simp only [ConditionHolds, z, decide_eq_true_eq]
  have R : ∀ (r : BitVec 5 → BitVec 64) (x y : BitVec 64), Rg b st ri ro 0 b.n r →
      Rg b st ri ro 0 b.n (upd (upd (upd (upd r 3#5 (wv m)) 24#5 x) 23#5 (wv (m % 16))) 24#5
        y) := by
    intro r x y h
    have ne : ∀ j : BitVec 5, j = 3#5 ∨ j = 23#5 ∨ j = 24#5 → ri ≠ j ∧ ro ≠ j := fun j hj => by
      rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with rfl | rfl | rfl <;> decide
    refine h.congr hio (by simp) (by simp) ?_ ?_ (by simp) (by simp) <;> simp
  by_cases h0 : m % 16 = 0
  · rw [if_pos h0, show A b.pl G 4 + o48 = T121 from j48]
    exact k121 m hm h0 _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨R r1 _ _ h1, by simp⟩
      ⟨R r2 _ _ h2, by simp⟩ hpb S1 S2 M1 M2
  rw [if_neg h0, A4]
  refine go T C 5 (ex_cbz 20#5 (by decide) o49) (ex_cbz 20#5 (by decide) o49)
    (by simp [leakedValues]) d49 g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1.cnt, h2.cnt]
  by_cases hz : wv b.n = 0#64
  · rw [if_pos hz, show A b.pl G 5 + o49 = Ts from j49]
    refine kStr m hm _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ hpb S1 S2 M1 M2
    all_goals simp [h1.c, h2.c]
  · rw [if_neg hz, A4]
    exact kLoop m hm h0 (fun e => hz (by rw [e])) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
      ⟨R r1 _ _ h1, by simp, by simp⟩ ⟨R r2 _ _ h2, by simp, by simp⟩ hpb S1 S2 M1 M2

/-! ## The head: hash the completed block -/

def headHW (w : BitVec 32) : List (BitVec 32) :=
  [w, 0xf940b664#32, 0x91064262#32, 0x91018261#32, 0x91010260#32, 0xd63f0080#32]

set_option maxHeartbeats 1000000 in
theorem segHeadH (T : Two b s1 s2 stop₁ stop₂) {w : BitVec 32} (C : Cd G (headHW w))
    {off : BitVec 64} (hd : decode w = some (.cbz .W32 true (.gpr 23#5) off))
    {Ts : BitVec 64} (hj : A b.pl G 0 + off = Ts) (hio : IO22 ri ro) (k left m q : Nat)
    (hq : q < 16) (hmq : q ≠ 0 → m < 48)
    (hm0 : q = 0 → 16 ≤ m ∧ m ≤ 48 ∧ m % 16 = 0)
    (kStr : m < 48 → Cont b s1 s2 stop₁ stop₂ r01 r02 Ts
      (fun r => r 19#5 = b.c ∧ r 3#5 = wv m))
    (kNext : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 6) (PE b st ri ro k left 0)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0)
      (fun r => Rg b st ri ro k left r ∧ r 3#5 = wv m ∧ r 23#5 = wv q) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  obtain ⟨h1, a13, a1q⟩ := h1
  obtain ⟨h2, a23, a2q⟩ := h2
  refine go T C 0 (ex_cbnz32 23#5 (by decide) off) (ex_cbnz32 23#5 (by decide) off)
    (by simp [leakedValues]) hd g1 g2 C1 C2 (fun _ _ => ?_)
  have z : (wv q).truncate 32 = 0#32 ↔ q = 0 := by
    rw [wv_trunc (by omega), ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp
  simp only [a1q, a2q, z]
  by_cases h0 : q = 0
  swap
  · rw [if_neg h0, show A b.pl G 0 + off = Ts from hj]
    exact kStr (hmq h0) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨h1.c, a13⟩ ⟨h2.c, a23⟩ hpb S1
      S2 M1 M2
  rw [if_pos h0, A4]
  obtain ⟨m16, m48, mm⟩ := hm0 h0
  have P1 := M1.ghashPtr hpb
  have P2 := M2.ghashPtr hpb
  refine go T C 1 (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 360#64
      (by rw [h1.c]; exact P1.1))
    (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 360#64 (by rw [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.c, h2.c, P1.2, P2.2]
  refine go T C 2 (ex_add_imm 2#5 19#5 (by decide) (by decide) 400#12)
    (ex_add_imm 2#5 19#5 (by decide) (by decide) 400#12) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  refine go T C 3 (ex_add_imm 1#5 19#5 (by decide) (by decide) 96#12)
    (ex_add_imm 1#5 19#5 (by decide) (by decide) 96#12) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  refine go T C 4 (ex_add_imm 0#5 19#5 (by decide) (by decide) 64#12)
    (ex_add_imm 0#5 19#5 (by decide) (by decide) 64#12) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  refine go T C 5 (ex_blr 4#5 (by decide)) (ex_blr 4#5 (by decide)) (by simp [leakedValues]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  refine call_ghashXn T g1 g2 C1 C2 (ret := A b.pl G (5 + 1)) (by simp) (by simp) m
    m16 m48 mm (by simp [h1.c]) (by simp [h2.c]) (by simp [h1.c])
    (by simp [h2.c]) (by simp [h1.c]) (by simp [h2.c])
    (by simp [a13]) (by simp [a23]) M1 M2 ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have F : ∀ (r t : BitVec 5 → BitVec 64), Rg b st ri ro k left r →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j = r j) →
      Rg b st ri ro k left t := fun r t h K => h.kept hio K
  have U : ∀ (r t : BitVec 5 → BitVec 64) (x : BitVec 64), r 23#5 = wv q →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
        upd (upd (upd (upd (upd r 4#5 x) 2#5 (b.c + 400#64)) 1#5 (b.c + 96#64)) 0#5
          (b.c + 64#64)) 30#5 (A b.pl G (5 + 1)) j) → t 23#5 = wv 0 := by
    intro r t x e K
    rw [K 23#5 (by decide) (by decide)]
    simp [e, h0]
  have V : ∀ (r t : BitVec 5 → BitVec 64) (x y z w u : BitVec 64),
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
        upd (upd (upd (upd (upd r 4#5 x) 2#5 y) 1#5 z) 0#5 w) 30#5 u j) →
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j = r j := by
    intro r t x y z w u K j a c
    rw [K j a c]
    have : ∀ i : BitVec 5, i.toNat < 19 ∨ i.toNat = 30 → j ≠ i := fun i hi e => by
      subst e; omega
    simp [this 4#5 (by decide), this 2#5 (by decide), this 1#5 (by decide),
      this 0#5 (by decide), this 30#5 (by decide)]
  simp only [h1.c, h2.c] at K1 K2
  exact kNext _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
    ⟨F r1 t1 h1 (V _ _ _ _ _ _ _ K1), U r1 t1 _ a1q K1⟩
    ⟨F r2 t2 h2 (V _ _ _ _ _ _ _ K2), U r2 t2 _ a2q K2⟩ hpb S1 S2 M1 M2

/-! ## The whole blocks, or not -/

def s94W (w : BitVec 32) : List (BitVec 32) := [0xf27cee85#32, w]

theorem seg94 (T : Two b s1 s2 stop₁ stop₂) {w : BitVec 32} (C : Cd G (s94W w))
    {off : BitVec 64} (hd : decode w = some (.bCond .NE off))
    {Tb : BitVec 64} (hj : A b.pl G 1 + off = Tb) (hio : IO22 ri ro) (k left m : Nat)
    (hm : m = 0 ∨ left ≤ 15)
    (kBulk : 16 ≤ left → Cont b s1 s2 stop₁ stop₂ r01 r02 Tb
      (fun r => Rg b st ri ro k left r ∧ r 23#5 = wv 0 ∧ r 5#5 = wv (16 * (left / 16))))
    (kTail : left < 16 → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 2)
      (PE b st ri ro k left m)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0) (PE b st ri ro k left m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have hl : left < 2 ^ 64 := by have := h1.1.sum; have := h1.1.small; omega
  refine go T C 0 (ex_ands64 5#5 20#5 (by decide) (by decide) 18446744073709551600#64)
    (ex_ands64 5#5 20#5 (by decide) (by decide) 18446744073709551600#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.1.cnt, h2.1.cnt, and_m16 hl]
  refine go T C 1 (ex_bcond .NE off) (ex_bcond .NE off) (by simp [leakedValues]) hd g1 g2 C1 C2
    (fun _ _ => ?_)
  have z : (wv (16 * (left / 16)) == 0#64) = decide (left < 16) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
      wv_toNat (show 16 * (left / 16) < 2 ^ 64 by omega), BitVec.toNat_ofNat]
    omega
  simp only [ConditionHolds, z, Bool.not_eq_true', decide_eq_false_iff_not]
  have R : ∀ (r : BitVec 5 → BitVec 64) (x : BitVec 64), Rg b st ri ro k left r →
      Rg b st ri ro k left (upd r 5#5 x) := by
    intro r x h
    have ne : ri ≠ 5#5 ∧ ro ≠ 5#5 := by
      rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine h.congr hio (by simp) (by simp) ?_ ?_ (by simp) (by simp)
    · simp [ne.1]
    · simp [ne.2]
  by_cases h : left < 16
  · rw [if_neg (not_not_intro h), A4]
    exact kTail h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨R r1 _ h1.1, by simp [h1.2]⟩
      ⟨R r2 _ h2.1, by simp [h2.2]⟩ hpb S1 S2 M1 M2
  · rw [if_pos h, show A b.pl G 1 + off = Tb from hj]
    have m0 : m = 0 := by omega
    subst m0
    exact kBulk (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
      ⟨R r1 _ h1.1, by simp [h1.2], by simp⟩ ⟨R r2 _ h2.1, by simp [h2.2], by simp⟩ hpb S1 S2
      M1 M2

def bulkPreW : List (BitVec 32) := [0x9101827c#32, 0x9101027b#32]

theorem segBulkPre (T : Two b s1 s2 stop₁ stop₂) (C : Cd G bulkPreW) (hio : IO22 ri ro)
    (k left : Nat)
    (kNext : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 2) (PBulk b st ri ro k left)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0)
      (fun r => Rg b st ri ro k left r ∧ r 23#5 = wv 0 ∧ r 5#5 = wv (16 * (left / 16))) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  refine go T C 0 (ex_add_imm 28#5 19#5 (by decide) (by decide) 96#12)
    (ex_add_imm 28#5 19#5 (by decide) (by decide) 96#12) (by simp [leakedValues]) rfl g1 g2
    C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 1 (ex_add_imm 27#5 19#5 (by decide) (by decide) 64#12)
    (ex_add_imm 27#5 19#5 (by decide) (by decide) 64#12) (by simp [leakedValues]) rfl g1 g2
    C1 C2 (fun _ _ => ?_)
  rw [A4]
  have Q : ∀ r : BitVec 5 → BitVec 64, (Rg b st ri ro k left r ∧ r 23#5 = wv 0 ∧
      r 5#5 = wv (16 * (left / 16))) → PBulk b st ri ro k left
        (upd (upd r 28#5 (r 19#5 + (96#12).zeroExtend 64)) 27#5
          (upd r 28#5 (r 19#5 + (96#12).zeroExtend 64) 19#5 + (64#12).zeroExtend 64)) := by
    intro r h
    have ne : ri ≠ 28#5 ∧ ri ≠ 27#5 ∧ ro ≠ 28#5 ∧ ro ≠ 27#5 := by
      rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine ⟨h.1.congr hio (by simp) (by simp) ?_ ?_ (by simp) (by simp), by simp [h.2.1], ?_, ?_,
      by simp [h.2.2]⟩
    · simp [ne.1, ne.2.1]
    · simp [ne.2.2.1, ne.2.2.2]
    · simp [h.1.c]
    · simp [h.1.c]
  exact kNext _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 (Q r1 h1) (Q r2 h2) hpb S1 S2 M1 M2

/-! ## The last partial block: its key stream -/

def tailSW (w : BitVec 32) : List (BitVec 32) :=
  [w, 0xf940c263#32, 0x91004279#32, 0xaa1903e1#32, 0xaa1303e0#32, 0xaa1a03e2#32,
    0x11000718#32, 0xd63f0060#32, 0xd1000681#32, 0xd2800000#32, 0x5ac00b18#32, 0xb9000e78#32]

set_option maxHeartbeats 1000000 in
theorem seg96 (T : Two b s1 s2 stop₁ stop₂) {w : BitVec 32} (C : Cd G (tailSW w))
    {off : BitVec 64} (hd : decode w = some (.cbz .W64 false (.gpr 20#5) off))
    {Ts : BitVec 64} (hj : A b.pl G 0 + off = Ts) (hio : IO22 ri ro) (k left m : Nat)
    (kStr : Cont b s1 s2 stop₁ stop₂ r01 r02 Ts (fun r => r 19#5 = b.c ∧ r 23#5 = wv m))
    (kLoop : 0 < left → k + left = b.n → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 12)
      (PTailL b ri ro k left m 0)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 0) (PE b st ri ro k left m) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have hl : left < 2 ^ 64 := by have := h1.1.sum; have := h1.1.small; omega
  refine go T C 0 (ex_cbz 20#5 (by decide) off) (ex_cbz 20#5 (by decide) off)
    (by simp [leakedValues]) hd g1 g2 C1 C2 (fun _ _ => ?_)
  rw [h1.1.cnt, h2.1.cnt]
  by_cases h0 : wv left = 0#64
  · rw [if_pos h0, show A b.pl G 0 + off = Ts from hj]
    exact kStr _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ⟨h1.1.c, h1.2⟩ ⟨h2.1.c, h2.2⟩ hpb S1 S2
      M1 M2
  rw [if_neg h0, A4]
  have lp : 0 < left := Nat.pos_of_ne_zero fun e => h0 (by rw [e])
  have P1 := M1.encPtr hpb
  have P2 := M2.encPtr hpb
  refine go T C 1 (ex_ldr64_gpr 3#5 19#5 (by decide) (by decide) 384#64
      (by rw [h1.1.c]; exact P1.1))
    (ex_ldr64_gpr 3#5 19#5 (by decide) (by decide) 384#64 (by rw [h2.1.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.1.c, h2.1.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.1.c, h2.1.c, P1.2, P2.2]
  refine go T C 2 (ex_add_imm 25#5 19#5 (by decide) (by decide) 16#12)
    (ex_add_imm 25#5 19#5 (by decide) (by decide) 16#12) (by simp [leakedValues]) rfl g1 g2
    C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 3 (ex_mov 1#5 25#5 (by decide) (by decide))
    (ex_mov 1#5 25#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  refine go T C 4 (ex_mov 0#5 19#5 (by decide) (by decide))
    (ex_mov 0#5 19#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  refine go T C 5 (ex_mov 2#5 26#5 (by decide) (by decide))
    (ex_mov 2#5 26#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  refine go T C 6 (ex_add32_imm 24#5 24#5 (by decide) (by decide) 1#12)
    (ex_add32_imm 24#5 24#5 (by decide) (by decide) 1#12) (by simp [leakedValues]) rfl g1 g2
    C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 7 (ex_blr 3#5 (by decide)) (ex_blr 3#5 (by decide)) (by simp [leakedValues]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  refine call_block T g1 g2 C1 C2 (ret := A b.pl G (7 + 1)) (by simp) (by simp)
    (by simp [h1.1.c]) (by simp [h2.1.c]) (by simp [h1.1.c]) (by simp [h2.1.c])
    (by simp [h1.1.kp]) (by simp [h2.1.kp]) M1 M2 ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 30#5 → ri ≠ j ∧ ro ≠ j := by
    intro j hj
    rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> intro e <;> subst e <;>
      simp at hj
  have F : ∀ (r t : BitVec 5 → BitVec 64) (x y : BitVec 64), Rg b st ri ro k left r →
      r 23#5 = wv m →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
        upd (upd (upd (upd (upd (upd (upd r 3#5 x) 25#5 (b.c + 16#64)) 1#5 (b.c + 16#64)) 0#5
          b.c) 2#5 b.kp) 24#5 y) 30#5 (A b.pl G (7 + 1)) j) →
      t 19#5 = b.c ∧ t 20#5 = wv left ∧ t ri = b.inp + wv k ∧ t ro = b.out + wv k ∧
        t 25#5 = b.c + 16#64 ∧ t 23#5 = wv m := by
    intro r t x y h e K
    have r19 : ri.toNat = 21 ∨ ri.toNat = 22 := by
      rcases hio with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have o19 : ro.toNat = 21 ∨ ro.toNat = 22 := by
      rcases hio with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [K 19#5 (by decide) (by decide)]; simp [h.c]
    · rw [K 20#5 (by decide) (by decide)]; simp [h.cnt]
    · rw [K ri (by omega) (by omega)]
      simp [(ne 3#5 (by decide)).1, (ne 25#5 (by decide)).1, (ne 1#5 (by decide)).1,
        (ne 0#5 (by decide)).1, (ne 2#5 (by decide)).1, (ne 24#5 (by decide)).1,
        (ne 30#5 (by decide)).1, h.inp]
    · rw [K ro (by omega) (by omega)]
      simp [(ne 3#5 (by decide)).2, (ne 25#5 (by decide)).2, (ne 1#5 (by decide)).2,
        (ne 0#5 (by decide)).2, (ne 2#5 (by decide)).2, (ne 24#5 (by decide)).2,
        (ne 30#5 (by decide)).2, h.out]
    · rw [K 25#5 (by decide) (by decide)]; simp
    · rw [K 23#5 (by decide) (by decide)]; simp [e]
  simp only [h1.1.c, h2.1.c, h1.1.kp, h2.1.kp,
    show (16#12).zeroExtend 64 = 16#64 from rfl] at K1 K2
  have F1 := F r1 t1 _ _ h1.1 h1.2 K1
  have F2 := F r2 t2 _ _ h2.1 h2.2 K2
  clear K1 K2
  obtain ⟨a19, a20, ai, ao, a25, a23⟩ := F1
  obtain ⟨b19, b20, bi, bo, b25, b23⟩ := F2
  refine go T C 8 (ex_sub_imm 1#5 20#5 (by decide) (by decide) 1#12)
    (ex_sub_imm 1#5 20#5 (by decide) (by decide) 1#12) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4, a20, b20, show (1#12).zeroExtend 64 = wv 1 from rfl, wv_sub (show 1 ≤ left by omega)]
  refine go T C 9 (ex_movz64 0#5 (by decide) 0#16) (ex_movz64 0#5 (by decide) 0#16)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T C 10 (ex_rev32 24#5 24#5 (by decide) (by decide))
    (ex_rev32 24#5 24#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  have W1 := M1.ctxW32 12 (by unfold Sec; omega)
  have W2 := M2.ctxW32 12 (by unfold Sec; omega)
  refine go T C 11 (ex_strw 24#5 19#5 (by decide) (by decide) 12#64
      (by simp [a19]; exact W1.1))
    (ex_strw 24#5 19#5 (by decide) (by decide) 12#64 (by simp [b19]; exact W2.1))
    (by simp [leakedValues, evalAddrMode, a19, b19]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, a19, b19] at C1 C2 ⊢
  refine kLoop lp h1.1.sum _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ?_ ?_ hpb S1 S2 (W1.2 _)
    (W2.2 _)
  · refine ⟨by simp [a19], by simp [a20], ?_, ?_, by simp [a25], by simp, by simp,
      by simp [a23]⟩
    · simp [(ne 1#5 (by decide)).1, (ne 0#5 (by decide)).1, (ne 24#5 (by decide)).1, ai]
    · simp [(ne 1#5 (by decide)).2, (ne 0#5 (by decide)).2, (ne 24#5 (by decide)).2, ao]
  · refine ⟨by simp [b19], by simp [b20], ?_, ?_, by simp [b25], by simp, by simp,
      by simp [b23]⟩
    · simp [(ne 1#5 (by decide)).1, (ne 0#5 (by decide)).1, (ne 24#5 (by decide)).1, bi]
    · simp [(ne 1#5 (by decide)).2, (ne 0#5 (by decide)).2, (ne 24#5 (by decide)).2, bo]

end

/-! ## Entry -/

def entW (w6 w13 w16 : BitVec 32) : List (BitVec 32) :=
  [0xd503233f#32, 0xa9b97bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0003f3#32, 0xa9025bf5#32, w6,
    0xb27b7be1#32, 0xa9046bf9#32, 0xf9401c00#32, 0xf940c67a#32, 0xab030000#32, 0xfa413002#32, w13,
    0xa90363f7#32, 0xaa0303f4#32, w16, 0xa90573fb#32, 0xaa0403f9#32, 0xb9417e61#32, 0xf9001e60#32,
    0x340002e1#32]

def errW (w : BitVec 32) : List (BitVec 32) := [0x12800000#32, w]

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

set_option maxHeartbeats 4000000 in
theorem segEntry {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop} {G Ge Gb : Nat}
    {st : BitVec 64} {ri ro : BitVec 5} {lr : BitVec 64} {r01 r02 : BitVec 5 → BitVec 64}
    (T : Two b s1 s2 stop₁ stop₂) (hN : b.N = 112) {w6 w13 w16 we : BitVec 32}
    (C : Cd G (entW w6 w13 w16)) (CE : Cd Ge (errW we)) (CB : Cd Gb epiBW) (hio : IO22 ri ro)
    (d6 : decode w6 = some (.logicalShift .W64 .ORR (.gpr ri) .xzr (.gpr 1#5) .LSL 0))
    (d16 : decode w16 = some (.logicalShift .W64 .ORR (.gpr ro) .xzr (.gpr 2#5) .LSL 0))
    {o13 oe : BitVec 64} (d13 : decode w13 = some (.bCond .HI o13))
    (de : decode we = some (.b oe))
    (j13 : A b.pl G 13 + o13 = A b.pl Ge 0) (je : A b.pl Ge 1 + oe = A b.pl Gb 0)
    {Tn : BitVec 64} (j21 : A b.pl G 21 + 92#64 = Tn)
    (hlr1 : r01 30#5 = lr) (hlr2 : r02 30#5 = lr) (fin : Fin b s1 s2 stop₁ stop₂ lr r01 r02)
    (a10 : r01 0#5 = b.c) (a20 : r02 0#5 = b.c) (a11 : r01 1#5 = b.inp) (a21 : r02 1#5 = b.inp)
    (a12 : r01 2#5 = b.out) (a22 : r02 2#5 = b.out) (a13 : r01 3#5 = wv b.n)
    (a23 : r02 3#5 = wv b.n) (a14 : r01 4#5 = st) (a24 : r02 4#5 = st) (hn : b.n < 2 ^ 64)
    (kAres : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl G 22)
      (fun r => Rg b st ri ro 0 b.n r ∧ r 3#5 = wv b.n))
    (kNo : Cont b s1 s2 stop₁ stop₂ r01 r02 Tn
      (fun r => Rg b st ri ro 0 b.n r ∧ r 3#5 = wv b.n))
    {c1 c2 : State} {ps1 ps2 : PState} {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
    {pb stk1 stk2 : List (BitVec 8)}
    (g1 : c1.status = .Running) (g2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (hpb : PbOk b.pl b.kp pb) (l1 : stk1.length = 112) (l2 : stk2.length = 112)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 (A b.pl G 0) r01 b.sp ps1 m1 v1)
      (mkS c2 (A b.pl G 0) r02 b.sp ps2 m2 v2) := by
  have efp : b.sp + 18446744073709551504#64 = b.fp := by
    simp only [Pm.fp, hN]; bv_omega
  have hal : (b.sp &&& 0b1111#64) = 0#64 := by
    have : b.sp = b.fp + BitVec.ofNat 64 112 := by simp only [Pm.fp, hN]; bv_omega
    rw [al16_iff, this, BitVec.toNat_add]
    have := (al16_iff b.fp).mp T.al
    simp only [BitVec.toNat_ofNat]; omega
  have z0 : b.fp + BitVec.ofNat 64 0 = b.fp := BitVec.add_zero _
  refine go T C 0 (ex_hint _) (ex_hint _) (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  -- stp x29, x30, [sp, #-112]!
  have P1 := M1.storePair 0 (by omega) (r01 29#5) (r01 30#5)
  have P2 := M2.storePair 0 (by omega) (r02 29#5) (r02 30#5)
  rw [z0] at P1 P2
  refine go T C 1 (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 18446744073709551504#64 hal
      (by rw [efp]; exact P1.1) (by rw [efp]; exact P1.2.1))
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 18446744073709551504#64 hal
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
  refine go T C 2 (ex_add_gpr_sp 29#5 (by decide) 0#12) (ex_add_gpr_sp 29#5 (by decide) 0#12)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  -- stp x19, x20, [sp, #16]
  have Q1 := M1.storePair 16 (by omega) (r01 19#5) (r01 20#5)
  have Q2 := M2.storePair 16 (by omega) (r02 19#5) (r02 20#5)
  refine go T C 3 (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 16#64 T.al
      (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 16#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1b := slots2 k1 16 (r01 19#5) (r01 20#5) (by omega)
  have S2b := slots2 k2 16 (r02 19#5) (r02 20#5) (by omega)
  dsimp only at S1b S2b
  generalize splice (splice k1 16 (unpack64 (r01 19#5))) (16 + 8) (unpack64 (r01 20#5)) = k1b
    at M1 S1b
  generalize splice (splice k2 16 (unpack64 (r02 19#5))) (16 + 8) (unpack64 (r02 20#5)) = k2b
    at M2 S2b
  generalize Memory.write64 (Memory.write64 n1 (b.fp + BitVec.ofNat 64 16) (r01 19#5))
    (b.fp + BitVec.ofNat 64 16 + 8#64) (r01 20#5) = n1b at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2 (b.fp + BitVec.ofNat 64 16) (r02 19#5))
    (b.fp + BitVec.ofNat 64 16 + 8#64) (r02 20#5) = n2b at M2 C2 ⊢
  refine go T C 4 (ex_mov 19#5 0#5 (by decide) (by decide))
    (ex_mov 19#5 0#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a10, a20]
  -- stp x21, x22, [sp, #32]
  have Q1 := M1.storePair 32 (by omega) (r01 21#5) (r01 22#5)
  have Q2 := M2.storePair 32 (by omega) (r02 21#5) (r02 22#5)
  refine go T C 5 (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 32#64 T.al
      (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 32#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1c := slots2 k1b 32 (r01 21#5) (r01 22#5) (by omega)
  have S2c := slots2 k2b 32 (r02 21#5) (r02 22#5) (by omega)
  dsimp only at S1c S2c
  generalize splice (splice k1b 32 (unpack64 (r01 21#5))) (32 + 8) (unpack64 (r01 22#5)) = k1c
    at M1 S1c
  generalize splice (splice k2b 32 (unpack64 (r02 21#5))) (32 + 8) (unpack64 (r02 22#5)) = k2c
    at M2 S2c
  generalize Memory.write64 (Memory.write64 n1b (b.fp + BitVec.ofNat 64 32) (r01 21#5))
    (b.fp + BitVec.ofNat 64 32 + 8#64) (r01 22#5) = n1c at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2b (b.fp + BitVec.ofNat 64 32) (r02 21#5))
    (b.fp + BitVec.ofNat 64 32 + 8#64) (r02 22#5) = n2c at M2 C2 ⊢
  have nr : ri ≠ 31#5 ∧ ro ≠ 31#5 := by
    rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine go T C 6 (ex_mov ri 1#5 nr.1 (by decide)) (ex_mov ri 1#5 nr.1 (by decide))
    (by simp [leakedValues]) d6 g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a11, a21]
  refine go T C 7 (ex_orr_imm_xzr 1#5 (by decide) 68719476704#64)
    (ex_orr_imm_xzr 1#5 (by decide) 68719476704#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  -- stp x25, x26, [sp, #64]
  have Q1 := M1.storePair 64 (by omega) (r01 25#5) (r01 26#5)
  have Q2 := M2.storePair 64 (by omega) (r02 25#5) (r02 26#5)
  have e25 : ∀ (r : BitVec 5 → BitVec 64) (x y z : BitVec 64),
      (upd (upd (upd r 19#5 x) ri y) 1#5 z) 25#5 = r 25#5 ∧
      (upd (upd (upd r 19#5 x) ri y) 1#5 z) 26#5 = r 26#5 := by
    intro r x y z
    rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have u1 : ∀ (r : BitVec 5 → BitVec 64), upd (upd (upd (upd r 29#5
      (b.fp + (0#12).zeroExtend 64)) 19#5 b.c) ri b.inp) 1#5 68719476704#64 25#5 = r 25#5 ∧
      upd (upd (upd (upd r 29#5 (b.fp + (0#12).zeroExtend 64)) 19#5 b.c) ri b.inp) 1#5
        68719476704#64 26#5 = r 26#5 := by
    intro r
    have := e25 (upd r 29#5 (b.fp + (0#12).zeroExtend 64)) b.c b.inp 68719476704#64
    exact ⟨this.1.trans (by simp), this.2.trans (by simp)⟩
  refine go T C 8 (ex_stp64_sp 25#5 26#5 (by decide) (by decide) 64#64 T.al
      (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 25#5 26#5 (by decide) (by decide) 64#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, (u1 r01).1, (u1 r01).2, (u1 r02).1, (u1 r02).2] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1d := slots2 k1c 64 (r01 25#5) (r01 26#5) (by omega)
  have S2d := slots2 k2c 64 (r02 25#5) (r02 26#5) (by omega)
  dsimp only at S1d S2d
  generalize splice (splice k1c 64 (unpack64 (r01 25#5))) (64 + 8) (unpack64 (r01 26#5)) = k1d
    at M1 S1d
  generalize splice (splice k2c 64 (unpack64 (r02 25#5))) (64 + 8) (unpack64 (r02 26#5)) = k2d
    at M2 S2d
  generalize Memory.write64 (Memory.write64 n1c (b.fp + BitVec.ofNat 64 64) (r01 25#5))
    (b.fp + BitVec.ofNat 64 64 + 8#64) (r01 26#5) = n1d at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2c (b.fp + BitVec.ofNat 64 64) (r02 25#5))
    (b.fp + BitVec.ofNat 64 64 + 8#64) (r02 26#5) = n2d at M2 C2 ⊢
  have SB1 : SavedB k1d r01 := by
    obtain ⟨la, a0, a8, -⟩ := S1a
    obtain ⟨lb, b0, b8, kb⟩ := S1b
    obtain ⟨lc, c0, c8, kc⟩ := S1c
    obtain ⟨ld, d0, d8, kd⟩ := S1d
    exact ⟨by omega, kd _ _ (by omega) (kc _ _ (by omega) (kb _ _ (by omega) a0)),
      kd _ _ (by omega) (kc _ _ (by omega) (kb _ _ (by omega) a8)),
      kd _ _ (by omega) (kc _ _ (by omega) b0), kd _ _ (by omega) (kc _ _ (by omega) b8),
      kd _ _ (by omega) c0, kd _ _ (by omega) c8, d0, d8⟩
  have SB2 : SavedB k2d r02 := by
    obtain ⟨la, a0, a8, -⟩ := S2a
    obtain ⟨lb, b0, b8, kb⟩ := S2b
    obtain ⟨lc, c0, c8, kc⟩ := S2c
    obtain ⟨ld, d0, d8, kd⟩ := S2d
    exact ⟨by omega, kd _ _ (by omega) (kc _ _ (by omega) (kb _ _ (by omega) a0)),
      kd _ _ (by omega) (kc _ _ (by omega) (kb _ _ (by omega) a8)),
      kd _ _ (by omega) (kc _ _ (by omega) b0), kd _ _ (by omega) (kc _ _ (by omega) b8),
      kd _ _ (by omega) c0, kd _ _ (by omega) c8, d0, d8⟩
  clear S1a S1b S1c S1d S2a S2b S2c S2d
  -- the registers so far
  have regs : ∀ (r : BitVec 5 → BitVec 64), r 0#5 = b.c → r 3#5 = wv b.n → r 4#5 = st →
      r 2#5 = b.out →
      ∀ t, t = upd (upd (upd (upd r 29#5 (b.fp + (0#12).zeroExtend 64)) 19#5 b.c) ri b.inp) 1#5
        68719476704#64 →
      t 0#5 = b.c ∧ t 19#5 = b.c ∧ t ri = b.inp ∧ t 1#5 = 68719476704#64 ∧ t 3#5 = wv b.n ∧
        t 4#5 = st ∧ t 2#5 = b.out ∧
        ∀ j : BitVec 5, j = 23#5 ∨ j = 24#5 ∨ j = 27#5 ∨ j = 28#5 → t j = r j := by
    intro r h0 h3 h4 h2 t ht
    subst ht
    rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by simp [h0], by simp, by simp, by simp, by simp [h3], by simp [h4],
        by simp [h2], fun j hj => ?_⟩ <;> rcases hj with rfl | rfl | rfl | rfl <;> simp
  have R1 := regs r01 a10 a13 a14 a12 _ rfl
  have R2 := regs r02 a20 a23 a24 a22 _ rfl
  generalize upd (upd (upd (upd r01 29#5 (b.fp + (0#12).zeroExtend 64)) 19#5 b.c) ri b.inp) 1#5
    68719476704#64 = t1 at R1 ⊢
  generalize upd (upd (upd (upd r02 29#5 (b.fp + (0#12).zeroExtend 64)) 19#5 b.c) ri b.inp) 1#5
    68719476704#64 = t2 at R2 ⊢
  obtain ⟨x0, x19, xi, x1, x3, x4, x2, xk⟩ := R1
  obtain ⟨y0, y19, yi, y1, y3, y4, y2, yk⟩ := R2
  have L1 := M1.pubR64 56 8 (by omega)
  have L2 := M2.pubR64 56 8 (by omega)
  have V1 : n1d.read64 (b.c + 56#64) = BitVec.ofNat 64 (uAt 8 pb 8) := by
    rw [← L1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have V2 : n2d.read64 (b.c + 56#64) = BitVec.ofNat 64 (uAt 8 pb 8) := by
    rw [← L2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine go T C 9 (ex_ldr64_gpr 0#5 0#5 (by decide) (by decide) 56#64 (by rw [x0]; exact L1.1))
    (ex_ldr64_gpr 0#5 0#5 (by decide) (by decide) 56#64 (by rw [y0]; exact L2.1))
    (by simp [leakedValues, evalAddrMode, x0, y0]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, x0, y0, V1, V2]
  generalize BitVec.ofNat 64 (uAt 8 pb 8) = Ln
  have K1 := M1.keyPtr hpb
  have K2 := M2.keyPtr hpb
  refine go T C 10 (ex_ldr64_gpr 26#5 19#5 (by decide) (by decide) 392#64
      (by simp [x19]; exact K1.1))
    (ex_ldr64_gpr 26#5 19#5 (by decide) (by decide) 392#64 (by simp [y19]; exact K2.1))
    (by simp [leakedValues, evalAddrMode, x19, y19]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, x19, y19, K1.2, K2.2]
  refine go T C 11 (ex_adds 0#5 0#5 3#5 (by decide) (by decide) (by decide))
    (ex_adds 0#5 0#5 3#5 (by decide) (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2
    C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, x3, y3]
  refine go T C 12 (ex_ccmp 0#5 1#5 (by decide) (by decide) 2#4 .CC)
    (ex_ccmp 0#5 1#5 (by decide) (by decide) 2#4 .CC) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, x1, y1]
  refine go T C 13 (ex_bcond .HI o13) (ex_bcond .HI o13) (by simp [leakedValues]) d13 g1 g2 C1 C2
    (fun _ _ => ?_)
  have chk := @len_check Ln (wv b.n) 68719476704#64
  generalize (if ConditionHolds .CC (AddWithCarry64 Ln (wv b.n) false).2 = true then
      (AddWithCarry64 (AddWithCarry64 Ln (wv b.n) false).1 (~~~68719476704#64) true).2
    else PState.ofBits4 2#4) = fl at chk ⊢
  generalize (AddWithCarry64 Ln (wv b.n) false).1 = sum0
  by_cases hhi : ConditionHolds .HI fl = true
  · -- the length check fails
    rw [if_pos hhi, show A b.pl G 13 + o13 = A b.pl Ge 0 from j13]
    refine go T CE 0 (ex_movn32 0#5 (by decide)) (ex_movn32 0#5 (by decide))
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T CE 1 (ex_b oe) (ex_b oe) (by simp [leakedValues]) de g1 g2 C1 C2 (fun _ _ => ?_)
    rw [show A b.pl Ge (0 + 1) + oe = A b.pl Gb 0 from je]
    refine epiB T hN CB hlr1 hlr2 fin g1 g2 C1 C2 (by simp) ?_ ?_ hpb SB1 SB2 M1 M2
    · simp [xk 23#5 (by decide), xk 24#5 (by decide), xk 27#5 (by decide),
        xk 28#5 (by decide)]
    · simp [yk 23#5 (by decide), yk 24#5 (by decide), yk 27#5 (by decide),
        yk 28#5 (by decide)]
  rw [if_neg hhi, A4]
  have small : b.n ≤ 2 ^ 36 := by
    have := chk hhi
    rw [wv_toNat hn, show (68719476704#64).toNat = 68719476704 from rfl] at this
    omega
  -- stp x23, x24, [sp, #48]
  have u3 : ∀ (r t : BitVec 5 → BitVec 64) (x y : BitVec 64),
      (∀ j : BitVec 5, j = 23#5 ∨ j = 24#5 ∨ j = 27#5 ∨ j = 28#5 → t j = r j) →
      upd (upd (upd t 0#5 x) 26#5 y) 0#5 sum0 23#5 = r 23#5 ∧
      upd (upd (upd t 0#5 x) 26#5 y) 0#5 sum0 24#5 = r 24#5 := by
    intro r t x y h
    exact ⟨by simp [h 23#5 (by decide)], by simp [h 24#5 (by decide)]⟩
  have Q1 := M1.storePair 48 (by have := SB1.len; omega) (r01 23#5) (r01 24#5)
  have Q2 := M2.storePair 48 (by have := SB2.len; omega) (r02 23#5) (r02 24#5)
  refine go T C 14 (ex_stp64_sp 23#5 24#5 (by decide) (by decide) 48#64 T.al
      (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 23#5 24#5 (by decide) (by decide) 48#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, (u3 r01 t1 _ _ xk).1, (u3 r01 t1 _ _ xk).2, (u3 r02 t2 _ _ yk).1,
    (u3 r02 t2 _ _ yk).2] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1e := slots2 k1d 48 (r01 23#5) (r01 24#5) (by have := SB1.len; omega)
  have S2e := slots2 k2d 48 (r02 23#5) (r02 24#5) (by have := SB2.len; omega)
  dsimp only at S1e S2e
  generalize splice (splice k1d 48 (unpack64 (r01 23#5))) (48 + 8) (unpack64 (r01 24#5)) = k1e
    at M1 S1e
  generalize splice (splice k2d 48 (unpack64 (r02 23#5))) (48 + 8) (unpack64 (r02 24#5)) = k2e
    at M2 S2e
  generalize Memory.write64 (Memory.write64 n1d (b.fp + BitVec.ofNat 64 48) (r01 23#5))
    (b.fp + BitVec.ofNat 64 48 + 8#64) (r01 24#5) = n1e at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2d (b.fp + BitVec.ofNat 64 48) (r02 23#5))
    (b.fp + BitVec.ofNat 64 48 + 8#64) (r02 24#5) = n2e at M2 C2 ⊢
  refine go T C 15 (ex_mov 20#5 3#5 (by decide) (by decide))
    (ex_mov 20#5 3#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, x3, y3]
  refine go T C 16 (ex_mov ro 2#5 nr.2 (by decide)) (ex_mov ro 2#5 nr.2 (by decide))
    (by simp [leakedValues]) d16 g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  -- stp x27, x28, [sp, #80]
  have u5 : ∀ (r t : BitVec 5 → BitVec 64) (x y z w : BitVec 64),
      (∀ j : BitVec 5, j = 23#5 ∨ j = 24#5 ∨ j = 27#5 ∨ j = 28#5 → t j = r j) →
      upd (upd (upd (upd (upd t 0#5 x) 26#5 y) 0#5 sum0) 20#5 z) ro w 27#5 = r 27#5 ∧
      upd (upd (upd (upd (upd t 0#5 x) 26#5 y) 0#5 sum0) 20#5 z) ro w 28#5 = r 28#5 := by
    intro r t x y z w h
    have ne : (27#5 : BitVec 5) ≠ ro ∧ (28#5 : BitVec 5) ≠ ro := by
      rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact ⟨by simp [ne.1, h 27#5 (by decide)], by simp [ne.2, h 28#5 (by decide)]⟩
  have s2ro : ∀ (t : BitVec 5 → BitVec 64) (x y z : BitVec 64),
      upd (upd (upd (upd t 0#5 x) 26#5 y) 0#5 sum0) 20#5 z 2#5 = t 2#5 := by
    intro t x y z; simp
  have Q1 := M1.storePair 80 (by have := SB1.len; have := S1e.1; omega) (r01 27#5) (r01 28#5)
  have Q2 := M2.storePair 80 (by have := SB2.len; have := S2e.1; omega) (r02 27#5) (r02 28#5)
  refine go T C 17 (ex_stp64_sp 27#5 28#5 (by decide) (by decide) 80#64 T.al
      (by exact Q1.1) (by exact Q1.2.1))
    (ex_stp64_sp 27#5 28#5 (by decide) (by decide) 80#64 T.al (by exact Q2.1) (by exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, (u5 r01 t1 _ _ _ _ xk).1, (u5 r01 t1 _ _ _ _ xk).2,
    (u5 r02 t2 _ _ _ _ yk).1, (u5 r02 t2 _ _ _ _ yk).2] at C1 C2 ⊢
  have M1 := Q1.2.2
  have M2 := Q2.2.2
  have S1f := slots2 k1e 80 (r01 27#5) (r01 28#5) (by have := SB1.len; have := S1e.1; omega)
  have S2f := slots2 k2e 80 (r02 27#5) (r02 28#5) (by have := SB2.len; have := S2e.1; omega)
  dsimp only at S1f S2f
  generalize splice (splice k1e 80 (unpack64 (r01 27#5))) (80 + 8) (unpack64 (r01 28#5)) = k1f
    at M1 S1f
  generalize splice (splice k2e 80 (unpack64 (r02 27#5))) (80 + 8) (unpack64 (r02 28#5)) = k2f
    at M2 S2f
  generalize Memory.write64 (Memory.write64 n1e (b.fp + BitVec.ofNat 64 80) (r01 27#5))
    (b.fp + BitVec.ofNat 64 80 + 8#64) (r01 28#5) = n1f at M1 C1 ⊢
  generalize Memory.write64 (Memory.write64 n2e (b.fp + BitVec.ofNat 64 80) (r02 27#5))
    (b.fp + BitVec.ofNat 64 80 + 8#64) (r02 28#5) = n2f at M2 C2 ⊢
  have SV : ∀ (k e f : List (BitVec 8)) (r : BitVec 5 → BitVec 64), SavedB k r →
      (e.length = k.length ∧ Slot e 48 (r 23#5) ∧ Slot e (48 + 8) (r 24#5) ∧
        ∀ o u, o + 8 ≤ 48 ∨ 48 + 16 ≤ o → Slot k o u → Slot e o u) →
      (f.length = e.length ∧ Slot f 80 (r 27#5) ∧ Slot f (80 + 8) (r 28#5) ∧
        ∀ o u, o + 8 ≤ 80 ∨ 80 + 16 ≤ o → Slot e o u → Slot f o u) → Saved f r := by
    intro k e f r h ⟨le, a, b', ke⟩ ⟨lf, c, d, kf⟩
    have k2 : ∀ o u, o + 8 ≤ 48 ∨ 64 ≤ o → o + 8 ≤ 80 → Slot k o u → Slot f o u :=
      fun o u h1 h2 s => kf _ _ (by omega) (ke _ _ (by omega) s)
    exact ⟨⟨by have := h.len; omega, k2 _ _ (by omega) (by omega) h.s29,
      k2 _ _ (by omega) (by omega) h.s30, k2 _ _ (by omega) (by omega) h.s19,
      k2 _ _ (by omega) (by omega) h.s20, k2 _ _ (by omega) (by omega) h.s21,
      k2 _ _ (by omega) (by omega) h.s22, k2 _ _ (by omega) (by omega) h.s25,
      k2 _ _ (by omega) (by omega) h.s26⟩, kf _ _ (by omega) a, kf _ _ (by omega) b', c, d⟩
  have S1 := SV k1d k1e k1f r01 SB1 S1e S1f
  have S2 := SV k2d k2e k2f r02 SB2 S2e S2f
  refine go T C 18 (ex_mov 25#5 4#5 (by decide) (by decide))
    (ex_mov 25#5 4#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  -- the registers from here on
  have regs : ∀ (t : BitVec 5 → BitVec 64) (x : BitVec 64), t 19#5 = b.c → t ri = b.inp →
      t 2#5 = b.out → t 3#5 = wv b.n → t 4#5 = st →
      ∀ u, u = upd (upd (upd (upd (upd (upd t 0#5 x) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n)) ro
        (upd (upd (upd (upd t 0#5 x) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n) 2#5)) 25#5
        (upd (upd (upd (upd (upd t 0#5 x) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n)) ro
          (upd (upd (upd (upd t 0#5 x) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n) 2#5) 4#5) →
      Rg b st ri ro 0 b.n u ∧ u 3#5 = wv b.n ∧ u 19#5 = b.c ∧ u 0#5 = sum0 := by
    intro t x h19 hi h2 h3 h4 u hu
    subst hu
    have z : ∀ p : BitVec 64, p + wv 0 = p := fun p => BitVec.add_zero p
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, small⟩, ?_, ?_, ?_⟩ <;>
      rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h19, hi, h2, h3, h4, z]
  have R1 := regs t1 Ln x19 xi x2 x3 x4 _ rfl
  have R2 := regs t2 Ln y19 yi y2 y3 y4 _ rfl
  generalize upd (upd (upd (upd (upd (upd t1 0#5 Ln) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n)) ro
    (upd (upd (upd (upd t1 0#5 Ln) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n) 2#5)) 25#5
    (upd (upd (upd (upd (upd t1 0#5 Ln) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n)) ro
      (upd (upd (upd (upd t1 0#5 Ln) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n) 2#5) 4#5) = u1
    at R1 ⊢
  generalize upd (upd (upd (upd (upd (upd t2 0#5 Ln) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n)) ro
    (upd (upd (upd (upd t2 0#5 Ln) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n) 2#5)) 25#5
    (upd (upd (upd (upd (upd t2 0#5 Ln) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n)) ro
      (upd (upd (upd (upd t2 0#5 Ln) 26#5 b.kp) 0#5 sum0) 20#5 (wv b.n) 2#5) 4#5) = u2
    at R2 ⊢
  obtain ⟨R1, z13, z19, z10⟩ := R1
  obtain ⟨R2, w13, w19, w10⟩ := R2
  have A1 := M1.pubR32 380 36 (by omega)
  have A2 := M2.pubR32 380 36 (by omega)
  have ha := hpb.ares
  generalize hae : uAt 4 pb 36 = a at A1 A2 ha
  refine go T C 19 (ex_ldrw 1#5 19#5 (by decide) (by decide) 380#64 (by rw [z19]; exact A1.1))
    (ex_ldrw 1#5 19#5 (by decide) (by decide) 380#64 (by rw [w19]; exact A2.1))
    (by simp [leakedValues, evalAddrMode, z19, w19]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, z19, w19, A1.2, A2.2, zext32_ofNat (show a < 2 ^ 32 by omega)]
  have W1 := M1.pubW64 56 8 (by omega)
  have W2 := M2.pubW64 56 8 (by omega)
  refine go T C 20 (ex_str64_gpr 0#5 19#5 (by decide) (by decide) 56#64
      (by simp [z19]; exact W1.1))
    (ex_str64_gpr 0#5 19#5 (by decide) (by decide) 56#64 (by simp [w19]; exact W2.1))
    (by simp [leakedValues, evalAddrMode, z19, w19]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, z19, w19, z10,
    w10] at C1 C2 ⊢
  refine go T C 21 (ex_cbz32 1#5 (by decide) 92#64) (ex_cbz32 1#5 (by decide) 92#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  have R : ∀ (u : BitVec 5 → BitVec 64), Rg b st ri ro 0 b.n u →
      Rg b st ri ro 0 b.n (upd u 1#5 (wv a)) := by
    intro u h
    have ne : ri ≠ 1#5 ∧ ro ≠ 1#5 := by
      rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine h.congr hio (by simp) (by simp) ?_ ?_ (by simp) (by simp)
    · simp [ne.1]
    · simp [ne.2]
  have hpb' := hpb.len64 sum0
  by_cases ha0 : (wv a).truncate 32 = 0#32
  · rw [if_pos ha0, show A b.pl G 21 + 92#64 = Tn from j21]
    exact kNo _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 ⟨R u1 R1, by simp [z13]⟩
      ⟨R u2 R2, by simp [w13]⟩ hpb' S1 S2 (W1.2 sum0) (W2.2 sum0)
  · rw [if_neg ha0, A4]
    exact kAres _ _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 C1 C2 ⟨R u1 R1, by simp [z13]⟩
      ⟨R u2 R2, by simp [w13]⟩ hpb' S1 S2 (W1.2 sum0) (W2.2 sum0)

end AesGcmCtGcm.B
end

section
/-! `CRYPTO_gcm128_decrypt_ctr32`: text offsets `0xf44c`–`0xf72c`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_CRYPTO_gcm128_decrypt_ctr32 : List (BitVec 32) := [0xd503233f#32, 0xa9b97bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0003f3#32, 0xa9025bf5#32,
  0xaa0103f5#32, 0xb27b7be1#32, 0xa9046bf9#32, 0xf9401c00#32, 0xf940c67a#32, 0xab030000#32,
  0xfa413002#32, 0x54001528#32, 0xa90363f7#32, 0xaa0303f4#32, 0xaa0203f6#32, 0xa90573fb#32,
  0xaa0403f9#32, 0xb9417e61#32, 0xf9001e60#32, 0x340002e1#32, 0xb5000fe3#32, 0xf940ba62#32,
  0x91018261#32, 0x91010260#32, 0xd63f0040#32, 0xb9017e7f#32, 0xa94363f7#32, 0x52800000#32,
  0xa94573fb#32, 0xa94153f3#32, 0xa9425bf5#32, 0xa9446bf9#32, 0xa8c77bfd#32, 0xd50323bf#32,
  0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800010#32,
  0xd2800011#32, 0xd65f03c0#32, 0xb9417a63#32, 0xb9400e78#32, 0x72000c77#32, 0x5ac00b18#32,
  0x54000f80#32, 0xb4000fd4#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0x8b234261#32,
  0x384016a0#32, 0x8b374262#32, 0x110006f7#32, 0xd1000694#32, 0x72000ef7#32, 0x39064020#32,
  0x11000463#32, 0xfa401a84#32, 0x39404041#32, 0x4a010000#32, 0x380016c0#32, 0x54fffe81#32,
  0x35000db7#32, 0xf940b664#32, 0x91064262#32, 0x91018261#32, 0x91010260#32, 0xd63f0080#32,
  0x9101827c#32, 0x9101027b#32, 0xf12ffe9f#32, 0x540002c9#32, 0xd503201f#32, 0xf940b664#32,
  0xaa1503e2#32, 0xaa1c03e1#32, 0xaa1b03e0#32, 0xd2818003#32, 0x11030318#32, 0xd63f0080#32,
  0xd1300294#32, 0xaa1503e0#32, 0xaa1603e1#32, 0xaa1303e4#32, 0xaa1a03e3#32, 0xd2801802#32,
  0xd63f0320#32, 0x5ac00b00#32, 0xb9000e60#32, 0x913002d6#32, 0x913002b5#32, 0xf12ffe9f#32,
  0x54fffda8#32, 0xf27cee85#32, 0x54000361#32, 0xb4000314#32, 0xf940c263#32, 0x91004279#32,
  0xaa1903e1#32, 0xaa1303e0#32, 0xaa1a03e2#32, 0x11000718#32, 0xd63f0060#32, 0xd1000681#32,
  0xd2800000#32, 0x5ac00b18#32, 0xb9000e78#32, 0x0b0002e3#32, 0x38606aa2#32, 0x8b030263#32,
  0x39064062#32, 0x38606b23#32, 0x4a030042#32, 0x38206ac2#32, 0x91000400#32, 0xeb14001f#32,
  0x54fffee1#32, 0x110006f7#32, 0x0b0102f7#32, 0xb9017a77#32, 0x17ffffa0#32, 0x9101827c#32,
  0x9101027b#32, 0xf940b664#32, 0xaa0503e3#32, 0xaa1b03e0#32, 0xaa1503e2#32, 0xd344fe9b#32,
  0xaa1c03e1#32, 0xf90037e5#32, 0xd63f0080#32, 0xaa1503e0#32, 0xaa1603e1#32, 0xaa1303e4#32,
  0xaa1a03e3#32, 0xaa1b03e2#32, 0xd63f0320#32, 0xf94037e5#32, 0x0b1b0318#32, 0x5ac00b00#32,
  0x8b0502d6#32, 0x8b0502b5#32, 0xcb050294#32, 0xb9000e60#32, 0x17ffffcf#32, 0xa9441664#32,
  0x52800020#32, 0x52800203#32, 0xa9047e7f#32, 0xb9400e78#32, 0xb9017e7f#32, 0xa9191664#32,
  0x5ac00b18#32, 0x7100001f#32, 0xfa4f1a80#32, 0x54000249#32, 0xf940b664#32, 0x9101827c#32,
  0x9101027b#32, 0x2a0303e3#32, 0xaa1c03e1#32, 0xaa1b03e0#32, 0x91064262#32, 0xd63f0080#32,
  0xf12ffe9f#32, 0x54000149#32, 0x52800017#32, 0x17ffffa2#32, 0x7100007f#32, 0x1a9f07e0#32,
  0x17ffffef#32, 0xb9017a63#32, 0x17ffff6c#32, 0x2a0303f7#32, 0x17ffff96#32, 0x927cee85#32,
  0x52800017#32, 0x17ffffca#32, 0x12800000#32, 0x17ffff68#32]

theorem s_CRYPTO_gcm128_decrypt_ctr32 : Slice 0xf44c w_CRYPTO_gcm128_decrypt_ctr32 := by unfold Slice w_CRYPTO_gcm128_decrypt_ctr32; decide +kernel

end AesGcmCtFw
end

section
/-! # `CRYPTO_gcm128_decrypt_ctr32`: its loops -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.Dctr

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.B
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem code : Cd 0xf44c w_CRYPTO_gcm128_decrypt_ctr32 :=
  ⟨s_CRYPTO_gcm128_decrypt_ctr32, by decide, by decide +kernel, by decide +kernel⟩

section
variable {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop}
  {r01 r02 : BitVec 5 → BitVec 64} {st : BitVec 64}

set_option maxHeartbeats 1000000 in
/-- The first byte loop (indices 53–65). -/
theorem headLoop (T : Two b s1 s2 stop₁ stop₂) (m : Nat) (hm : m < 48)
    (kEnd : ∀ i, i < b.n → m % 16 + i < 16 → Cont b s1 s2 stop₁ stop₂ r01 r02
      (A b.pl 0xf44c 66) (PHeadEnd b st 21#5 22#5 (i + 1) (b.n - (i + 1)) (m + i + 1)
        ((m % 16 + i + 1) % 16))) :
    ∀ left i, i + left = b.n → 0 < left → m % 16 + i < 16 →
      Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 53)
        (PHead b st 21#5 22#5 m i left) := by
  intro left
  induction left with
  | zero => intro i _ h; omega
  | succ left ih =>
    intro i hi _ hq c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2
      M1 M2
    obtain ⟨h1, a3, a23⟩ := h1
    obtain ⟨h2, b3, b23⟩ := h2
    have small := h1.small
    have hio : IO22 21#5 22#5 := Or.inr ⟨rfl, rfl⟩
    have hmq : m + i < 48 := by omega
    have z32 : ∀ x : Nat, x < 2 ^ 32 → ((wv x).truncate 32).zeroExtend 64 = wv x := fun x h => by
      rw [wv_trunc h, zext32_ofNat h]
    have I1 := M1.inRead T.ok1 i 1 (by omega)
    have I2 := M2.inRead T.ok2 i 1 (by omega)
    have x21 : r1 21#5 = b.inp + wv i := h1.inp
    have y21 : r2 21#5 = b.inp + wv i := h2.inp
    have x22 : r1 22#5 = b.out + wv i := h1.out
    have y22 : r2 22#5 = b.out + wv i := h2.out
    refine go T code 53 (ex_addext 1#5 19#5 3#5 (by decide) (by decide) (by decide))
      (ex_addext 1#5 19#5 3#5 (by decide) (by decide) (by decide)) (by simp [leakedValues]) rfl
      g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, h1.c, h2.c, a3, b3, z32 (m + i) (by omega)]
    refine go T code 54 (ex_ldrb_post 0#5 21#5 (by decide) (by decide) (by decide) 1#64
        (by simp [x21]; exact I1))
      (ex_ldrb_post 0#5 21#5 (by decide) (by decide) (by decide) 1#64 (by simp [y21]; exact I2))
      (by simp [leakedValues, evalAddrMode, x21, y21]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 55 (ex_addext 2#5 19#5 23#5 (by decide) (by decide) (by decide))
      (ex_addext 2#5 19#5 23#5 (by decide) (by decide) (by decide)) (by simp [leakedValues]) rfl
      g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.c, h2.c, a23, b23,
      z32 (m % 16 + i) (by omega)]
    refine go T code 56 (ex_add32_imm 23#5 23#5 (by decide) (by decide) 1#12)
      (ex_add32_imm 23#5 23#5 (by decide) (by decide) 1#12) (by simp [leakedValues]) rfl g1 g2
      C1 C2 (fun _ _ => ?_)
    have e23 : ((wv (m % 16 + i)).truncate 32 + (1#12).zeroExtend 32).zeroExtend 64 =
        wv (m % 16 + i + 1) := by
      rw [show (1#12).zeroExtend 32 = (wv 1).truncate 32 from rfl, wv_add32 (by omega)]
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a23, b23, e23]
    refine go T code 57 (ex_sub_imm 20#5 20#5 (by decide) (by decide) 1#12)
      (ex_sub_imm 20#5 20#5 (by decide) (by decide) 1#12) (by simp [leakedValues]) rfl g1 g2
      C1 C2 (fun _ _ => ?_)
    have e20 : wv (left + 1) - (1#12).zeroExtend 64 = wv left := by
      rw [show (1#12).zeroExtend 64 = wv 1 from rfl, wv_sub (by omega)]; rfl
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.cnt, h2.cnt, e20]
    refine go T code 58 (ex_ands32 23#5 23#5 (by decide) (by decide) 64424509455#64)
      (ex_ands32 23#5 23#5 (by decide) (by decide) 64424509455#64) (by simp [leakedValues]) rfl
      g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false,
      wv_and15 (show m % 16 + i + 1 < 2 ^ 32 by omega),
      zext32_ofNat (show (m % 16 + i + 1) % 16 < 2 ^ 32 by omega)]
    have ex : b.c + wv (m + i) + 400#64 = b.c + BitVec.ofNat 64 (m + i + 400) :=
      add_add_ofNat b.c (m + i) 400
    have W1 := fun v => (M1.ctxW8 (m + i + 400) (by unfold Sec; omega)).2 v
    have W2 := fun v => (M2.ctxW8 (m + i + 400) (by unfold Sec; omega)).2 v
    refine go T code 59 (ex_strb_off 0#5 1#5 (by decide) (by decide) 400#64
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ex]
            exact (M1.ctxW8 (m + i + 400) (by unfold Sec; omega)).1))
      (ex_strb_off 0#5 1#5 (by decide) (by decide) 400#64
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ex]
            exact (M2.ctxW8 (m + i + 400) (by unfold Sec; omega)).1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, ex] at C1 C2 ⊢
    refine go T code 60 (ex_add32_imm 3#5 3#5 (by decide) (by decide) 1#12)
      (ex_add32_imm 3#5 3#5 (by decide) (by decide) 1#12) (by simp [leakedValues]) rfl g1 g2
      C1 C2 (fun _ _ => ?_)
    have e3 : ((wv (m + i)).truncate 32 + (1#12).zeroExtend 32).zeroExtend 64 =
        wv (m + i + 1) := by
      rw [show (1#12).zeroExtend 32 = (wv 1).truncate 32 from rfl, wv_add32 (by omega)]
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a3, b3, e3]
    refine go T code 61 (ex_ccmp_imm 20#5 (by decide) 0#5 4#4 .NE)
      (ex_ccmp_imm 20#5 (by decide) 0#5 4#4 .NE) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
    have ek : ∀ x : Nat, b.c + wv x + 16#64 = b.c + BitVec.ofNat 64 (x + 16) := fun x =>
      add_add_ofNat b.c x 16
    refine go T code 62 (ex_ldrb 1#5 2#5 (by decide) (by decide) 16#64
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ek]
            exact (W1 _).ctxRead (m % 16 + i + 16) 1 (by omega)))
      (ex_ldrb 1#5 2#5 (by decide) (by decide) 16#64
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ek]
            exact (W2 _).ctxRead (m % 16 + i + 16) 1 (by omega)))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 63 (ex_eor32 0#5 0#5 1#5 (by decide) (by decide) (by decide))
      (ex_eor32 0#5 0#5 1#5 (by decide) (by decide) (by decide)) (by simp [leakedValues]) rfl
      g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have O1 := fun v => (W1 v).outW8 T.ok1 i (by omega)
    have O2 := fun v => (W2 v).outW8 T.ok2 i (by omega)
    refine go T code 64 (ex_strb_post 0#5 22#5 (by decide) (by decide) 1#64
        (by simp [x22]; exact (O1 _).1))
      (ex_strb_post 0#5 22#5 (by decide) (by decide) 1#64 (by simp [y22]; exact (O2 _).1))
      (by simp [leakedValues, evalAddrMode, x22, y22]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, x22, y22] at C1 C2 ⊢
    refine go T code 65 (ex_bcond .NE 18446744073709551568#64)
      (ex_bcond .NE 18446744073709551568#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    have w0 : (BitVec.ofNat 32 ((m % 16 + i + 1) % 16) ≠ 0#32 ∧ wv left ≠ 0#64) ↔
        ((m % 16 + i + 1) % 16 ≠ 0 ∧ left ≠ 0) := by
      have e1 : BitVec.ofNat 32 ((m % 16 + i + 1) % 16) = 0#32 ↔ (m % 16 + i + 1) % 16 = 0 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp
      have e2 : wv left = 0#64 ↔ left = 0 := by
        rw [← BitVec.toNat_inj, wv_toNat (by omega)]; simp
      rw [Ne, Ne, e1, e2]
    simp only [ne_ands_ccmp, w0, decide_eq_true_eq]
    have R : ∀ (r : BitVec 5 → BitVec 64), Rg b st 21#5 22#5 i (left + 1) r →
        ∀ t : BitVec 5 → BitVec 64, t 19#5 = r 19#5 → t 20#5 = wv left →
          t 21#5 = b.inp + wv i + 1#64 → t 22#5 = b.out + wv i + 1#64 → t 25#5 = r 25#5 →
          t 26#5 = r 26#5 → Rg b st 21#5 22#5 (i + 1) left t := by
      intro r h t a b' c d e f
      exact ⟨a.trans h.c, b', c.trans (add_add_ofNat _ i 1), d.trans (add_add_ofNat _ i 1),
        e.trans h.st, f.trans h.kp, by have := h.sum; omega, h.small⟩
    by_cases hc : (m % 16 + i + 1) % 16 ≠ 0 ∧ left ≠ 0
    · rw [if_pos hc, br _ _ 65 53 18446744073709551568#64 (by decide)]
      have e : (m % 16 + i + 1) % 16 = m % 16 + (i + 1) := by omega
      refine ih (i + 1) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
        ⟨R r1 h1 _ (by simp) (by simp) (by simp [x21]) (by simp [x22]) (by simp) (by simp), ?_, ?_⟩
        ⟨R r2 h2 _ (by simp) (by simp) (by simp [y21]) (by simp [y22]) (by simp) (by simp), ?_, ?_⟩ hpb S1 S2
        ((O1 _).2 _) ((O2 _).2 _)
      · simp [Nat.add_assoc]
      · simp [e]
      · simp [Nat.add_assoc]
      · simp [e]
    · rw [if_neg hc, A4]
      have hi' : i < b.n := by omega
      have eL : b.n - (i + 1) = left := by omega
      refine kEnd i hi' hq _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ?_ ?_ hpb S1 S2
        ((O1 _).2 _) ((O2 _).2 _)
      · rw [eL]
        exact ⟨R r1 h1 _ (by simp) (by simp) (by simp [x21]) (by simp [x22]) (by simp) (by simp), by simp,
          by simp⟩
      · rw [eL]
        exact ⟨R r2 h2 _ (by simp) (by simp) (by simp [y21]) (by simp [y22]) (by simp) (by simp), by simp,
          by simp⟩

set_option maxHeartbeats 1000000 in
/-- The 3072-byte loop (indices 77–96). -/
theorem chunkLoop (T : Two b s1 s2 stop₁ stop₂) (FF : Frames b s1 s2) (hst : Stream b st)
    (kEnd : ∀ k left, left ≤ 3071 → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 97)
      (PE b st 21#5 22#5 k left 0)) :
    ∀ left k, 3071 < left → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 77)
      (PChunk b st 21#5 22#5 k left) := by
  intro left
  induction left using Nat.strong_induction_on with
  | _ left ih =>
    intro k hgt c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
    obtain ⟨h1, a23, a27, a28⟩ := h1
    obtain ⟨h2, b23, b27, b28⟩ := h2
    have small := h1.small
    have sum := h1.sum
    have x21 : r1 21#5 = b.inp + wv k := h1.inp
    have y21 : r2 21#5 = b.inp + wv k := h2.inp
    have x22 : r1 22#5 = b.out + wv k := h1.out
    have y22 : r2 22#5 = b.out + wv k := h2.out
    have P1 := M1.ghashPtr hpb
    have P2 := M2.ghashPtr hpb
    refine go T code 77 (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 360#64
        (by rw [h1.c]; exact P1.1))
      (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 360#64 (by rw [h2.c]; exact P2.1))
      (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4, h1.c, h2.c, P1.2, P2.2]
    refine go T code 78 (ex_mov 2#5 21#5 (by decide) (by decide))
      (ex_mov 2#5 21#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, x21, y21]
    refine go T code 79 (ex_mov 1#5 28#5 (by decide) (by decide))
      (ex_mov 1#5 28#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a28, b28]
    refine go T code 80 (ex_mov 0#5 27#5 (by decide) (by decide))
      (ex_mov 0#5 27#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a27, b27]
    refine go T code 81 (ex_movz64 3#5 (by decide) 3072#16) (ex_movz64 3#5 (by decide) 3072#16)
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 82 (ex_add32_imm 24#5 24#5 (by decide) (by decide) 192#12)
      (ex_add32_imm 24#5 24#5 (by decide) (by decide) 192#12) (by simp [leakedValues]) rfl g1 g2
      C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 83 (ex_blr 4#5 (by decide)) (ex_blr 4#5 (by decide))
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
    refine call_ghashBuf T g1 g2 C1 C2 (ret := A b.pl 0xf44c (83 + 1)) (by simp) (by simp) true
      k 3072 (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      M1 M2 ?_
    intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
    have keep : ∀ (r t : BitVec 5 → BitVec 64) (x y z w u o q : BitVec 64),
        (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
          upd (upd (upd (upd (upd (upd (upd r 4#5 x) 2#5 y) 1#5 z) 0#5 w) 3#5 u) 24#5 q) 30#5 o j) →
        ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 24#5 → t j = r j := by
      intro r t x y z w u o q K j a c h24
      have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
        subst e; omega
      rw [K j a c]
      simp [h24, ne 1#5 (by decide), ne 0#5 (by decide), ne 4#5 (by decide), ne 3#5 (by decide),
        ne 2#5 (by decide), ne 30#5 (by decide)]
    have E1 := keep _ _ _ _ _ _ _ _ _ K1
    have E2 := keep _ _ _ _ _ _ _ _ _ K2
    clear K1 K2
    have a19 : t1 19#5 = b.c := (E1 _ (by decide) (by decide) (by decide)).trans h1.c
    have b19 : t2 19#5 = b.c := (E2 _ (by decide) (by decide) (by decide)).trans h2.c
    have a20 : t1 20#5 = wv left := (E1 _ (by decide) (by decide) (by decide)).trans h1.cnt
    have b20 : t2 20#5 = wv left := (E2 _ (by decide) (by decide) (by decide)).trans h2.cnt
    have a21 : t1 21#5 = b.inp + wv k := (E1 _ (by decide) (by decide) (by decide)).trans x21
    have b21 : t2 21#5 = b.inp + wv k := (E2 _ (by decide) (by decide) (by decide)).trans y21
    have a22 : t1 22#5 = b.out + wv k := (E1 _ (by decide) (by decide) (by decide)).trans x22
    have b22 : t2 22#5 = b.out + wv k := (E2 _ (by decide) (by decide) (by decide)).trans y22
    have a23' : t1 23#5 = wv 0 := (E1 _ (by decide) (by decide) (by decide)).trans a23
    have b23' : t2 23#5 = wv 0 := (E2 _ (by decide) (by decide) (by decide)).trans b23
    have a25 : t1 25#5 = st := (E1 _ (by decide) (by decide) (by decide)).trans h1.st
    have b25 : t2 25#5 = st := (E2 _ (by decide) (by decide) (by decide)).trans h2.st
    have a26 : t1 26#5 = b.kp := (E1 _ (by decide) (by decide) (by decide)).trans h1.kp
    have b26 : t2 26#5 = b.kp := (E2 _ (by decide) (by decide) (by decide)).trans h2.kp
    have a27' : t1 27#5 = b.c + 64#64 := (E1 _ (by decide) (by decide) (by decide)).trans a27
    have b27' : t2 27#5 = b.c + 64#64 := (E2 _ (by decide) (by decide) (by decide)).trans b27
    have a28' : t1 28#5 = b.c + 96#64 := (E1 _ (by decide) (by decide) (by decide)).trans a28
    have b28' : t2 28#5 = b.c + 96#64 := (E2 _ (by decide) (by decide) (by decide)).trans b28
    clear E1 E2
    have e20 : wv left - (3072#12).zeroExtend 64 = wv (left - 3072) := by
      rw [show (3072#12).zeroExtend 64 = wv 3072 from rfl, wv_sub (by omega)]
    refine go T code 84 (ex_sub_imm 20#5 20#5 (by decide) (by decide) 3072#12)
      (ex_sub_imm 20#5 20#5 (by decide) (by decide) 3072#12) (by simp [leakedValues]) rfl g1 g2
      C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a20, b20, e20]
    refine go T code 85 (ex_mov 0#5 21#5 (by decide) (by decide))
      (ex_mov 0#5 21#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a21, b21]
    refine go T code 86 (ex_mov 1#5 22#5 (by decide) (by decide))
      (ex_mov 1#5 22#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a22, b22]
    refine go T code 87 (ex_mov 4#5 19#5 (by decide) (by decide))
      (ex_mov 4#5 19#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a19, b19]
    refine go T code 88 (ex_mov 3#5 26#5 (by decide) (by decide))
      (ex_mov 3#5 26#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a26, b26]
    refine go T code 89 (ex_movz64 2#5 (by decide) 192#16) (ex_movz64 2#5 (by decide) 192#16)
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 90 (ex_blr 25#5 (by decide)) (ex_blr 25#5 (by decide))
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a25, b25]
    obtain ⟨G1, F1⟩ := FF.one
    obtain ⟨G2, F2⟩ := FF.two
    refine call_ctr T hst FF.fp G1 G2 F1 F2 g1 g2 C1 C2 (ret := A b.pl 0xf44c (90 + 1))
      (by simp) (by simp) k 192 (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) M1 M2 ?_
    intro c1 c2 u1 u2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
    have U : ∀ (t u : BitVec 5 → BitVec 64) (x y z w q o : BitVec 64),
        (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → u j =
          upd (upd (upd (upd (upd (upd (upd t 20#5 (wv (left - 3072))) 0#5 x) 1#5 y) 4#5 z) 3#5 w)
            2#5 q) 30#5 o j) →
        ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → u j = upd t 20#5 (wv (left - 3072)) j := by
      intro t u x y z w q o K j a c
      have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
        subst e; omega
      rw [K j a c]
      simp [ne 1#5 (by decide), ne 0#5 (by decide), ne 4#5 (by decide), ne 3#5 (by decide),
        ne 2#5 (by decide), ne 30#5 (by decide)]
    have F1' := U _ _ _ _ _ _ _ _ K1
    have F2' := U _ _ _ _ _ _ _ _ K2
    clear K1 K2
    have c19 : u1 19#5 = b.c := (F1' _ (by decide) (by decide)).trans (by simp [a19])
    have d19 : u2 19#5 = b.c := (F2' _ (by decide) (by decide)).trans (by simp [b19])
    have c20 : u1 20#5 = wv (left - 3072) := (F1' _ (by decide) (by decide)).trans (by simp)
    have d20 : u2 20#5 = wv (left - 3072) := (F2' _ (by decide) (by decide)).trans (by simp)
    have c21 : u1 21#5 = b.inp + wv k := (F1' _ (by decide) (by decide)).trans (by simp [a21])
    have d21 : u2 21#5 = b.inp + wv k := (F2' _ (by decide) (by decide)).trans (by simp [b21])
    have c22 : u1 22#5 = b.out + wv k := (F1' _ (by decide) (by decide)).trans (by simp [a22])
    have d22 : u2 22#5 = b.out + wv k := (F2' _ (by decide) (by decide)).trans (by simp [b22])
    have c23 : u1 23#5 = wv 0 := (F1' _ (by decide) (by decide)).trans (by simp [a23'])
    have d23 : u2 23#5 = wv 0 := (F2' _ (by decide) (by decide)).trans (by simp [b23'])
    have c25 : u1 25#5 = st := (F1' _ (by decide) (by decide)).trans (by simp [a25])
    have d25 : u2 25#5 = st := (F2' _ (by decide) (by decide)).trans (by simp [b25])
    have c26 : u1 26#5 = b.kp := (F1' _ (by decide) (by decide)).trans (by simp [a26])
    have d26 : u2 26#5 = b.kp := (F2' _ (by decide) (by decide)).trans (by simp [b26])
    have c27 : u1 27#5 = b.c + 64#64 := (F1' _ (by decide) (by decide)).trans (by simp [a27'])
    have d27 : u2 27#5 = b.c + 64#64 := (F2' _ (by decide) (by decide)).trans (by simp [b27'])
    have c28 : u1 28#5 = b.c + 96#64 := (F1' _ (by decide) (by decide)).trans (by simp [a28'])
    have d28 : u2 28#5 = b.c + 96#64 := (F2' _ (by decide) (by decide)).trans (by simp [b28'])
    clear F1' F2'
    refine go T code 91 (ex_rev32 0#5 24#5 (by decide) (by decide))
      (ex_rev32 0#5 24#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    rw [A4]
    have W1 := M1.ctxW32 12 (by unfold Sec; omega)
    have W2 := M2.ctxW32 12 (by unfold Sec; omega)
    refine go T code 92 (ex_strw 0#5 19#5 (by decide) (by decide) 12#64
        (by simp [c19]; exact W1.1))
      (ex_strw 0#5 19#5 (by decide) (by decide) 12#64 (by simp [d19]; exact W2.1))
      (by simp [leakedValues, evalAddrMode, c19, d19]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, c19, d19]
      at C1 C2 ⊢
    have eP : ∀ p : BitVec 64, p + wv k + (3072#12).zeroExtend 64 = p + wv (k + 3072) :=
      fun p => add_add_ofNat p k 3072
    refine go T code 93 (ex_add_imm 22#5 22#5 (by decide) (by decide) 3072#12)
      (ex_add_imm 22#5 22#5 (by decide) (by decide) 3072#12) (by simp [leakedValues]) rfl g1 g2
      C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, c22, d22, eP]
    refine go T code 94 (ex_add_imm 21#5 21#5 (by decide) (by decide) 3072#12)
      (ex_add_imm 21#5 21#5 (by decide) (by decide) 3072#12) (by simp [leakedValues]) rfl g1 g2
      C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, c21, d21, eP]
    have R : ∀ (u : BitVec 5 → BitVec 64) (x : BitVec 64), u 19#5 = b.c →
        u 20#5 = wv (left - 3072) → u 25#5 = st → u 26#5 = b.kp → u 23#5 = wv 0 →
        u 27#5 = b.c + 64#64 → u 28#5 = b.c + 96#64 →
        PChunk b st 21#5 22#5 (k + 3072) (left - 3072)
          (upd (upd (upd u 0#5 x) 22#5 (b.out + wv (k + 3072))) 21#5 (b.inp + wv (k + 3072))) := by
      intro u x a b' e f gg h i
      exact ⟨⟨by simp [a], by simp [b'], by simp, by simp, by simp [e], by simp [f],
        by omega, small⟩, by simp [gg], by simp [h], by simp [i]⟩
    have Q1 := R u1 (((rev32_64 (((u1 24#5).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64)
      c19 c20 c25 c26 c23 c27 c28
    have Q2 := R u2 (((rev32_64 (((u2 24#5).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64)
      d19 d20 d25 d26 d23 d27 d28
    generalize (upd (upd (upd u1 0#5 (((rev32_64 (((u1 24#5).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64)) 22#5 (b.out + wv (k + 3072))) 21#5 (b.inp + wv (k + 3072))) = w1 at Q1 ⊢
    generalize (upd (upd (upd u2 0#5 (((rev32_64 (((u2 24#5).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64)) 22#5 (b.out + wv (k + 3072))) 21#5 (b.inp + wv (k + 3072))) = w2 at Q2 ⊢
    replace M1 := W1.2 (((rev32_64 (((u1 24#5).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64 |>.truncate 32)
    replace M2 := W2.2 (((rev32_64 (((u2 24#5).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64 |>.truncate 32)
    refine go T code 95 (ex_cmp_imm 20#5 (by decide) 3071#12)
      (ex_cmp_imm 20#5 (by decide) 3071#12) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    rw [A4, Q1.1.cnt, Q2.1.cnt]
    refine go T code 96 (ex_bcond .HI 18446744073709551540#64)
      (ex_bcond .HI 18446744073709551540#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    have hl : left - 3072 < 2 ^ 64 := by omega
    simp only [hi_cmp, wv_toNat hl, show ((3071#12).zeroExtend 64).toNat = 3071 from rfl,
      decide_eq_true_eq]
    by_cases h : 3071 < left - 3072
    · rw [if_pos h, br _ _ 96 77 18446744073709551540#64 (by decide)]
      exact ih (left - 3072) (by omega) (k + 3072) h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
        Q1 Q2 hpb S1 S2 M1 M2
    · rw [if_neg h, A4]
      exact kEnd (k + 3072) (left - 3072) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
        ⟨Q1.1, Q1.2.1⟩ ⟨Q2.1, Q2.2.1⟩ hpb S1 S2 M1 M2

set_option maxHeartbeats 1000000 in
/-- The last whole blocks (indices 127–148). -/
theorem bulk (T : Two b s1 s2 stop₁ stop₂) (FF : Frames b s1 s2) (hst : Stream b st)
    (k left : Nat) (h16 : 16 ≤ left)
    (kEnd : ∀ k left, left < 16 → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 99)
      (PE b st 21#5 22#5 k left 0)) :
    Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 127) (PBulk b st 21#5 22#5 k left) := by
  intro c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  obtain ⟨h1, a23, a27, a28, a5⟩ := h1
  obtain ⟨h2, b23, b27, b28, b5⟩ := h2
  have small := h1.small
  have sum := h1.sum
  have x21 : r1 21#5 = b.inp + wv k := h1.inp
  have y21 : r2 21#5 = b.inp + wv k := h2.inp
  have x22 : r1 22#5 = b.out + wv k := h1.out
  have y22 : r2 22#5 = b.out + wv k := h2.out
  have hl : left < 2 ^ 64 := by omega
  have e4 : wv left >>> 4 = wv (left / 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, wv_toNat hl, wv_toNat (by omega), Nat.shiftRight_eq_div_pow]
  generalize hL : 16 * (left / 16) = L at a5 b5
  have L16 : 16 ≤ L := by omega
  have Lm : L % 16 = 0 := by omega
  have Ll : L ≤ left := by omega
  have P1 := M1.ghashPtr hpb
  have P2 := M2.ghashPtr hpb
  refine go T code 127 (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 360#64
      (by rw [h1.c]; exact P1.1))
    (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 360#64 (by rw [h2.c]; exact P2.1))
    (by simp [leakedValues, evalAddrMode, h1.c, h2.c]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4, h1.c, h2.c, P1.2, P2.2]
  refine go T code 128 (ex_mov 3#5 5#5 (by decide) (by decide))
    (ex_mov 3#5 5#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a5, b5]
  refine go T code 129 (ex_mov 0#5 27#5 (by decide) (by decide))
    (ex_mov 0#5 27#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a27, b27]
  refine go T code 130 (ex_mov 2#5 21#5 (by decide) (by decide))
    (ex_mov 2#5 21#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, x21, y21]
  refine go T code 131 (ex_lsr64 27#5 20#5 (by decide) (by decide))
    (ex_lsr64 27#5 20#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, h1.cnt, h2.cnt, e4]
  refine go T code 132 (ex_mov 1#5 28#5 (by decide) (by decide))
    (ex_mov 1#5 28#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a28, b28]
  have l1 := S1.len
  have l2 := S2.len
  have W1 := M1.stkW64 104 (by omega)
  have W2 := M2.stkW64 104 (by omega)
  refine go T code 133 (ex_str64_sp 5#5 (by decide) 104#64 T.al (by exact W1.1))
    (ex_str64_sp 5#5 (by decide) 104#64 T.al (by exact W2.1))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, a5, b5] at C1 C2 ⊢
  have M1 := W1.2 (wv L)
  have M2 := W2.2 (wv L)
  have S1' := S1.spill 104 (w := unpack64 (wv L)) (by omega) (by rw [unpack64_length])
  have S2' := S2.spill 104 (w := unpack64 (wv L)) (by omega) (by rw [unpack64_length])
  have V1 := Slot.same stk1 104 (wv L) (by omega)
  have V2 := Slot.same stk2 104 (wv L) (by omega)
  generalize splice stk1 104 (unpack64 (wv L)) = k1 at M1 S1' V1
  generalize splice stk2 104 (unpack64 (wv L)) = k2 at M2 S2' V2
  generalize Memory.write64 m1 (b.fp + 104#64) (wv L) = q1 at M1 C1 ⊢
  generalize Memory.write64 m2 (b.fp + 104#64) (wv L) = q2 at M2 C2 ⊢
  refine go T code 134 (ex_blr 4#5 (by decide)) (ex_blr 4#5 (by decide))
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false]
  refine call_ghashBuf T g1 g2 C1 C2 (ret := A b.pl 0xf44c (134 + 1)) (by simp) (by simp) true
    k L L16 (by omega) Lm
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    M1 M2 ?_
  intro c1 c2 t1 t2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have keep : ∀ (r t : BitVec 5 → BitVec 64) (x y z w u o q : BitVec 64),
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j =
        upd (upd (upd (upd (upd (upd (upd r 4#5 x) 3#5 y) 0#5 z) 2#5 w) 27#5 q) 1#5 u) 30#5 o j) →
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → t j = upd r 27#5 q j := by
    intro r t x y z w u o q K j a c
    have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    rw [K j a c]
    simp [ne 1#5 (by decide), ne 0#5 (by decide), ne 4#5 (by decide), ne 3#5 (by decide),
      ne 2#5 (by decide), ne 30#5 (by decide)]
  have E1 := keep _ _ _ _ _ _ _ _ _ K1
  have E2 := keep _ _ _ _ _ _ _ _ _ K2
  clear K1 K2
  have a19 : t1 19#5 = b.c := (E1 _ (by decide) (by decide)).trans (by simp [h1.c])
  have b19 : t2 19#5 = b.c := (E2 _ (by decide) (by decide)).trans (by simp [h2.c])
  have a20 : t1 20#5 = wv left := (E1 _ (by decide) (by decide)).trans (by simp [h1.cnt])
  have b20 : t2 20#5 = wv left := (E2 _ (by decide) (by decide)).trans (by simp [h2.cnt])
  have a21 : t1 21#5 = b.inp + wv k := (E1 _ (by decide) (by decide)).trans (by simp [x21])
  have b21 : t2 21#5 = b.inp + wv k := (E2 _ (by decide) (by decide)).trans (by simp [y21])
  have a22 : t1 22#5 = b.out + wv k := (E1 _ (by decide) (by decide)).trans (by simp [x22])
  have b22 : t2 22#5 = b.out + wv k := (E2 _ (by decide) (by decide)).trans (by simp [y22])
  have a23' : t1 23#5 = wv 0 := (E1 _ (by decide) (by decide)).trans (by simp [a23])
  have b23' : t2 23#5 = wv 0 := (E2 _ (by decide) (by decide)).trans (by simp [b23])
  have a25 : t1 25#5 = st := (E1 _ (by decide) (by decide)).trans (by simp [h1.st])
  have b25 : t2 25#5 = st := (E2 _ (by decide) (by decide)).trans (by simp [h2.st])
  have a26 : t1 26#5 = b.kp := (E1 _ (by decide) (by decide)).trans (by simp [h1.kp])
  have b26 : t2 26#5 = b.kp := (E2 _ (by decide) (by decide)).trans (by simp [h2.kp])
  have a27' : t1 27#5 = wv (left / 16) := (E1 _ (by decide) (by decide)).trans (by simp)
  have b27' : t2 27#5 = wv (left / 16) := (E2 _ (by decide) (by decide)).trans (by simp)
  clear E1 E2
  refine go T code 135 (ex_mov 0#5 21#5 (by decide) (by decide))
    (ex_mov 0#5 21#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a21, b21]
  refine go T code 136 (ex_mov 1#5 22#5 (by decide) (by decide))
    (ex_mov 1#5 22#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a22, b22]
  refine go T code 137 (ex_mov 4#5 19#5 (by decide) (by decide))
    (ex_mov 4#5 19#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a19, b19]
  refine go T code 138 (ex_mov 3#5 26#5 (by decide) (by decide))
    (ex_mov 3#5 26#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a26, b26]
  refine go T code 139 (ex_mov 2#5 27#5 (by decide) (by decide))
    (ex_mov 2#5 27#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a27', b27']
  refine go T code 140 (ex_blr 25#5 (by decide)) (ex_blr 25#5 (by decide))
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a25, b25]
  obtain ⟨G1, F1⟩ := FF.one
  obtain ⟨G2, F2⟩ := FF.two
  refine call_ctr T hst FF.fp G1 G2 F1 F2 g1 g2 C1 C2 (ret := A b.pl 0xf44c (140 + 1))
    (by simp) (by simp) k (left / 16) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) M1 M2 ?_
  intro c1 c2 u1 u2 ps1 ps2 m1 m2 v1 v2 g1 g2 C1 C2 K1 K2 M1 M2
  have U : ∀ (t u : BitVec 5 → BitVec 64) (x y z w q o : BitVec 64),
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → u j =
        upd (upd (upd (upd (upd (upd t 0#5 x) 1#5 y) 4#5 z) 3#5 w) 2#5 q) 30#5 o j) →
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → u j = t j := by
    intro t u x y z w q o K j a c
    have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 30 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    rw [K j a c]
    simp [ne 1#5 (by decide), ne 0#5 (by decide), ne 4#5 (by decide), ne 3#5 (by decide),
      ne 2#5 (by decide), ne 30#5 (by decide)]
  have F1' := U _ _ _ _ _ _ _ _ K1
  have F2' := U _ _ _ _ _ _ _ _ K2
  clear K1 K2
  have c19 : u1 19#5 = b.c := (F1' _ (by decide) (by decide)).trans a19
  have d19 : u2 19#5 = b.c := (F2' _ (by decide) (by decide)).trans b19
  have c20 : u1 20#5 = wv left := (F1' _ (by decide) (by decide)).trans a20
  have d20 : u2 20#5 = wv left := (F2' _ (by decide) (by decide)).trans b20
  have c21 : u1 21#5 = b.inp + wv k := (F1' _ (by decide) (by decide)).trans a21
  have d21 : u2 21#5 = b.inp + wv k := (F2' _ (by decide) (by decide)).trans b21
  have c22 : u1 22#5 = b.out + wv k := (F1' _ (by decide) (by decide)).trans a22
  have d22 : u2 22#5 = b.out + wv k := (F2' _ (by decide) (by decide)).trans b22
  have c23 : u1 23#5 = wv 0 := (F1' _ (by decide) (by decide)).trans a23'
  have d23 : u2 23#5 = wv 0 := (F2' _ (by decide) (by decide)).trans b23'
  have c25 : u1 25#5 = st := (F1' _ (by decide) (by decide)).trans a25
  have d25 : u2 25#5 = st := (F2' _ (by decide) (by decide)).trans b25
  have c26 : u1 26#5 = b.kp := (F1' _ (by decide) (by decide)).trans a26
  have d26 : u2 26#5 = b.kp := (F2' _ (by decide) (by decide)).trans b26
  have c27 : u1 27#5 = wv (left / 16) := (F1' _ (by decide) (by decide)).trans a27'
  have d27 : u2 27#5 = wv (left / 16) := (F2' _ (by decide) (by decide)).trans b27'
  clear F1' F2'
  have B1 := M1.stkR64 104 (wv L) (by have := S1'.len; omega) V1
  have B2 := M2.stkR64 104 (wv L) (by have := S2'.len; omega) V2
  have B1' := M1.stkRead 104 8 (by have := S1'.len; omega)
  have B2' := M2.stkRead 104 8 (by have := S2'.len; omega)
  refine go T code 141 (ex_ldr64_sp 5#5 (by decide) 104#64 T.al (by exact B1'))
    (ex_ldr64_sp 5#5 (by decide) 104#64 T.al (by exact B2'))
    (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, B1, B2]
  refine go T code 142 (ex_add32 24#5 24#5 27#5 (by decide) (by decide) (by decide))
    (ex_add32 24#5 24#5 27#5 (by decide) (by decide) (by decide)) (by simp [leakedValues]) rfl
    g1 g2 C1 C2 (fun _ _ => ?_)
  rw [A4]
  refine go T code 143 (ex_rev32 0#5 24#5 (by decide) (by decide))
    (ex_rev32 0#5 24#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
    (fun _ _ => ?_)
  rw [A4]
  have es : ∀ p : BitVec 64, p + wv k + shift64 (wv L) .LSL 0 = p + wv (k + L) := fun p => by
    rw [show shift64 (wv L) .LSL 0 = wv L from BitVec.shiftLeft_zero _]
    exact add_add_ofNat p k L
  refine go T code 144 (ex_add_shift 22#5 22#5 5#5 (by decide) (by decide) (by decide) .LSL 0)
    (ex_add_shift 22#5 22#5 5#5 (by decide) (by decide) (by decide) .LSL 0)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, c22, d22, es]
  refine go T code 145 (ex_add_shift 21#5 21#5 5#5 (by decide) (by decide) (by decide) .LSL 0)
    (ex_add_shift 21#5 21#5 5#5 (by decide) (by decide) (by decide) .LSL 0)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, c21, d21, es]
  have e20 : wv left - shift64 (wv L) .LSL 0 = wv (left - L) := by
    rw [show shift64 (wv L) .LSL 0 = wv L from BitVec.shiftLeft_zero _]
    exact wv_sub Ll
  have e20' : wv left - wv L = wv (left - L) := wv_sub Ll
  refine go T code 146 (ex_sub_shift0 20#5 20#5 5#5 (by decide) (by decide) (by decide))
    (ex_sub_shift0 20#5 20#5 5#5 (by decide) (by decide) (by decide)) (by simp [leakedValues])
    rfl g1 g2 C1 C2 (fun _ _ => ?_)
  simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, c20, d20, e20']
  have X1 := M1.ctxW32 12 (by unfold Sec; omega)
  have X2 := M2.ctxW32 12 (by unfold Sec; omega)
  refine go T code 147 (ex_strw 0#5 19#5 (by decide) (by decide) 12#64
      (by simp [c19]; exact X1.1))
    (ex_strw 0#5 19#5 (by decide) (by decide) 12#64 (by simp [d19]; exact X2.1))
    (by simp [leakedValues, evalAddrMode, c19, d19]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
  simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, c19, d19]
    at C1 C2 ⊢
  refine go T code 148 (ex_b 18446744073709551420#64) (ex_b 18446744073709551420#64)
    (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
  rw [br _ _ (147 + 1) 99 18446744073709551420#64 (by decide)]
  refine kEnd (k + L) (left - L) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2
    ?_ ?_ hpb S1' S2' (X1.2 _) (X2.2 _)
  · exact ⟨⟨by simp [c19], by simp, by simp, by simp, by simp [c25], by simp [c26], by omega,
      small⟩, by simp [c23]⟩
  · exact ⟨⟨by simp [d19], by simp, by simp, by simp, by simp [d25], by simp [d26], by omega,
      small⟩, by simp [d23]⟩

set_option maxHeartbeats 1000000 in
/-- The loop over the last partial block (indices 111–120). -/
theorem tailLoop (T : Two b s1 s2 stop₁ stop₂) (k left m : Nat) (hsum : k + left = b.n)
    (hl : left < 16) (hm : m + left ≤ 48)
    (kEnd : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 121)
      (fun r => r 19#5 = b.c ∧ r 23#5 = wv m ∧ r 1#5 = wv (left - 1))) :
    ∀ d j, j + d = left → 0 < d →
      Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 111) (PTailL b 21#5 22#5 k left m j) := by
  intro d
  induction d with
  | zero => intro j _ h; omega
  | succ d ih =>
    intro j hj _ c1 c2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
    obtain ⟨a19, a20, a21, a22, a25, a0, a1, a23⟩ := h1
    obtain ⟨b19, b20, b21, b22, b25, b0, b1, b23⟩ := h2
    have eI : ∀ p : BitVec 64, p + wv k + wv j = p + wv (k + j) := fun p => add_add_ofNat p k j
    have I1 := M1.inRead T.ok1 (k + j) 1 (by omega)
    have I2 := M2.inRead T.ok2 (k + j) 1 (by omega)
    refine go T code 111 (ex_add32 3#5 23#5 0#5 (by decide) (by decide) (by decide))
      (ex_add32 3#5 23#5 0#5 (by decide) (by decide) (by decide)) (by simp [leakedValues]) rfl
      g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a23, b23, a0, b0,
      wv_add32 (show m + j < 2 ^ 32 by omega)]
    refine go T code 112 (ex_ldrb_reg 2#5 21#5 0#5 (by decide) (by decide) (by decide)
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a21, a0, eI]; exact I1))
      (ex_ldrb_reg 2#5 21#5 0#5 (by decide) (by decide) (by decide)
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b21, b0, eI]; exact I2))
      (by simp [leakedValues, evalAddrMode, a21, a0, b21, b0]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have es : b.c + shift64 (wv (m + j)) .LSL 0 = b.c + wv (m + j) := by
      rw [show shift64 (wv (m + j)) .LSL 0 = wv (m + j) from BitVec.shiftLeft_zero _]
    refine go T code 113 (ex_add_shift 3#5 19#5 3#5 (by decide) (by decide) (by decide) .LSL 0)
      (ex_add_shift 3#5 19#5 3#5 (by decide) (by decide) (by decide) .LSL 0)
      (by simp [leakedValues]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a19, b19, es]
    have eX : b.c + wv (m + j) + 400#64 = b.c + BitVec.ofNat 64 (m + j + 400) :=
      add_add_ofNat b.c (m + j) 400
    have W1 := fun v => (M1.ctxW8 (m + j + 400) (by unfold Sec; omega)).2 v
    have W2 := fun v => (M2.ctxW8 (m + j + 400) (by unfold Sec; omega)).2 v
    refine go T code 114 (ex_strb_off 2#5 3#5 (by decide) (by decide) 400#64
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, eX]
            exact (M1.ctxW8 (m + j + 400) (by unfold Sec; omega)).1))
      (ex_strb_off 2#5 3#5 (by decide) (by decide) 400#64
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, eX]
            exact (M2.ctxW8 (m + j + 400) (by unfold Sec; omega)).1))
      (by simp [leakedValues, evalAddrMode]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, eX] at C1 C2 ⊢
    have eK : b.c + 16#64 + wv j = b.c + BitVec.ofNat 64 (16 + j) := add_add_ofNat b.c 16 j
    refine go T code 115 (ex_ldrb_reg 3#5 25#5 0#5 (by decide) (by decide) (by decide)
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a25, a0, eK]
            exact (W1 _).ctxRead (16 + j) 1 (by omega)))
      (ex_ldrb_reg 3#5 25#5 0#5 (by decide) (by decide) (by decide)
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b25, b0, eK]
            exact (W2 _).ctxRead (16 + j) 1 (by omega)))
      (by simp [leakedValues, evalAddrMode, a25, a0, b25, b0]) rfl g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    refine go T code 116 (ex_eor32 2#5 2#5 3#5 (by decide) (by decide) (by decide))
      (ex_eor32 2#5 2#5 3#5 (by decide) (by decide) (by decide)) (by simp [leakedValues]) rfl
      g1 g2 C1 C2 (fun _ _ => ?_)
    rw [A4]
    have O1 := fun v => (W1 v).outW8 T.ok1 (k + j) (by omega)
    have O2 := fun v => (W2 v).outW8 T.ok2 (k + j) (by omega)
    refine go T code 117 (ex_strb_reg 2#5 22#5 0#5 (by decide) (by decide) (by decide)
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a22, a0, eI]
            exact (O1 _).1))
      (ex_strb_reg 2#5 22#5 0#5 (by decide) (by decide) (by decide)
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, b22, b0, eI]
            exact (O2 _).1))
      (by simp [leakedValues, evalAddrMode, a22, a0, b22, b0]) rfl g1 g2 C1 C2 (fun C1 C2 => ?_)
    simp only [A4, mkS_mem, upd_apply, BitVec.reduceEq, if_true, if_false, a22, b22, a0, b0, eI]
      at C1 C2 ⊢
    have e0 : wv j + (1#12).zeroExtend 64 = wv (j + 1) := wv_add j 1
    refine go T code 118 (ex_add_imm 0#5 0#5 (by decide) (by decide) 1#12)
      (ex_add_imm 0#5 0#5 (by decide) (by decide) 1#12) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a0, b0, e0]
    refine go T code 119 (ex_cmp_reg 0#5 20#5 (by decide) (by decide))
      (ex_cmp_reg 0#5 20#5 (by decide) (by decide)) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    simp only [A4, upd_apply, BitVec.reduceEq, if_true, if_false, a20, b20]
    refine go T code 120 (ex_bcond .NE 18446744073709551580#64)
      (ex_bcond .NE 18446744073709551580#64) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    have ne : wv (j + 1) ≠ wv left ↔ j + 1 ≠ left := by
      rw [Ne, Ne, ← BitVec.toNat_inj, wv_toNat (by omega), wv_toNat (by omega)]
    simp only [ne_cmp, ne, decide_eq_true_eq]
    by_cases h : j + 1 ≠ left
    · rw [if_pos h, br _ _ 120 111 18446744073709551580#64 (by decide)]
      refine ih (j + 1) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ?_ ?_ hpb
        S1 S2 ((O1 _).2 _) ((O2 _).2 _)
      · refine ⟨by simp [a19], by simp [a20], by simp [a21], by simp [a22], by simp [a25],
          by simp, by simp [a1], by simp [a23]⟩
      · refine ⟨by simp [b19], by simp [b20], by simp [b21], by simp [b22], by simp [b25],
          by simp, by simp [b1], by simp [b23]⟩
    · rw [if_neg h, A4]
      refine kEnd _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 ?_ ?_ hpb S1 S2 ((O1 _).2 _)
        ((O2 _).2 _)
      · exact ⟨by simp [a19], by simp [a23], by simp [a1]⟩
      · exact ⟨by simp [b19], by simp [b23], by simp [b1]⟩

end

end AesGcmCtGcm.Dctr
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
/-! # `CRYPTO_gcm128_decrypt_ctr32` is constant-time -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.Dctr

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.B
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- A segment of the function: the words from index `s`. -/
theorem seg (s : Nat) (V : List (BitVec 32)) (hs : s + V.length ≤ 184)
    (hV : (w_CRYPTO_gcm128_decrypt_ctr32.drop s).take V.length = V) {G : Nat}
    (hG : G = 0xf44c + 4 * s) : Cd G V :=
  code.sub s V hG hs hV

set_option maxHeartbeats 1000000 in
/-- The two runs from the entry. -/
theorem walk {b : Pm} {s1 s2 : Sc} {stop₁ stop₂ : State → Prop}
    {r01 r02 : BitVec 5 → BitVec 64} {lr st : BitVec 64} (T : Two b s1 s2 stop₁ stop₂)
    (hN : b.N = 112) (FF : Frames b s1 s2) (hst : Stream b st)
    (hlr1 : r01 30#5 = lr) (hlr2 : r02 30#5 = lr) (fin : Fin b s1 s2 stop₁ stop₂ lr r01 r02)
    (a10 : r01 0#5 = b.c) (a20 : r02 0#5 = b.c) (a11 : r01 1#5 = b.inp) (a21 : r02 1#5 = b.inp)
    (a12 : r01 2#5 = b.out) (a22 : r02 2#5 = b.out) (a13 : r01 3#5 = wv b.n)
    (a23 : r02 3#5 = wv b.n) (a14 : r01 4#5 = st) (a24 : r02 4#5 = st)
    {c1 c2 : State} {ps1 ps2 : PState} {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
    {pb stk1 stk2 : List (BitVec 8)}
    (g1 : c1.status = .Running) (g2 : c2.status = .Running)
    (C1 : (P b.pl b.ex).CodeLoaded m1) (C2 : (P b.pl b.ex).CodeLoaded m2)
    (hpb : PbOk b.pl b.kp pb) (l1 : stk1.length = 112) (l2 : stk2.length = 112)
    (M1 : Mem b s1 pb stk1 m1) (M2 : Mem b s2 pb stk2 m2) :
    ObsEquiv (P b.pl b.ex) arity stop₁ stop₂ (mkS c1 (A b.pl 0xf44c 0) r01 b.sp ps1 m1 v1)
      (mkS c2 (A b.pl 0xf44c 0) r02 b.sp ps2 m2 v2) := by
  have hn : b.n < 2 ^ 64 := T.ok1.nlt
  have hio : IO22 21#5 22#5 := Or.inr ⟨rfl, rfl⟩
  -- the pieces of the code
  have Cent := seg 0 (entW 0xaa0103f5#32 0x54001528#32 0xaa0203f6#32) (by decide) (by rfl)
    (G := 0xf44c) rfl
  have Cerr := seg 182 (errW 0x17ffff68#32) (by decide) (by rfl) (G := 0xf724) rfl
  have CB := seg 31 epiBW (by decide) (by rfl) (G := 0xf4c8) rfl
  have CA := seg 28 epiAW (by decide) (by rfl) (G := 0xf4bc) rfl
  have Cares := seg 22 (aresW 0xb5000fe3#32) (by decide) (by rfl) (G := 0xf4a4) rfl
  have Cpend := seg 149 (pendW 0x17ffffa2#32 0x17ffff6c#32 0x17ffff96#32 0x17ffffca#32)
    (by decide) (by rfl) (G := 0xf6a0) rfl
  have CheadE := seg 44 (headEW 0x54000f80#32 0xb4000fd4#32) (by decide) (by rfl)
    (G := 0xf4fc) rfl
  have CheadH := seg 66 (headHW 0x35000db7#32) (by decide) (by rfl) (G := 0xf554) rfl
  have C70 := seg 72 (s70W 0x540002c9#32) (by decide) (by rfl) (G := 0xf56c) rfl
  have C94 := seg 97 (s94W 0x54000361#32) (by decide) (by rfl) (G := 0xf5d0) rfl
  have C126 := seg 125 bulkPreW (by decide) (by rfl) (G := 0xf640) rfl
  have C96 := seg 99 (tailSW 0xb4000314#32) (by decide) (by rfl) (G := 0xf5d8) rfl
  have Cend := seg 121 (tailEndW 0x17ffffa0#32) (by decide) (by rfl) (G := 0xf630) rfl
  -- the joins, last first
  have epi : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 28) (fun _ => True) :=
    epiA T hN CA CB hlr1 hlr2 fin
  have str123 : ∀ m, m < 48 → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 123)
      (fun r => r 19#5 = b.c ∧ r 23#5 = wv m) := fun m hm =>
    segStr23 T Cend (off := 18446744073709551232#64) rfl
      (jmp _ _ _ _ _ 28 (by decide)) m hm epi
  have str175 : ∀ m, m < 48 → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 175)
      (fun r => r 19#5 = b.c ∧ r 3#5 = wv m) := fun m hm =>
    segHeadStr T Cpend (o2 := 18446744073709551024#64) rfl
      (jmp _ _ _ _ _ 28 (by decide)) m hm epi
  have tail99 : ∀ k left m, m < 48 → m % 16 = 0 → left < 16 →
      Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 99) (PE b st 21#5 22#5 k left m) := by
    intro k left m hm hm16 hl
    refine seg96 T C96 (off := 96#64) rfl (br _ _ 0 24 _ (by decide)) hio k left m
      (str123 m hm) (fun lp hsum => ?_)
    refine tailLoop T k left m hsum hl (by omega) ?_ left 0 (by omega) lp
    exact segTailEnd T Cend (off := 18446744073709551232#64) rfl
      (jmp _ _ _ _ _ 28 (by decide)) m left (by omega) (by omega) epi
  have bulk127 : ∀ k left, 16 ≤ left → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 127)
      (PBulk b st 21#5 22#5 k left) := fun k left h =>
    bulk T FF hst k left h (fun k left h => tail99 k left 0 (by omega) (by omega) h)
  have s97 : ∀ k left m, m < 48 → m % 16 = 0 → (m = 0 ∨ left ≤ 15) →
      Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 97) (PE b st 21#5 22#5 k left m) := by
    intro k left m hm hm16 hmm
    refine seg94 T C94 (off := 108#64) rfl (Tb := A b.pl 0xf640 0)
      (jmp _ _ _ _ _ 0 (by decide)) hio k left m hmm (fun h => ?_)
      (fun h => tail99 k left m hm hm16 h)
    exact segBulkPre T C126 hio k left (bulk127 k left h)
  have chunk : ∀ k left, 3071 < left → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 76)
      (PChunk b st 21#5 22#5 k left) := by
    intro k left h d1 d2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
    refine go T code 76 (ex_nop) (ex_nop) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    rw [A4]
    exact chunkLoop T FF hst (fun k left h => s97 k left 0 (by omega) (by omega) (Or.inl rfl))
      left k h _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have s72 : ∀ k left m, m < 48 → m % 16 = 0 → (m = 0 ∨ left ≤ 15) →
      Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 72) (PE b st 21#5 22#5 k left m) := by
    intro k left m hm hm16 hmm
    exact seg70 T C70 (off := 88#64) rfl (br _ _ 3 25 _ (by decide)) hio k left m hmm
      (fun _ => s97 k left m hm hm16 hmm) (fun h => chunk k left h)
  have chunk77 : ∀ k left, 3071 < left → Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 77)
      (PChunk b st 21#5 22#5 k left) := fun k left h =>
    chunkLoop T FF hst (fun k left h => s97 k left 0 (by omega) (by omega) (Or.inl rfl)) left k h
  have merge : ∀ k left m, m < 48 → m % 16 = 0 →
      Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf6a0 8)
        (fun r => Rg b st 21#5 22#5 k left r ∧ r 3#5 = wv m ∧
          r 0#5 = wv (if m = 0 then 0 else 1)) := by
    intro k left m hm hm16
    exact segMerge T Cpend (o1 := 18446744073709551240#64) (o3 := 18446744073709551192#64)
      (o4 := 18446744073709551400#64) rfl rfl rfl
      (Tc := A b.pl 0xf44c 77) (T70 := A b.pl 0xf44c 72) (Tb := A b.pl 0xf44c 127)
      (jmp _ _ _ _ _ 77 (by decide)) (jmp _ _ _ _ _ 72 (by decide))
      (jmp _ _ _ _ _ 127 (by decide)) hio k left m hm hm16
      (fun h => s72 k left m hm hm16 h) (fun h => chunk77 k left h) (fun h => bulk127 k left h)
  have headH : ∀ k left m q, q < 16 → (q ≠ 0 → m < 48) →
      (q = 0 → 16 ≤ m ∧ m ≤ 48 ∧ m % 16 = 0) →
      Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 66)
        (PHeadEnd b st 21#5 22#5 k left m q) := by
    intro k left m q hq h1 h2
    exact segHeadH T CheadH (off := 436#64) rfl (Ts := A b.pl 0xf44c 175)
      (jmp _ _ _ _ _ 175 (by decide)) hio k left m q hq h1 h2 (str175 m)
      (s72 k left 0 (by omega) (by omega) (Or.inl rfl))
  have headE : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 44)
      (fun r => Rg b st 21#5 22#5 0 b.n r ∧ r 3#5 = wv b.n) := by
    refine segHeadE T CheadE (o48 := 496#64) (o49 := 504#64) rfl rfl
      (T121 := A b.pl 0xf6a0 23) (Ts := A b.pl 0xf44c 175) (jmp _ _ _ _ _ 23 (by decide))
      (jmp _ _ _ _ _ 175 (by decide)) hio hn
      (fun m hm h16 => seg121 T Cpend hio 0 b.n m hm (merge 0 b.n m hm h16))
      (fun m hm => str175 m hm) (fun m hm h16 hn0 => ?_)
    have loop := headLoop (r01 := r01) (r02 := r02) (st := st) T m hm (fun i hi hq => by
      refine headH (i + 1) (b.n - (i + 1)) (m + i + 1) ((m % 16 + i + 1) % 16)
        (Nat.mod_lt _ (by omega)) (fun h => by omega) (fun h => by omega))
      b.n 0 (by omega) (by omega) (by omega)
    intro d1 d2 r1 r2 ps1 ps2 m1 m2 v1 v2 pb stk1 stk2 g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
    change ObsEquiv _ _ _ _ (mkS d1 (A b.pl 0xf44c 50) r1 b.fp ps1 m1 v1)
      (mkS d2 (A b.pl 0xf44c 50) r2 b.fp ps2 m2 v2)
    refine go T code 50 (ex_nop) (ex_nop) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    rw [A4]
    refine go T code 51 (ex_nop) (ex_nop) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    rw [A4]
    refine go T code 52 (ex_nop) (ex_nop) (by simp [leakedValues]) rfl g1 g2 C1 C2
      (fun _ _ => ?_)
    rw [A4]
    exact loop _ _ _ _ _ _ _ _ _ _ pb _ _ g1 g2 C1 C2 h1 h2 hpb S1 S2 M1 M2
  have ares : Cont b s1 s2 stop₁ stop₂ r01 r02 (A b.pl 0xf44c 22)
      (fun r => Rg b st 21#5 22#5 0 b.n r ∧ r 3#5 = wv b.n) := by
    refine segAres T Cares (off := 508#64) rfl (Tp := A b.pl 0xf6a0 0)
      (jmp _ _ _ _ _ 0 (by decide)) hio hn (fun _ => ?_) epi
    exact segPend T Cpend hio 0 b.n (merge 0 b.n 16 (by omega) (by omega))
  exact segEntry T hN Cent Cerr CB hio (o13 := 676#64) (oe := 18446744073709551008#64) rfl rfl
    rfl rfl (jmp _ _ _ _ _ 0 (by decide)) (jmp _ _ _ _ _ 0 (by decide))
    (Tn := A b.pl 0xf44c 44) (br _ _ 21 44 _ (by decide)) hlr1 hlr2 fin a10 a20 a11 a21 a12 a22
    a13 a23 a14 a24 hn ares headE g1 g2 C1 C2 hpb l1 l2 M1 M2

theorem decrypt_ctr32_proof :
    ctPublicCallOk "CRYPTO_gcm128_decrypt_ctr32" 5 (gcmCryptPre true 304) gcmCryptPub
      (gcmCryptPost 304) := by
  refine publicCallOk_intro 0xf44c (by unfold lib opensslDebianAesGcmCtLib; decide +kernel)
    (by decide +kernel) fun pl ex hE => ?_
  refine crypt_top hE (N := 112) (by decide) (fun _ => by decide) (by decide) (by decide)
    (by decide) ?_
  intro stop₁ stop₂ b s1 s2 c1 c2 pb stk1 stk2 _ _ hN T g1 g2 C1 C2 pc1 pc2 sp1 sp2 hlr a10 a20
    a11 a21 a12 a22 a13 a23 a4 hpb l1 l2 M1 M2 F1 F2 fin
  obtain ⟨a4, hst⟩ := a4 rfl
  have FF : Frames b s1 s2 := by
    refine ⟨by unfold Pm.fp; rw [hN], ?_, ?_⟩
    · obtain ⟨G, h⟩ := F1
      exact ⟨G, by rw [h]⟩
    · obtain ⟨G, h⟩ := F2
      exact ⟨G, by rw [h]⟩
  have e1 : c1 = mkS c1 (A b.pl 0xf44c 0) c1.regs.regs b.sp c1.pstate c1.mem c1.vregs.regs := by
    conv_lhs => rw [← mkS_self c1]
    rw [pc1, sp1, show b.pl = pl by assumption]
    rfl
  have e2 : c2 = mkS c2 (A b.pl 0xf44c 0) c2.regs.regs b.sp c2.pstate c2.mem c2.vregs.regs := by
    conv_lhs => rw [← mkS_self c2]
    rw [pc2, sp2, show b.pl = pl by assumption]
    rfl
  have := walk (r01 := c1.regs.regs) (r02 := c2.regs.regs) (lr := c1.regs.regs 30#5)
    (st := c1.regs.regs 4#5) T hN FF hst rfl hlr.symm fin a10 a20 a11 a21 a12 a22 a13 a23 rfl
    a4.symm (c1 := c1) (c2 := c2) (ps1 := c1.pstate) (ps2 := c2.pstate) (v1 := c1.vregs.regs)
    (v2 := c2.vregs.regs) g1 g2 C1 C2 hpb l1 l2 M1 M2
  rwa [← e1, ← e2] at this

end AesGcmCtGcm.Dctr
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_gcm128_decrypt_ctr32" 5 (gcmCryptPre true 304) gcmCryptPub
      (gcmCryptPost 304) :=
  AesGcmCtGcm.Dctr.decrypt_ctr32_proof
