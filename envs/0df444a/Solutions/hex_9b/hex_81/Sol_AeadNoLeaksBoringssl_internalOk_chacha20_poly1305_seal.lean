-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_seal
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T03:15:42.47727+00:00
-- url     : https://prove2.me/submissions/a0eb6a23-a0e3-4310-8476-0e48e35bad8e

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_1c.hex_54.Def_AeadNoLeaksBoringssl_KsealCarve
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_f3.hex_9b.Thm_AeadNoLeaksBoringssl_kseal_ML_pass_end
import Theorems.hex_23.hex_74.Thm_AeadNoLeaksBoringssl_kseal_ML_setup
import Theorems.hex_c1.hex_9d.Thm_AeadNoLeaksBoringssl_kseal_entry_ok
import Theorems.hex_2a.hex_4a.Thm_AeadNoLeaksBoringssl_kseal_init5_ok
import Theorems.hex_31.hex_1e.Thm_AeadNoLeaksBoringssl_kseal_s128_ok
import Theorems.hex_41.hex_dd.Thm_AeadNoLeaksBoringssl_kseal_t16_ok
import Theorems.hex_38.hex_6a.Thm_AeadNoLeaksBoringssl_kseal_tail_ok

section
-- module Solutions.ChachaPoly2KsealC.Fw.SepCore
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

noncomputable instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

noncomputable instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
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
-- module Solutions.ChachaPoly2KsealC.Fw.Pieces
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

namespace Heap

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

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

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
-- module Solutions.ChachaPoly2KsealC.Fw.Region
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

end Arm64
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Mem64
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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
-- module Solutions.ChachaPoly2KsealC.Fw.Mem
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj

/-! ## Reading -/

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ ChachaPolyBoringsslV2.bytesIn ro a bs ∗ F) : Readable m a bs := by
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

theorem read8_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (j : Nat) (hj : j < bs.length) : m.read8 (a + BitVec.ofNat 64 j) = bs[j] := (h j hj).1

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

theorem leBytes16_split (v : BitVec 128) :
    leBytes 16 v = unpack64 (v.extractLsb' 0 64) ++ unpack64 (v.extractLsb' 64 64) := by
  apply List.ext_getElem (by simp [leBytes_length])
  intro j h1 h2
  rw [leBytes_getElem]
  rw [leBytes_length] at h1
  rw [List.getElem_append]
  split
  · rename_i h
    rw [unpack64_length] at h
    rw [unpack64_getElem _ _ h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * j + i < 64 by omega]
  · rename_i h
    rw [unpack64_length] at h
    simp only [unpack64_length]
    rw [unpack64_getElem _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * (j - 8) + i < 64 by omega,
      show 64 + (8 * (j - 8) + i) = 8 * j + i by omega]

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

/-- A 128-bit store at offset `off` of owned bytes. -/
theorem sat_write128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 16 ≤ bs.length) (w : BitVec 128) :
    m.canWrite (a + BitVec.ofNat 64 off) 16 = true ∧
    m.write128 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 16 w)) ∗ F := by
  have h1 := sat_write64' hs off (by omega) (w.extractLsb' 0 64)
  have l1 : (splice bs off (unpack64 (w.extractLsb' 0 64))).length = bs.length :=
    splice_length _ _ _ (by simp; omega)
  have h2 := sat_write64' h1.2 (off + 8) (by omega) (w.extractLsb' 64 64)
  have h0 := sat_write64' hs (off + 8) (by omega) (w.extractLsb' 64 64)
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hs (off + i) (by omega)
    rw [add_add_ofNat]; exact this.2.1
  · have e : splice (splice bs off (unpack64 (w.extractLsb' 0 64))) (off + 8)
        (unpack64 (w.extractLsb' 64 64)) = splice bs off (leBytes 16 w) := by
      rw [leBytes16_split]
      unfold splice
      simp only [unpack64_length, List.length_append]
      have lt : (bs.take off).length = off := by simp; omega
      have l2 : (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length = off + 8 := by
        rw [List.length_append, lt, unpack64_length]
      rw [List.take_left' l2, show off + 8 + 8 = off + 16 by omega, List.drop_append,
        List.drop_of_length_le (show (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length ≤ off + 16
          by omega), l2, List.nil_append, List.drop_drop,
        show off + 8 + (off + 16 - (off + 8)) = off + (8 + 8) by omega]
      simp only [List.append_assoc]
    rw [← e]
    simp only [Memory.write128, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact h2.2

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.MkS
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Int
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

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

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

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

theorem ex_extr (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (lsb : Nat) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) lsb) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n ++ r k) >>> (lsb % 64)).truncate 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd, hn, hk]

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

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Exec
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2.1 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, rfl, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2,
    htr.trans (AeadNoLeaksK9Tr.trace_exec _ _ _ hg.2.2), hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) (htr' : s'.trace = s.trace) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, htr.trans htr', hq⟩

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, htr, h⟩ := h; exact ⟨sf, hst2, htr, hq _ h⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, h⟩ := h; exact Reach.steps hst2 (hq _ h) htr

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). The gate is discharged from the proof's `CpuHas` hypothesis (or, for an
instruction that needs no capability, from `cpuHas_nil`). -/
theorem Reach.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg h

/-- One instruction whose result is already stated as an equation. -/
theorem Reach.step {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg (he ▸ h)

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Program
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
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

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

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
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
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
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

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
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Call
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Judgments -/

theorem outcome_of_done {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (h : Done pl spec x R s0 sf) : Outcome pl spec x R s0 sf :=
  Or.inl ⟨h.1, h.2.1, Satisfies.of_eq h.2.2 (by simp only [withData, Lent, sepConj_assoc])⟩

/-- `codeOk` (bytes below `2^48`) from runs reaching any allowed outcome; the run may use `HeapOk`
of the precondition and the lent data (`UserSpace.within`). -/
theorem codeOk_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOk entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  have hw : s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R := by
    simpa only [UserSpace.Spec.within, withData, Lent, sepConj_assoc] using hpre
  have h2 := sat_sep_mono hw (show UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ⊢
      ((spec cpu env).pre x s0 ∗ Lent env.pl) from SepProp.entails_iff.mpr fun _ hh => hh.1)
  obtain ⟨sf, hst, -, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq h2 (by simp only [sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩ hw
  refine ⟨sf, hst, ?_⟩
  simpa only [Outcome, UserSpace.Spec.within, SubroutineOutcome] using ho

/-- `codeOk` from runs reaching a normal return. -/
theorem codeOk_of {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOk entry spec :=
  codeOk_of' fun cpu env ex x R s0 he hw =>
    Reach.mono (h cpu env ex x R s0 he hw) fun _ hd => outcome_of_done hd

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

theorem internalOk_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOk (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOk name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ Lent pl ∗ R) :
    Done pl spec x R s0 (mkS s1 pc r sp ps m v) := by
  refine ⟨⟨?_, hsp, hrun⟩, ⟨hsp, ?_⟩, hpost⟩
  · rw [mkS_pc, hpc]; rfl
  · have g : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
        (mkS s1 pc r sp ps m v).readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k h1 h2
      have hk : k ≠ 31#5 := by intro e; subst e; simp at h2
      rw [mkS_readGpr, if_neg hk, readGpr_eq s0 k hk, hr k h1 h2]
    have w : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        ((mkS s1 pc r sp ps m v).vregs.read k).truncate 64 = (s0.vregs.read k).truncate 64 :=
      fun k h1 h2 => hv k h1 h2
    refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved]
    rw [w 8#5 (by decide) (by decide), w 9#5 (by decide) (by decide),
      w 10#5 (by decide) (by decide), w 11#5 (by decide) (by decide),
      w 12#5 (by decide) (by decide), w 13#5 (by decide) (by decide),
      w 14#5 (by decide) (by decide), w 15#5 (by decide) (by decide)]

/-! ## Calls -/

/-! ## Hooks -/

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.PolyMath
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # The Poly1305 block multiplication of `chacha20_poly1305_armv8.pl`, as arithmetic

The macro `poly_mul` (26 instructions, registers `x8`–`x14`, `r = x16 + 2^64 x17`) multiplies the
accumulator `h = x8 + 2^64 x9 + 2^128 x10` by `r` and partially reduces modulo `2^130 - 5`.
`polyMulOut h0 h1 h2 r0 r1` is the triple it leaves in `x8, x9, x10`, written instruction by
instruction with the semantics' own `AddWithCarry64`; `polyMulOut_spec` says that its value is
`h * r - (2^130 - 5) * H` for some `H` and its top limb is at most `4`, when `h2 ≤ 7` and
`r0, r1 < 2^60` (a clamped `r`). -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw

open Arm64

/-! ## Nat facts of the operations -/

theorem awc_toNat (x y : BitVec 64) (c : Bool) :
    (awc x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 ∧
    (awc x y c).2 = decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  simp only [awc, AddWithCarry64]
  cases c <;> simp [BitVec.toNat_add, BitVec.msb_eq_decide, BitVec.toNat_setWidth] <;> omega

theorem mul_toNat (x y : BitVec 64) : (x * y).toNat = x.toNat * y.toNat % 2 ^ 64 := by
  rw [BitVec.toNat_mul]

theorem umulh_toNat (x y : BitVec 64) : (umulh x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by norm_num
  unfold umulh
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt hp]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  calc x.toNat * y.toNat < 2 ^ 128 := hp
    _ = 2 ^ 64 * 2 ^ 64 := by norm_num

theorem extr64_toNat (n m : BitVec 64) :
    (extr64 n m 2).toNat = m.toNat / 4 + 2 ^ 62 * (n.toNat % 4) := by
  have hn := n.isLt; have hm := m.isLt
  unfold extr64
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_append, Nat.shiftRight_eq_div_pow, Nat.reduceMod]
  rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]
  omega

theorem and3_toNat (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem andn3_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffffc#64).toNat = x.toNat - x.toNat % 4 := by
  have h := and3_toNat x
  have hd : (x &&& 0xfffffffffffffffc#64) &&& (x &&& 3#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    interval_cases i <;> simp
  have ho : (x &&& 0xfffffffffffffffc#64) ||| (x &&& 3#64) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp
  have e := BitVec.add_eq_or_of_and_eq_zero _ _ hd
  rw [ho] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, h] at this
  have h1 : (x &&& 0xfffffffffffffffc#64).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hx := x.isLt
  have h4 : x.toNat % 4 ≤ x.toNat := Nat.mod_le _ _
  by_cases hc : (x &&& 0xfffffffffffffffc#64).toNat + x.toNat % 4 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hc] at this; omega
  · exfalso
    have hm : (x &&& 0xfffffffffffffffc#64).toNat % 4 = 0 := by
      rw [BitVec.toNat_and]
      have : (x.toNat &&& (0xfffffffffffffffc#64).toNat) % 2 ^ 2 = 0 := by
        rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
          show ((0xfffffffffffffffc#64).toNat &&& 2 ^ 2 - 1) = 0 by decide, Nat.and_zero]
      simpa using this
    omega

theorem lsr2_toNat (x : BitVec 64) : (x >>> 2).toNat = x.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

end AeadNoLeaksK9Fw

namespace AeadNoLeaksK9Fw

/-! ## The arithmetic, with the products as atoms -/

/-- Stage 1: the four limbs `x11, x12, x13, x14` hold `h * r` exactly. -/
theorem polyMul_limbs (P00 P01 P10 P11 P20 P21 : Nat)
    (b00 : P00 < 2 ^ 124) (b10 : P10 < 2 ^ 124) (b01 : P01 < 2 ^ 124) (b11 : P11 < 2 ^ 124)
    (b20 : P20 ≤ 7 * 2 ^ 60) (b21 : P21 ≤ 7 * 2 ^ 60)
    (x11 x12 x13 x14 x12b c1 x13b x13c x14b x8 x12c c2 x14c x9 x14d c3 x10 x10b x13d c4 x14e : Nat)
    (e1 : x11 = P00 % 2 ^ 64) (e2 : x12 = P00 / 2 ^ 64) (e3 : x13 = P10 % 2 ^ 64)
    (e4 : x14 = P10 / 2 ^ 64)
    (e5 : x12b = (x12 + x13) % 2 ^ 64) (e5c : c1 = (x12 + x13) / 2 ^ 64)
    (e6 : x13b = P20 % 2 ^ 64) (e7 : x13c = (x13b + x14 + c1) % 2 ^ 64)
    (e8 : x14b = P01 % 2 ^ 64) (e9 : x8 = P01 / 2 ^ 64)
    (e10 : x12c = (x12b + x14b) % 2 ^ 64) (e10c : c2 = (x12b + x14b) / 2 ^ 64)
    (e11 : x14c = P11 % 2 ^ 64) (e12 : x9 = P11 / 2 ^ 64)
    (e13 : x14d = (x14c + x8 + c2) % 2 ^ 64) (e13c : c3 = (x14c + x8 + c2) / 2 ^ 64)
    (e14 : x10 = P21 % 2 ^ 64) (e15 : x10b = (x10 + x9 + c3) % 2 ^ 64)
    (e16 : x13d = (x13c + x14d) % 2 ^ 64) (e16c : c4 = (x13c + x14d) / 2 ^ 64)
    (e17 : x14e = (x10b + 0 + c4) % 2 ^ 64) :
    x11 + 2 ^ 64 * x12c + 2 ^ 128 * x13d + 2 ^ 192 * x14e =
      P00 + 2 ^ 64 * (P10 + P01) + 2 ^ 128 * (P20 + P11) + 2 ^ 192 * P21 := by
  subst e1 e2 e3 e4 e5 e5c e6 e7 e8 e9 e10 e10c e11 e12 e13 e13c e14 e15 e16 e16c e17
  omega

/-- Stage 2: the partial reduction. `D = x11 + 2^64 x12 + 2^128 x13 + 2^192 x14` becomes
`x8 + 2^64 x9 + 2^128 x10 = D - (2^130 - 5) H` with `H = D / 2^130`, and `x10 ≤ 4` when `D` is
small enough. -/
theorem polyMul_reduce (x11 x12 x13 x14 : Nat) (b11 : x11 < 2 ^ 64) (b12 : x12 < 2 ^ 64)
    (b13 : x13 < 2 ^ 64) (b14 : x14 < 2 ^ 63 + 2 ^ 62)
    (x10 x8 x13b x8b c5 x11b x9 x8c c6 x9b c7 x10b : Nat)
    (f1 : x10 = x13 % 4) (f2 : x8 = x13 - x13 % 4) (f3 : x13b = x13 / 4 + 2 ^ 62 * (x14 % 4))
    (f4 : x8b = (x8 + x11) % 2 ^ 64) (f4c : c5 = (x8 + x11) / 2 ^ 64)
    (f5 : x11b = x14 / 4) (f6 : x9 = (x14 + x11b + c5) % 2 ^ 64)
    (f7 : x8c = (x8b + x13b) % 2 ^ 64) (f7c : c6 = (x8b + x13b) / 2 ^ 64)
    (f8 : x9b = (x9 + x12 + c6) % 2 ^ 64) (f8c : c7 = (x9 + x12 + c6) / 2 ^ 64)
    (f9 : x10b = (x10 + 0 + c7) % 2 ^ 64) :
    x10b ≤ 4 ∧
    x8c + 2 ^ 64 * x9b + 2 ^ 128 * x10b + (2 ^ 130 - 5) * (x13 / 4 + 2 ^ 62 * x14) =
      x11 + 2 ^ 64 * x12 + 2 ^ 128 * x13 + 2 ^ 192 * x14 := by
  have q4 := Nat.div_add_mod (x8 + x11) (2 ^ 64)
  have q7 := Nat.div_add_mod (x8b + x13b) (2 ^ 64)
  have q8 := Nat.div_add_mod (x9 + x12 + c6) (2 ^ 64)
  have m4 : (x8 + x11) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have m7 : (x8b + x13b) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have m8 : (x9 + x12 + c6) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  rw [← f4] at q4 m4; rw [← f4c] at q4
  rw [← f7] at q7 m7; rw [← f7c] at q7
  rw [← f8] at q8 m8; rw [← f8c] at q8
  have k13 := Nat.div_add_mod x13 4
  have k14 := Nat.div_add_mod x14 4
  have r13 : x13 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have r14 : x14 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [← f5] at k14
  have c5b : c5 ≤ 1 := by omega
  have e9 : x9 = x14 + x11b + c5 := by rw [f6]; exact Nat.mod_eq_of_lt (by omega)
  have c6b : c6 ≤ 1 := by omega
  have c7b : c7 ≤ 1 := by omega
  have e10 : x10b = x10 + c7 := by rw [f9]; exact Nat.mod_eq_of_lt (by omega)
  subst f1 f2 f3
  constructor
  · omega
  · omega

end AeadNoLeaksK9Fw

namespace AeadNoLeaksK9Fw

theorem awc_fst (x y : BitVec 64) (c : Bool) :
    (awc x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := (awc_toNat x y c).1

theorem awc_snd (x y : BitVec 64) (c : Bool) :
    (awc x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
  rw [(awc_toNat x y c).2]
  have hx := x.isLt; have hy := y.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

/-- `poly_mul` on `h = (h0, h1, h2)` with `h2 ≤ 7` and a clamped `r = (r0, r1)` (both halves below
`2^60`): the result `(x8, x9, x10)` has `x10 ≤ 4` and differs from `h * r` by a multiple of
`2^130 - 5`. -/
theorem polyMulRegs_spec (h0 h1 h2 r0 r1 : BitVec 64) (hh2 : h2.toNat ≤ 7) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) :
    (polyMulRegs h0 h1 h2 r0 r1).2.2.1.toNat ≤ 4 ∧ ∃ H : Nat,
      (polyMulRegs h0 h1 h2 r0 r1).1.toNat + 2 ^ 64 * (polyMulRegs h0 h1 h2 r0 r1).2.1.toNat +
        2 ^ 128 * (polyMulRegs h0 h1 h2 r0 r1).2.2.1.toNat + (2 ^ 130 - 5) * H =
      (h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat) * (r0.toNat + 2 ^ 64 * r1.toNat) := by
  have b0 := h0.isLt; have b1 := h1.isLt
  have P00 : h0.toNat * r0.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b0) hr0 (by omega)) (by norm_num)
  have P10 : h1.toNat * r0.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b1) hr0 (by omega)) (by norm_num)
  have P01 : h0.toNat * r1.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b0) hr1 (by omega)) (by norm_num)
  have P11 : h1.toNat * r1.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b1) hr1 (by omega)) (by norm_num)
  have P20 : h2.toNat * r0.toNat ≤ 7 * 2 ^ 60 := Nat.mul_le_mul hh2 (Nat.le_of_lt hr0)
  have P21 : h2.toNat * r1.toNat ≤ 7 * 2 ^ 60 := Nat.mul_le_mul hh2 (Nat.le_of_lt hr1)
  have p20 : (h2 * r0).toNat = h2.toNat * r0.toNat := by
    rw [mul_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have p21 : (h2 * r1).toNat = h2.toNat * r1.toNat := by
    rw [mul_toNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [polyMulRegs]
  generalize ha1 : awc (umulh h0 r0) (h1 * r0) false = a1
  generalize ha2 : awc a1.1 (h0 * r1) false = a2
  generalize ha3 : awc (h1 * r1) (umulh h0 r1) a2.2 = a3
  generalize ha4 : awc (awc (h2 * r0) (umulh h1 r0) a1.2).1 a3.1 false = a4
  generalize hx14 : (awc (awc (h2 * r1) (umulh h1 r1) a3.2).1 0#64 a4.2).1 = x14
  generalize ha5 : awc (a4.1 &&& 0xfffffffffffffffc#64) (h0 * r0) false = a5
  generalize ha6 : awc a5.1 (extr64 x14 a4.1 2) false = a6
  generalize ha7 : awc (awc x14 (x14 >>> 2) a5.2).1 a2.1 a6.2 = a7
  -- stage 1
  have L := polyMul_limbs (h0.toNat * r0.toNat) (h0.toNat * r1.toNat) (h1.toNat * r0.toNat)
    (h1.toNat * r1.toNat) (h2.toNat * r0.toNat) (h2.toNat * r1.toNat) P00 P10 P01 P11 P20 P21
    (h0 * r0).toNat (umulh h0 r0).toNat (h1 * r0).toNat (umulh h1 r0).toNat a1.1.toNat a1.2.toNat
    (h2 * r0).toNat (awc (h2 * r0) (umulh h1 r0) a1.2).1.toNat (h0 * r1).toNat (umulh h0 r1).toNat
    a2.1.toNat a2.2.toNat (h1 * r1).toNat (umulh h1 r1).toNat a3.1.toNat a3.2.toNat
    (h2 * r1).toNat (awc (h2 * r1) (umulh h1 r1) a3.2).1.toNat a4.1.toNat a4.2.toNat x14.toNat
    (mul_toNat _ _) (umulh_toNat _ _) (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha1, awc_fst]; simp) (by rw [← ha1, awc_snd]; simp)
    (by rw [p20]; exact (Nat.mod_eq_of_lt (by omega)).symm) (awc_fst _ _ _)
    (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha2, awc_fst]; simp) (by rw [← ha2, awc_snd]; simp)
    (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha3, awc_fst]) (by rw [← ha3, awc_snd])
    (by rw [p21]; exact (Nat.mod_eq_of_lt (by omega)).symm) (awc_fst _ _ _)
    (by rw [← ha4, awc_fst]; simp) (by rw [← ha4, awc_snd]; simp)
    (by rw [← hx14, awc_fst]; simp)
  -- stage 2
  have b14 : x14.toNat < 2 ^ 63 + 2 ^ 62 := by omega
  have R := polyMul_reduce (h0 * r0).toNat a2.1.toNat a4.1.toNat x14.toNat (BitVec.isLt _)
    (BitVec.isLt _) (BitVec.isLt _) b14
    (a4.1 &&& 3#64).toNat (a4.1 &&& 0xfffffffffffffffc#64).toNat (extr64 x14 a4.1 2).toNat
    a5.1.toNat a5.2.toNat (x14 >>> 2).toNat (awc x14 (x14 >>> 2) a5.2).1.toNat a6.1.toNat a6.2.toNat
    a7.1.toNat a7.2.toNat (awc (a4.1 &&& 3#64) 0#64 a7.2).1.toNat
    (and3_toNat _) (andn3_toNat _) (extr64_toNat _ _)
    (by rw [← ha5, awc_fst]; simp) (by rw [← ha5, awc_snd]; simp)
    (lsr2_toNat _) (awc_fst _ _ _)
    (by rw [← ha6, awc_fst]; simp) (by rw [← ha6, awc_snd]; simp)
    (by rw [← ha7, awc_fst]) (by rw [← ha7, awc_snd])
    (by rw [awc_fst]; simp)
  refine ⟨R.1, a4.1.toNat / 4 + 2 ^ 62 * x14.toNat, ?_⟩
  rw [R.2, L]
  ring

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.PolyStep
attribute [-instance] _root_.AeadNoLeaksK9Kern.T.decEqFlags _root_.AeadNoLeaksK9Kern.T.decEqSnapO
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # `poly_mul` as one step of a run

The 26 instructions of the `poly_mul` macro of `chacha20_poly1305_armv8.pl` (`polyMulWords`;
`mul`/`umulh`/`adds`/`adcs`/`adc`/`and`/`extr`/`lsr` on `x8`–`x14`, `r` in `x16`, `x17`), wherever
they are fetched (`hf`), take the registers `r` to `polyMulR r`: `x8, x9, x10` the reduced product
(`polyMulRegs`, whose arithmetic is `polyMulRegs_spec`), `x11`–`x14` scratch, every other register
unchanged (`polyMulR_other`). `reach_polyMul` is the step; `polyMul_acc` the value it leaves. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

open Arm64

/-- What `poly_mul` leaves: `x10 ≤ 4` and `acc' ≡ acc * r (mod 2^130 - 5)`. -/
theorem polyMul_acc {r r' : BitVec 5 → BitVec 64} (ho : PolyMulOut r r') (h10 : (r 10#5).toNat ≤ 7)
    (h16 : (r 16#5).toNat < 2 ^ 60) (h17 : (r 17#5).toNat < 2 ^ 60) :
    (r' 10#5).toNat ≤ 4 ∧ ∃ H : Nat, accR r' + (2 ^ 130 - 5) * H = accR r * keyR r := by
  obtain ⟨h1, H, h2⟩ := polyMulRegs_spec (r 8#5) (r 9#5) (r 10#5) (r 16#5) (r 17#5) h10 h16 h17
  obtain ⟨e8, e9, e10, -⟩ := ho
  refine ⟨by rw [e10]; exact h1, H, ?_⟩
  unfold accR keyR
  rw [e8, e9, e10]
  exact h2

/-! ## Instruction lemmas -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mul (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n * r k)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk]

theorem ex_umulh (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (umulh (r n) (r k))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, umulh, hd, hn, hk]

theorem ex_adds (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) false).1) sp
        (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc, hd, hn, hk]

theorem ex_adcs (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADDS (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) ps.c).1) sp
        (AddWithCarry64 (r n) (r k) ps.c).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn, hk]

theorem ex_adc (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) ps.c).1) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn, hk]

theorem ex_adc_xzr (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) 0#64 ps.c).1) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn]

theorem ex_extr2 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) 2) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (extr64 (r n) (r k) 2)) sp ps m v := by
  rw [ex_extr d n k hd hn hk]; rfl

theorem ex_lsr2 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 2 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n >>> 2)) sp ps m v := by
  rw [ex_bitfield .UBFM d n hd hn 2 63]
  rfl

theorem ex_mul_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (x * y)) sp ps m v := by
  rw [ex_mul d n k hd hn hk, hx, hy]

theorem ex_umulh_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (umulh x y)) sp ps m v := by
  rw [ex_umulh d n k hd hn hk, hx, hy]

theorem ex_adds_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc x y false).1) sp (AddWithCarry64 x y false).2 m v := by
  rw [ex_adds d n k hd hn hk, hx, hy]

theorem ex_adcs_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} {c : Bool} (hx : r n = x) (hy : r k = y) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADDS (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc x y c).1) sp (AddWithCarry64 x y c).2 m v := by
  rw [ex_adcs d n k hd hn hk, hx, hy, hc]

theorem ex_adc_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} {c : Bool} (hx : r n = x) (hy : r k = y) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (awc x y c).1) sp ps m v := by
  rw [ex_adc d n k hd hn hk, hx, hy, hc]

theorem ex_adc_xzr_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    {x : BitVec 64} {c : Bool} (hx : r n = x) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (awc x 0#64 c).1) sp ps m v := by
  rw [ex_adc_xzr d n hd hn, hx, hc]

theorem ex_and_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64)
    {x : BitVec 64} (hx : r n = x) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (x &&& mask)) sp ps m v := by
  rw [ex_and_imm d n hd hn mask, hx]

theorem ex_extr2_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) 2) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (extr64 x y 2)) sp ps m v := by
  rw [ex_extr2 d n k hd hn hk, hx, hy]

theorem ex_lsr2_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) {x : BitVec 64} (hx : r n = x) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 2 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (x >>> 2)) sp ps m v := by
  rw [ex_lsr2 d n hd hn, hx]

end exec

/-! ## The step -/

theorem pc4k (pc : BitVec 64) (k : Nat) :
    pc + BitVec.ofNat 64 (4 * k) + 4#64 = pc + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, show 4 * (k + 1) = 4 * k + 4 by omega, BitVec.ofNat_add]

section run
variable {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64} {sp : BitVec 64}
  {m : Memory} {v : BitVec 5 → BitVec 128}

theorem pm_go (hrun : s0.status = .Running)
    (hf : ∀ k, k < 26 → p.fetchMem m (pc + BitVec.ofNat 64 (4 * k)) = (polyMulWords[k]?).bind decode)
    {k : Nat} (hk : k < 26) {r : BitVec 5 → BitVec 64} {ps : PState} {Q : State → Prop}
    (ins : Instr) (hd : (polyMulWords[k]?).bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc p.svc) ins (mkS s0 (pc + BitVec.ofNat 64 (4 * k)) r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 (pc + BitVec.ofNat 64 (4 * k)) r sp ps m v) Q :=
  Reach.step hrun ((hf k hk).trans hd) he h hg

/-- `poly_mul`, fetched at `pc`, takes `r` to registers `r'` with `PolyMulOut r r'` and leaves at
`pc + 104`. -/
theorem reach_polyMul (hrun : s0.status = .Running)
    (hf : ∀ k, k < 26 → p.fetchMem m (pc + BitVec.ofNat 64 (4 * k)) = (polyMulWords[k]?).bind decode)
    (r : BitVec 5 → BitVec 64) (ps : PState) {Q : State → Prop}
    (hQ : ∀ r' ps', PolyMulOut r r' → Q (mkS s0 (pc + 104#64) r' sp ps' m v)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have e0 : pc = pc + BitVec.ofNat 64 (4 * 0) := by simp
  rw [e0]
  generalize h0e : r 8#5 = h0
  generalize h1e : r 9#5 = h1
  generalize h2e : r 10#5 = h2
  generalize r0e : r 16#5 = r0
  generalize r1e : r 17#5 = r1
  obtain ⟨T0, hT0⟩ : ∃ t, h0 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ t, umulh h0 r0 = t := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ t, h1 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ t, umulh h1 r0 = t := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ t, awc T1 T2 false = t := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ t, h2 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T5, hT5⟩ : ∃ t, (awc T4 T3 A1.2).1 = t := ⟨_, rfl⟩
  obtain ⟨T6, hT6⟩ : ∃ t, h0 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T7, hT7⟩ : ∃ t, umulh h0 r1 = t := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ t, awc A1.1 T6 false = t := ⟨_, rfl⟩
  obtain ⟨T8, hT8⟩ : ∃ t, h1 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T9, hT9⟩ : ∃ t, umulh h1 r1 = t := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ t, awc T8 T7 A2.2 = t := ⟨_, rfl⟩
  obtain ⟨T10, hT10⟩ : ∃ t, h2 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T11, hT11⟩ : ∃ t, (awc T10 T9 A3.2).1 = t := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ t, awc T5 A3.1 false = t := ⟨_, rfl⟩
  obtain ⟨T12, hT12⟩ : ∃ t, (awc T11 0#64 A4.2).1 = t := ⟨_, rfl⟩
  obtain ⟨T13, hT13⟩ : ∃ t, A4.1 &&& 3#64 = t := ⟨_, rfl⟩
  obtain ⟨T14, hT14⟩ : ∃ t, A4.1 &&& 0xfffffffffffffffc#64 = t := ⟨_, rfl⟩
  obtain ⟨T15, hT15⟩ : ∃ t, extr64 T12 A4.1 2 = t := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ t, awc T14 T0 false = t := ⟨_, rfl⟩
  obtain ⟨T16, hT16⟩ : ∃ t, T12 >>> 2 = t := ⟨_, rfl⟩
  obtain ⟨T17, hT17⟩ : ∃ t, (awc T12 T16 A5.2).1 = t := ⟨_, rfl⟩
  obtain ⟨A6, hA6⟩ : ∃ t, awc A5.1 T15 false = t := ⟨_, rfl⟩
  obtain ⟨A7, hA7⟩ : ∃ t, awc T17 A2.1 A6.2 = t := ⟨_, rfl⟩
  obtain ⟨T18, hT18⟩ : ∃ t, (awc T13 0#64 A7.2).1 = t := ⟨_, rfl⟩
  have fc : ∀ (x y : BitVec 64) (c : Bool) (A : BitVec 64 × Bool), awc x y c = A →
      (AddWithCarry64 x y c).2.c = A.2 := by
    intro x y c A h; rw [← h]; rfl
  have f1 : ∀ (x y : BitVec 64) (c : Bool) (A : BitVec 64 × Bool), awc x y c = A →
      (awc x y c).1 = A.1 := by
    intro x y c A h; rw [h]
  refine pm_go hrun hf (k := 0) (by omega) _ (by decide)
    (ex_mul_v 11#5 8#5 16#5 (by decide) (by decide) (by decide) (x := h0) (y := r0) (by simp [upd_apply, h0e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT0]
  refine pm_go hrun hf (k := 1) (by omega) _ (by decide)
    (ex_umulh_v 12#5 8#5 16#5 (by decide) (by decide) (by decide) (x := h0) (y := r0) (by simp [upd_apply, h0e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT1]
  refine pm_go hrun hf (k := 2) (by omega) _ (by decide)
    (ex_mul_v 13#5 9#5 16#5 (by decide) (by decide) (by decide) (x := h1) (y := r0) (by simp [upd_apply, h1e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT2]
  refine pm_go hrun hf (k := 3) (by omega) _ (by decide)
    (ex_umulh_v 14#5 9#5 16#5 (by decide) (by decide) (by decide) (x := h1) (y := r0) (by simp [upd_apply, h1e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT3]
  refine pm_go hrun hf (k := 4) (by omega) _ (by decide)
    (ex_adds_v 12#5 12#5 13#5 (by decide) (by decide) (by decide) (x := T1) (y := T2) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA1]
  refine pm_go hrun hf (k := 5) (by omega) _ (by decide)
    (ex_mul_v 13#5 10#5 16#5 (by decide) (by decide) (by decide) (x := h2) (y := r0) (by simp [upd_apply, h2e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT4]
  refine pm_go hrun hf (k := 6) (by omega) _ (by decide)
    (ex_adc_v 13#5 13#5 14#5 (by decide) (by decide) (by decide) (x := T4) (y := T3) (c := A1.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA1)) ?_
  rw [pc4k, hT5]
  refine pm_go hrun hf (k := 7) (by omega) _ (by decide)
    (ex_mul_v 14#5 8#5 17#5 (by decide) (by decide) (by decide) (x := h0) (y := r1) (by simp [upd_apply, h0e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT6]
  refine pm_go hrun hf (k := 8) (by omega) _ (by decide)
    (ex_umulh_v 8#5 8#5 17#5 (by decide) (by decide) (by decide) (x := h0) (y := r1) (by simp [upd_apply, h0e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT7]
  refine pm_go hrun hf (k := 9) (by omega) _ (by decide)
    (ex_adds_v 12#5 12#5 14#5 (by decide) (by decide) (by decide) (x := A1.1) (y := T6) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA2]
  refine pm_go hrun hf (k := 10) (by omega) _ (by decide)
    (ex_mul_v 14#5 9#5 17#5 (by decide) (by decide) (by decide) (x := h1) (y := r1) (by simp [upd_apply, h1e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT8]
  refine pm_go hrun hf (k := 11) (by omega) _ (by decide)
    (ex_umulh_v 9#5 9#5 17#5 (by decide) (by decide) (by decide) (x := h1) (y := r1) (by simp [upd_apply, h1e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT9]
  refine pm_go hrun hf (k := 12) (by omega) _ (by decide)
    (ex_adcs_v 14#5 14#5 8#5 (by decide) (by decide) (by decide) (x := T8) (y := T7) (c := A2.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA2)) ?_
  rw [pc4k, hA3]
  refine pm_go hrun hf (k := 13) (by omega) _ (by decide)
    (ex_mul_v 10#5 10#5 17#5 (by decide) (by decide) (by decide) (x := h2) (y := r1) (by simp [upd_apply, h2e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT10]
  refine pm_go hrun hf (k := 14) (by omega) _ (by decide)
    (ex_adc_v 10#5 10#5 9#5 (by decide) (by decide) (by decide) (x := T10) (y := T9) (c := A3.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA3)) ?_
  rw [pc4k, hT11]
  refine pm_go hrun hf (k := 15) (by omega) _ (by decide)
    (ex_adds_v 13#5 13#5 14#5 (by decide) (by decide) (by decide) (x := T5) (y := A3.1) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA4]
  refine pm_go hrun hf (k := 16) (by omega) _ (by decide)
    (ex_adc_xzr_v 14#5 10#5 (by decide) (by decide) (x := T11) (c := A4.2) (by simp [upd_apply]) (fc _ _ _ _ hA4)) ?_
  rw [pc4k, hT12]
  refine pm_go hrun hf (k := 17) (by omega) _ (by decide)
    (ex_and_v 10#5 13#5 (by decide) (by decide) 3#64 (x := A4.1) (by simp [upd_apply])) ?_
  rw [pc4k, hT13]
  refine pm_go hrun hf (k := 18) (by omega) _ (by decide)
    (ex_and_v 8#5 13#5 (by decide) (by decide) 0xfffffffffffffffc#64 (x := A4.1) (by simp [upd_apply])) ?_
  rw [pc4k, hT14]
  refine pm_go hrun hf (k := 19) (by omega) _ (by decide)
    (ex_extr2_v 13#5 14#5 13#5 (by decide) (by decide) (by decide) (x := T12) (y := A4.1) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hT15]
  refine pm_go hrun hf (k := 20) (by omega) _ (by decide)
    (ex_adds_v 8#5 8#5 11#5 (by decide) (by decide) (by decide) (x := T14) (y := T0) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA5]
  refine pm_go hrun hf (k := 21) (by omega) _ (by decide)
    (ex_lsr2_v 11#5 14#5 (by decide) (by decide) (x := T12) (by simp [upd_apply])) ?_
  rw [pc4k, hT16]
  refine pm_go hrun hf (k := 22) (by omega) _ (by decide)
    (ex_adc_v 9#5 14#5 11#5 (by decide) (by decide) (by decide) (x := T12) (y := T16) (c := A5.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA5)) ?_
  rw [pc4k, hT17]
  refine pm_go hrun hf (k := 23) (by omega) _ (by decide)
    (ex_adds_v 8#5 8#5 13#5 (by decide) (by decide) (by decide) (x := A5.1) (y := T15) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA6]
  refine pm_go hrun hf (k := 24) (by omega) _ (by decide)
    (ex_adcs_v 9#5 9#5 12#5 (by decide) (by decide) (by decide) (x := T17) (y := A2.1) (c := A6.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA6)) ?_
  rw [pc4k, hA7]
  refine pm_go hrun hf (k := 25) (by omega) _ (by decide)
    (ex_adc_xzr_v 10#5 10#5 (by decide) (by decide) (x := T13) (c := A7.2) (by simp [upd_apply]) (fc _ _ _ _ hA7)) ?_
  rw [pc4k, hT18]
  refine Reach.done ?_
  have epc : pc + BitVec.ofNat 64 (4 * (25 + 1)) = pc + 104#64 := rfl
  rw [epc]
  refine hQ _ _ ⟨?_, ?_, ?_, ?_⟩
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hA6 hA5 hT15 hT14 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hA7 hT17 hA6 hT16 hA5 hT15 hT14 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hT18 hA7 hT17 hA6 hT16 hA5 hT15 hT14 hT13 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · intro i hi
    have : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat ≤ 14 → i ≠ k := by
      rintro k h1 h2 rfl; omega
    simp only [upd_apply, if_neg (this 8#5 (by decide) (by decide)),
      if_neg (this 9#5 (by decide) (by decide)), if_neg (this 10#5 (by decide) (by decide)),
      if_neg (this 11#5 (by decide) (by decide)), if_neg (this 12#5 (by decide) (by decide)),
      if_neg (this 13#5 (by decide) (by decide)), if_neg (this 14#5 (by decide) (by decide))]

end run

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Vec
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `EOR Vd.16B, Vn.16B, Vm.16B`. -/
theorem ex_veor (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ^^^ v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #i`. -/
theorem ex_ext (d n k : BitVec 5) (i : BitVec 4) :
    execInstWithSvc svc (.simdExt true k i n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd v d (((v k ++ v n) >>> (i.toNat * 8)).truncate 128)) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc]

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ld1_1_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ldpd_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead (sp + off) 8 = true) (h2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldpSimd .D64 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd v a ((m.read64 (sp + off)).zeroExtend 128)) b
          ((m.read64 (sp + off + 8#64)).zeroExtend 128)) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hal, h1, h2]

end exec

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.HashAd.Exec
/-! # Instructions of `.Lpoly_hash_ad_internal` not in the framework -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyBoringssl.HashAd

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

/-- `INS Vd.B[0], Wn`. -/
theorem ex_ins_b0 (d n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.simdInsDup true false 1#5 3#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd v d ((v d &&& ~~~0xff#128) ||| ((r n).zeroExtend 128 &&& 0xff#128))) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc, State.readReg64, Reg.fromZRBits, hn]
  rfl

/-- `UMOV Xd, Vn.D[0]` / `MOV Xd, Vn.D[1]`. -/
theorem ex_umov_d0 (d n : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.simdInsDup true false 8#5 7#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (lo (v n))) sp ps m v := by
  simp [execInstWithSvc, getSimdLane, lo, State.writeReg, Reg.fromZRBits, hd]
  have h1 : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.and_allOnes]
  congr 2

theorem ex_umov_d1 (d n : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.simdInsDup true false 24#5 7#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (hi (v n))) sp ps m v := by
  simp [execInstWithSvc, getSimdLane, hi, State.writeReg, Reg.fromZRBits, hd]
  have h1 : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.and_allOnes]
  congr 2

end exec

end ChachaPolyBoringssl.HashAd
end

section
-- module Solutions.ChachaPoly2KsealC.HashAd.Math
/-! # The arithmetic of `.Lpoly_hash_ad_internal`

RFC 8439's loop by 16-byte blocks (the accumulate lemmas are those of the mission's kernel proofs,
`AeadNoLeaksK9Kern`, q725), the value of a loaded block, the carry chain `adds/adcs/adc` that adds a
block with its `2^128` bit, the clamped key's limb bounds, and the byte-by-byte build of the last
partial block in `v20`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyBoringssl.HashAd

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## `accumulate` by blocks -/

/-! ## A loaded block -/

/-! ## Adding a block: `adds x8, x8, x11; adcs x9, x9, x12; adc x10, x10, x15` with `x15 = 1` -/

theorem awc_carry (x y : BitVec 64) (c : Bool) :
    (awc x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
  rw [(awc_toNat x y c).2]
  have := Bool.toNat_le c; have hx := x.isLt; have hy := y.isLt
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat
  · rw [decide_eq_true h]; simp only [Bool.toNat_true]; omega
  · rw [decide_eq_false h]; simp only [Bool.toNat_false]; omega

theorem add_block (h0 h1 h2 b0 b1 : BitVec 64) (hh2 : h2.toNat ≤ 4) :
    (awc h2 1#64 (awc h1 b1 (awc h0 b0 false).2).2).1.toNat ≤ 6 ∧
      (awc h0 b0 false).1.toNat + 2 ^ 64 * (awc h1 b1 (awc h0 b0 false).2).1.toNat +
          2 ^ 128 * (awc h2 1#64 (awc h1 b1 (awc h0 b0 false).2).2).1.toNat =
        (h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat) + (b0.toNat + 2 ^ 64 * b1.toNat) + 2 ^ 128 := by
  have k1 := awc_carry h0 b0 false
  have k2 := awc_carry h1 b1 (awc h0 b0 false).2
  rw [awc_fst, awc_fst, awc_fst]
  have e1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [e1]
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hh0 := h0.isLt; have hh1 := h1.isLt
  simp only [Bool.toNat_false, Nat.add_zero] at k1 ⊢
  constructor <;> omega

/-! ## The clamped key -/

/-! ## The last partial block in `v20`: `ext v20, v20, v20, #15; ins v20.b[0], w11` -/

theorem testBit_small {x i k : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

theorem ext_ins (w : BitVec 128) (b : BitVec 8) (hw : w.toNat < 2 ^ 120) :
    ((((w ++ w) >>> (15 * 8)).truncate 128 &&& ~~~0xff#128) |||
        (((b.zeroExtend 64 : BitVec 64).zeroExtend 128) &&& 0xff#128)).toNat =
      w.toNat * 256 + b.toNat := by
  have e1 : ((w ++ w) >>> (15 * 8)).truncate 128 = w <<< 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · simp [h8, hi, show 15 * 8 + i < 128 by omega]
      rw [← BitVec.getLsbD_eq_getElem]; exact testBit_small hw (by omega)
    · simp [h8, hi, show ¬ (15 * 8 + i < 128) by omega]
      congr 1; omega
  have e2 : (w <<< 8 &&& ~~~0xff#128) = w <<< 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not]
    by_cases h8 : i < 8
    · simp [h8]
    · have : (0xff#128 : BitVec 128).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]; simp only [Bool.and_eq_false_imp]
        intro _; exact testBit_small (show 255 < 2 ^ 8 by decide) (by omega)
      simp [h8, hi]
      intro _; rw [← BitVec.getLsbD_eq_getElem]; exact this
  rw [e1, e2]
  have e3 : (((b.zeroExtend 64 : BitVec 64).zeroExtend 128) &&& 0xff#128).toNat = b.toNat := by
    rw [BitVec.toNat_and]
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have := b.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show (0xff#128 : BitVec 128).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt this]
  rw [BitVec.toNat_or, e3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (show b.toNat < 2 ^ 8 from b.isLt), Nat.shiftLeft_eq]

end ChachaPolyBoringssl.HashAd
end

section
-- module Solutions.ChachaPoly2KsealC.HashAd.Run
/-! # The runs of `.Lpoly_hash_ad_internal` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyBoringssl.HashAd

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Registers kept -/

theorem modstep (A Ac n R A' H : Nat) (hA : A % p1305 = Ac % p1305)
    (h : A' + (2 ^ 130 - 5) * H = (A + n) * R) : A' % p1305 = R * (Ac + n) % p1305 := by
  have h1 : A' % p1305 = ((A + n) * R) % p1305 := by
    rw [← h]; unfold p1305; simp [Nat.add_mul_mod_self_left]
  rw [h1, Nat.mul_comm, Nat.mul_mod, Nat.add_mod, hA, ← Nat.add_mod, ← Nat.mul_mod]

section run
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem lo_hi_toNat (w : BitVec 128) : (lo w).toNat + 2 ^ 64 * (hi w).toNat = w.toNat := by
  simp only [lo, hi, BitVec.extractLsb'_toNat]
  have := w.isLt
  omega

theorem readable_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) : Readable m (a + BitVec.ofNat 64 off) (bs.drop off) := by
  have := readable_take_drop h off (bs.length - off)
  rwa [List.take_of_length_le (by simp)] at this

end run

end ChachaPolyBoringssl.HashAd
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## The double round -/

/-! ## Bytes of a vector register (little-endian, as `ST1`/`STR Q` store it) -/

theorem vbytes_length (v : BitVec 128) : (vbytes v).length = 16 := by simp [vbytes]

theorem vbytes_xor (x y : BitVec 128) : vbytes (x ^^^ y) = xorBytes (vbytes x) (vbytes y) := by
  unfold vbytes xorBytes
  rw [List.zipWith_map]
  simp only [List.zipWith_self]
  congr 1; funext i
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [hj]

/-! ## `chacha20_encrypt` by blocks -/

/-! ## The NEON rounds

`qrH`: one quarter round on rows `A B C D` of one block held horizontally (one row per register),
then the `ext` rotations of the source (`sb`, `sd`: 4/12 for the column half, 12/4 for the diagonal
half). `qr4`: one quarter round on four blocks held vertically (lane `j` of every register is block
`j`); `vdbl`: a double round on sixteen such registers. -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Frame
/-! # The kernels' shared frame: constants, prologue, epilogue

`kconst`: the 64 bytes of `.rodata` the kernels load first (`CONSTS`, `INC`, `ROL8`, `CLAMP`), readable
from the lent data; the `adrp`/`add` pairs that address it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## One instruction, carrying `CodeLoaded` -/

theorem reach_stepCL {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : p.CodeLoaded s'.mem → Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) s' := he ▸ Step.exec (by simpa using hrun) (by simpa using hf)
  exact Reach.step hrun hf he (h (codeLoaded_steps (Steps.step hst (Steps.refl _)) hCL)) hg

/-! ## Prologue: `stp x29, x30, [sp, #-80]!; mov x29, sp; stp d8, d9, [sp, #16]; …; stp d14, d15, [sp, #64]` -/

theorem saved_length (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) : (saved r v).length = 80 := by
  simp [saved, unpack64_length]

theorem splice_prefix (A B N : List (BitVec 8)) (hN : N.length = 8) (hB : 8 ≤ B.length) :
    splice (A ++ B) A.length N = (A ++ N) ++ B.drop 8 := by
  unfold splice
  rw [List.take_left, hN, List.drop_append, List.drop_eq_nil_of_le (show A.length ≤ A.length + 8 by omega),
    List.nil_append, show A.length + 8 - A.length = 8 by omega]

/-- Two 64-bit stores at offsets `8k` and `8k + 8` of owned bytes. -/
theorem frame_pair {m : Memory} {a : BitVec 64} {fb : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ fb) ∗ F) (k : Nat) (hk : 8 * k + 16 ≤ fb.length) (w1 w2 : BitVec 64) (b : BitVec 64)
    (hb : a + BitVec.ofNat 64 (8 * k) = b) :
    m.canWrite b 8 = true ∧
    m.canWrite (b + 8#64) 8 = true ∧
    (splice (splice fb (8 * k) (unpack64 w1)) (8 * k + 8) (unpack64 w2)).length = fb.length ∧
    ((m.write64 b w1).write64 (b + 8#64) w2 ⊨
      (a ↦ₛ splice (splice fb (8 * k) (unpack64 w1)) (8 * k + 8) (unpack64 w2)) ∗ F) := by
  obtain ⟨c1, h1⟩ := sat_write64' hs (8 * k) (by omega) w1
  have l1 : (splice fb (8 * k) (unpack64 w1)).length = fb.length := splice_length _ _ _ (by simp; omega)
  obtain ⟨c2, h2⟩ := sat_write64' h1 (8 * k + 8) (by omega) w2
  have e : a + BitVec.ofNat 64 (8 * k) + 8#64 = a + BitVec.ofNat 64 (8 * k + 8) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  have c2' := (sat_write64' hs (8 * k + 8) (by omega) w2).1
  have l2 := splice_length (splice fb (8 * k) (unpack64 w1)) (unpack64 w2) (8 * k + 8) (by simp; omega)
  subst hb
  rw [e]
  exact ⟨c1, c2', by rw [l2, l1], h2⟩

theorem saved_cells (a : BitVec 64) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) :
    (a ↦ₛ saved r v) = ((a ↦₆₄ r 29#5) ∗ ((a + 8#64) ↦₆₄ r 30#5) ∗
      ((a + 16#64) ↦₆₄ (v 8#5).truncate 64) ∗ ((a + 24#64) ↦₆₄ (v 9#5).truncate 64) ∗
      ((a + 32#64) ↦₆₄ (v 10#5).truncate 64) ∗ ((a + 40#64) ↦₆₄ (v 11#5).truncate 64) ∗
      ((a + 48#64) ↦₆₄ (v 12#5).truncate 64) ∗ ((a + 56#64) ↦₆₄ (v 13#5).truncate 64) ∗
      ((a + 64#64) ↦₆₄ (v 14#5).truncate 64) ∗ ((a + 72#64) ↦₆₄ (v 15#5).truncate 64)) := by
  simp only [saved, List.append_assoc, pointsToBytes_append, unpack64_length, ← pointsTo64_eq_bytes,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

theorem epiWords_decode :
    epiWords.map decode = [some (.ldpSimd .D64 8#5 9#5 (.Offset .sp 0x10#64)),
      some (.ldpSimd .D64 10#5 11#5 (.Offset .sp 0x20#64)), some (.ldpSimd .D64 12#5 13#5 (.Offset .sp 0x30#64)),
      some (.ldpSimd .D64 14#5 15#5 (.Offset .sp 0x40#64)),
      some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x50#64)), some (.ret (.gpr 30#5))] := by
  decide +kernel

/-- The epilogue at function offset `Fo`: from the frame `saved r0 v0` at `sp`, restores `d8`–`d15`
and `x29, x30`, pops the frame and returns to `r0 30`. -/
theorem epilogue {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu) {Fo : Nat}
    (S : Slice Fo epiWords)
    (hr : ∀ k, k < 6 → bsslAeadText.relocAt? (Fo + 4 * k) = none) (hFo : Fo % 4 = 0 ∧ Fo + 24 ≤ 28888)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m) (hal : sp &&& 0b1111#64 = 0#64)
    (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) {Rst : SepProp}
    (hm : m ⊨ (sp ↦ₛ saved r0 v0) ∗ Rst)
    (h : (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) (upd (upd r 29#5 (r0 29#5)) 30#5 (r0 30#5)) (sp + 80#64) ps m
        (restV v v0)) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 Fo) r sp ps m v) Q := by
  have dec := epiWords_decode
  simp only [epiWords, List.map_cons, List.map_nil, List.cons.injEq] at dec
  obtain ⟨d0, d1, d2, d3, d4, d5, -⟩ := dec
  have fe : ∀ (m' : Memory) (k : Nat) (w : BitVec 32) (ins : Instr), (P pl ex).CodeLoaded m' → k < 6 →
      epiWords[k]? = some w → decode w = some ins →
      (P pl ex).fetchMem m' (pl.base + BitVec.ofNat 64 (Fo + 4 * k)) = some ins :=
    fun m' k w ins hc hk hw hd => fetch_slice hP hc S k _ hw ⟨rfl, by omega, by omega⟩ (hr k hk) hd
  have pcs : ∀ k : Nat, pl.base + BitVec.ofNat 64 (Fo + 4 * k) + 4#64 = pl.base + BitVec.ofNat 64 (Fo + 4 * (k + 1)) := by
    intro k; rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    congr 2
  rw [saved_cells] at hm
  have g : ∀ (b w : BitVec 64) (F : SepProp), (m ⊨ (b ↦₆₄ w) ∗ F) → m.read64 b = w ∧ m.canRead b 8 = true :=
    fun b w F hh => ⟨(sat64_read hh).1, (sat64_read hh).2.1⟩
  obtain ⟨e0, r0'⟩ := g sp (r0 29#5) (((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e1, r1⟩ := g (sp + 8#64) (r0 30#5) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e2, r2⟩ := g (sp + 16#64) ((v0 8#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e3, r3⟩ := g (sp + 24#64) ((v0 9#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e4, r4⟩ := g (sp + 32#64) ((v0 10#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e5, r5⟩ := g (sp + 40#64) ((v0 11#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e6, r6⟩ := g (sp + 48#64) ((v0 12#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e7, r7⟩ := g (sp + 56#64) ((v0 13#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e8, r8⟩ := g (sp + 64#64) ((v0 14#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e9, r9⟩ := g (sp + 72#64) ((v0 15#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  have a24 : sp + 0x10#64 + 8#64 = sp + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : sp + 0x20#64 + 8#64 = sp + 40#64 := by rw [BitVec.add_assoc]; rfl
  have a56 : sp + 0x30#64 + 8#64 = sp + 56#64 := by rw [BitVec.add_assoc]; rfl
  have a72 : sp + 0x40#64 + 8#64 = sp + 72#64 := by rw [BitVec.add_assoc]; rfl
  rw [show pl.base + BitVec.ofNat 64 Fo = pl.base + BitVec.ofNat 64 (Fo + 4 * 0) by simp]
  refine reach_stepCL hrun hCL (fe m 0 _ _ hCL (by omega) rfl d0)
    (ex_ldpd_sp 8#5 9#5 _ hal (by exact r2) (by rw [a24]; exact r3)) ?_
  intro _; rw [pcs, a24, e2, e3]
  refine reach_stepCL hrun hCL (fe m 1 _ _ hCL (by omega) rfl d1)
    (ex_ldpd_sp 10#5 11#5 _ hal (by exact r4) (by rw [a40]; exact r5)) ?_
  intro _; rw [pcs, a40, e4, e5]
  refine reach_stepCL hrun hCL (fe m 2 _ _ hCL (by omega) rfl d2)
    (ex_ldpd_sp 12#5 13#5 _ hal (by exact r6) (by rw [a56]; exact r7)) ?_
  intro _; rw [pcs, a56, e6, e7]
  refine reach_stepCL hrun hCL (fe m 3 _ _ hCL (by omega) rfl d3)
    (ex_ldpd_sp 14#5 15#5 _ hal (by exact r8) (by rw [a72]; exact r9)) ?_
  intro _; rw [pcs, a72, e8, e9]
  refine reach_stepCL hrun hCL (fe m 4 _ _ hCL (by omega) rfl d4)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal r0' r1) ?_
  intro _; rw [pcs, e0, e1]
  refine reach_stepCL hrun hCL (fe m 5 _ _ hCL (by omega) rfl d5) ex_ret ?_
  intro _
  simp only [upd_apply]
  exact h hCL

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Frozen
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
set_option autoImplicit false
namespace AeadNoLeaksK9Kern.Frozen
open Arm64

theorem allPerm_iff (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m.allPerm p a n = true ↔ ∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true := by
  induction n generalizing a with
  | zero => simp [Memory.allPerm]
  | succ n ih =>
    simp only [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      rcases i with _ | i
      · simpa using h0
      · have := hs i (by omega)
        have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [e] at this
        exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      exact this


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AeadNoLeaksK9Kern.Frozen
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.IoMem
/-! # The input and output buffers of the AEAD kernels mid-run

`ioMid b y j`: the buffers of `b` (in place or separate) after the kernel has written the first `j`
bytes of its output `y`. From `IoBuf.pre` (`j = 0`) to `IoBuf.post` (`j = n`), with the input still
readable from offset `j` (in place, the unwritten output bytes are the input's), and one 16-byte or
one 1-byte store advancing `j`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem ioMid_end {b : IoBuf} (y : List (BitVec 8)) (n : Nat) (hy : y.length = n) :
    ioMid b y n = match b.mode with
      | .overlap => ⌜False⌝
      | _ => b.post (y ++ b.o.drop n) := by
  unfold ioMid IoBuf.post
  cases b.mode <;> simp [← hy]

/-- The input from offset `j` is readable, in place as the output bytes not yet written. -/
theorem ioMid_readable {b : IoBuf} {y : List (BitVec 8)} {j : Nat} {m : Memory} {F : SepProp}
    (hok : b.Ok) (hj : j ≤ y.length) (hs : m ⊨ ioMid b y j ∗ F) :
    Readable m (b.inp + BitVec.ofNat 64 j) (b.x.drop j) := by
  unfold ioMid at hs
  unfold IoBuf.Ok at hok
  cases hm : b.mode with
  | overlap => rw [hm] at hs; exact (sat_pure_sep.mp hs).1.elim
  | inPlace =>
    rw [hm] at hs hok
    obtain ⟨hio, hlen, htake⟩ := hok
    have hr := readable_take_drop (readable_of_rw hs) j (b.x.length - j)
    rw [hio]
    have e : ((y.take j ++ b.o.drop j).drop j).take (b.x.length - j) = b.x.drop j := by
      rw [List.drop_left' (by simp; omega), ← List.drop_take, htake]
    rw [e] at hr; exact hr
  | separate ro =>
    rw [hm] at hs
    have hr := readable_take_drop (readable_of_bytesIn (Satisfies.of_eq hs (by ac_rfl) :
      m ⊨ bytesIn ro b.inp b.x ∗ ((b.out ↦ₛ (y.take j ++ b.o.drop j)) ∗ F))) j b.x.length
    have e : (b.x.drop j).take b.x.length = b.x.drop j := List.take_of_length_le (by simp)
    rw [e] at hr; exact hr

theorem splice_take_drop (y o new : List (BitVec 8)) (j k : Nat) (hjy : j + k ≤ y.length)
    (hjo : j + k ≤ o.length) (hnew : new = (y.drop j).take k) :
    splice (y.take j ++ o.drop j) j new = y.take (j + k) ++ o.drop (j + k) := by
  subst hnew
  have l1 : (y.take j).length = j := by simp; omega
  have l2 : ((y.drop j).take k).length = k := by simp; omega
  unfold splice
  rw [List.take_left' l1, l2, List.drop_append, l1,
    show (y.take j).drop (j + k) = [] from List.drop_eq_nil_of_le (by rw [l1]; omega), List.nil_append,
    List.drop_drop, show j + (j + k - j) = j + k by omega, List.take_add, List.append_assoc]

theorem ioMid_len (b : IoBuf) (y : List (BitVec 8)) (j : Nat) (hj : j ≤ y.length) (hjo : j ≤ b.o.length) :
    (y.take j ++ b.o.drop j).length = b.o.length := by
  simp; omega

/-- A 16-byte store of the next output bytes. -/
theorem ioMid_write128 {b : IoBuf} {y : List (BitVec 8)} {j : Nat} {m : Memory} {F : SepProp}
    (hj : j + 16 ≤ y.length) (hjo : j + 16 ≤ b.o.length) (hs : m ⊨ ioMid b y j ∗ F) (w : BitVec 128)
    (hw : leBytes 16 w = (y.drop j).take 16) :
    m.canWrite (b.out + BitVec.ofNat 64 j) 16 = true ∧
      (m.write128 (b.out + BitVec.ofNat 64 j) w ⊨ ioMid b y (j + 16) ∗ F) := by
  have hl := ioMid_len b y j (by omega) (by omega)
  unfold ioMid at hs ⊢
  cases hm : b.mode with
  | overlap => rw [hm] at hs; exact (sat_pure_sep.mp hs).1.elim
  | inPlace =>
    rw [hm] at hs
    have h := sat_write128 hs j (by omega) w
    rw [splice_take_drop y b.o _ j 16 hj hjo hw] at h
    exact h
  | separate ro =>
    rw [hm] at hs
    have h := sat_write128 (Satisfies.of_eq hs (by ac_rfl) :
      m ⊨ (b.out ↦ₛ (y.take j ++ b.o.drop j)) ∗ (bytesIn ro b.inp b.x ∗ F)) j (by omega) w
    rw [splice_take_drop y b.o _ j 16 hj hjo hw] at h
    exact ⟨h.1, Satisfies.of_eq h.2 (by ac_rfl)⟩

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.PolyMath
/-! # Poly1305 message accounting for the AEAD kernels

`accumulate` (RFC 8439's loop) over a message cut into 16-byte blocks, the AEAD's padded message,
and the final reduction modulo `2^130 - 5`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `accumulate` of a nonempty message depends on the start only modulo `p`. -/
theorem accumulate_mod (r a a' : Nat) (m : List (BitVec 8)) (hm : m ≠ []) (h : a % p1305 = a' % p1305) :
    accumulate r a m = accumulate r a' m := by
  unfold accumulate
  have hpos : 0 < (m.length + 15) / 16 := by
    have : 0 < m.length := List.length_pos_iff.mpr hm
    omega
  obtain ⟨n, hn⟩ : ∃ n, (m.length + 15) / 16 = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hn, List.range_succ_eq_map, List.foldl_cons, List.foldl_cons]
  congr 1
  simp only [Nat.mul_zero, List.drop_zero]
  rw [Nat.mul_mod, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod]

theorem accumulate_mod_p (r a : Nat) (m : List (BitVec 8)) (hm : m ≠ []) :
    accumulate r a m = accumulate r (a % p1305) m :=
  accumulate_mod r a _ m hm (Nat.mod_mod _ _).symm

/-- The accumulator after all blocks: `accumulate` of a nonempty message is reduced. -/
theorem accumulate_lt (r a : Nat) (M : List (BitVec 8)) (hM : M ≠ []) : accumulate r a M < p1305 := by
  rw [accumulate_mod_p r a M hM]
  unfold accumulate
  have hpos : 0 < (M.length + 15) / 16 := by
    have : 0 < M.length := List.length_pos_iff.mpr hM
    omega
  obtain ⟨n, hn⟩ : ∃ n, (M.length + 15) / 16 = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hn, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact Nat.mod_lt _ (by unfold p1305; decide)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.PolyRegs
/-! # Poly1305 register arithmetic of the AEAD kernels around `poly_mul`

`poly_add` (`adds x8, x8, m0; adcs x9, x9, m1; adc x10, x10, x15` with `x15 = 1`) adds a 16-byte
block and `2^128` exactly; the final reduction (`adds x11, x8, #5; sbcs x12, x9, -1; sbcs x13, x10, 3;
csel .. hs`) leaves `acc mod p` in its low 128 bits; `adds/adcs` with `s` gives the tag. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw Poly1305Boringssl

theorem adcV_toNat (x y : BitVec 64) (c : Bool) :
    (adcV x y c).toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := awc_fst x y c

theorem adcC_toNat (x y : BitVec 64) (c : Bool) :
    (adcC x y c).toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := awc_snd x y c

/-- `poly_add` of the block `m0 + 2^64 m1` (with the `2^128` bit through `x15 = 1`). -/
theorem polyAdd_val (a0 a1 a2 m0 m1 one : BitVec 64) (h2 : a2.toNat ≤ 4) (h1 : one.toNat = 1) :
    (adcV a2 one (adcC a1 m1 (adcC a0 m0 false))).toNat ≤ 6 ∧
    acc3 (adcV a0 m0 false) (adcV a1 m1 (adcC a0 m0 false)) (adcV a2 one (adcC a1 m1 (adcC a0 m0 false))) =
      acc3 a0 a1 a2 + (m0.toNat + 2 ^ 64 * m1.toNat) + 2 ^ 128 := by
  unfold acc3
  have e0 := adcV_toNat a0 m0 false
  have c0 := adcC_toNat a0 m0 false
  have e1 := adcV_toNat a1 m1 (adcC a0 m0 false)
  have c1 := adcC_toNat a1 m1 (adcC a0 m0 false)
  have e2 := adcV_toNat a2 one (adcC a1 m1 (adcC a0 m0 false))
  have b0 := a0.isLt; have b1 := a1.isLt; have b3 := m0.isLt; have b4 := m1.isLt
  generalize adcC a0 m0 false = k0 at *
  generalize adcC a1 m1 k0 = k1 at *
  have hk0 : k0.toNat ≤ 1 := Bool.toNat_le k0
  have hk1 : k1.toNat ≤ 1 := Bool.toNat_le k1
  simp only [Bool.toNat_false, Nat.add_zero, Nat.reducePow] at *
  omega

/-- The final reduction: with `x10 ≤ 4` (so `acc < 2 p`), the selected low limbs are those of
`acc mod p`. `y1` and `y2` are the subtrahends' complements (`~(-1) = 0`, `~3 = 2^64 - 4`). -/
theorem finalReduce_val (a0 a1 a2 y1 y2 : BitVec 64) (h2 : a2.toNat ≤ 4) (hy1 : y1.toNat = 0)
    (hy2 : y2.toNat = 2 ^ 64 - 4) (five : BitVec 64) (h5 : five.toNat = 5) :
    let c0 := adcC a0 five false
    let c1 := adcC a1 y1 c0
    let c2 := adcC a2 y2 c1
    (if c2 = true then adcV a0 five false else a0).toNat +
      2 ^ 64 * (if c2 = true then adcV a1 y1 c0 else a1).toNat =
      acc3 a0 a1 a2 % p1305 % 2 ^ 128 := by
  intro c0 c1 c2
  unfold acc3 p1305
  have e0 := adcV_toNat a0 five false
  have k0 := adcC_toNat a0 five false
  have e1 := adcV_toNat a1 y1 c0
  have k1 := adcC_toNat a1 y1 c0
  have k2 := adcC_toNat a2 y2 c1
  have b0 := a0.isLt; have b1 := a1.isLt
  have hc0 : c0.toNat ≤ 1 := Bool.toNat_le c0
  have hc1 : c1.toNat ≤ 1 := Bool.toNat_le c1
  have hc2 : c2.toNat ≤ 1 := Bool.toNat_le c2
  simp only [Bool.toNat_false, Nat.add_zero, Nat.reducePow] at *
  rw [h5] at e0 k0; rw [hy1] at e1 k1; rw [hy2] at k2
  simp only [Nat.reducePow, Nat.reduceSub] at *
  change c0.toNat = _ at k0; change c1.toNat = _ at k1; change c2.toNat = _ at k2
  cases hc : c2
  · rw [hc] at k2; simp only [Bool.toNat_false, Bool.false_eq_true, ↓reduceIte] at k2 ⊢
    have hlt : a0.toNat + 18446744073709551616 * a1.toNat + 340282366920938463463374607431768211456 * a2.toNat <
        1361129467683753853853498429727072845819 := by
      rcases Nat.lt_or_ge a2.toNat 3 with h | h
      · omega
      · have : c1.toNat = 0 := by omega
        have : a2.toNat = 3 := by omega
        rcases Nat.lt_or_ge c0.toNat 1 with h' | h'
        · omega
        · omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [hc] at k2; simp only [Bool.toNat_true, ↓reduceIte] at k2 ⊢
    have hge : 1361129467683753853853498429727072845819 ≤
        a0.toNat + 18446744073709551616 * a1.toNat + 340282366920938463463374607431768211456 * a2.toNat := by
      rcases Nat.lt_or_ge a2.toNat 4 with h | h
      · have : c1.toNat = 1 := by omega
        have : a2.toNat = 3 := by omega
        have : c0.toNat = 1 := by omega
        omega
      · omega
    have hlt : a0.toNat + 18446744073709551616 * a1.toNat + 340282366920938463463374607431768211456 * a2.toNat <
        2 * 1361129467683753853853498429727072845819 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hge (by omega))]
    have hD0 := hge
    generalize hD : a0.toNat + 18446744073709551616 * a1.toNat + 340282366920938463463374607431768211456 * a2.toNat
      - 1361129467683753853853498429727072845819 = D at hge hlt ⊢
    have := Nat.div_add_mod D 340282366920938463463374607431768211456
    have := Nat.mod_lt D (show 0 < 340282366920938463463374607431768211456 by decide)
    omega

/-- Adding `s`: the two low limbs of `f + s`. -/
theorem addS_val (f0 f1 s0 s1 : BitVec 64) :
    (adcV f0 s0 false).toNat + 2 ^ 64 * (adcV f1 s1 (adcC f0 s0 false)).toNat =
      (f0.toNat + 2 ^ 64 * f1.toNat + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 := by
  have e0 := adcV_toNat f0 s0 false
  have k0 := adcC_toNat f0 s0 false
  have e1 := adcV_toNat f1 s1 (adcC f0 s0 false)
  have b0 := f0.isLt; have b1 := f1.isLt; have b2 := s0.isLt; have b3 := s1.isLt
  generalize adcC f0 s0 false = k at *
  have hk : k.toNat ≤ 1 := Bool.toNat_le k
  simp only [Bool.toNat_false, Nat.add_zero, Nat.reducePow] at *
  omega

/-- `num_to_16_le_bytes` sees only the value modulo `2^128`. -/
theorem numTo16LeBytes_mod (a : Nat) : numTo16LeBytes (a % 2 ^ 128) = numTo16LeBytes a := by
  simp only [numTo16LeBytes, List.map_inj_left, List.mem_range]
  intro i hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have h : 2 ^ 128 = 256 ^ i * (256 * 256 ^ (15 - i)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- The tag the kernels store: from `A ≡ accumulate r 0 msg`, the reduced limbs `f` of `A`, and
`s = s0 + 2^64 s1`. -/
theorem tag_bytes (A r : Nat) (msg : List (BitVec 8)) (hm : msg ≠ [])
    (hA : A % p1305 = accumulate r 0 msg % p1305) (f0 f1 s0 s1 : BitVec 64)
    (hf : f0.toNat + 2 ^ 64 * f1.toNat = A % p1305 % 2 ^ 128) :
    numTo16LeBytes ((adcV f0 s0 false).toNat + 2 ^ 64 * (adcV f1 s1 (adcC f0 s0 false)).toNat) =
      numTo16LeBytes (accumulate r 0 msg + (s0.toNat + 2 ^ 64 * s1.toNat)) := by
  have hA' : A % p1305 = accumulate r 0 msg := by rw [hA, Nat.mod_eq_of_lt (accumulate_lt r 0 msg hm)]
  rw [addS_val, hf, hA', ← numTo16LeBytes_mod (accumulate r 0 msg + _)]
  congr 1
  generalize accumulate r 0 msg = X
  generalize s0.toNat + 2 ^ 64 * s1.toNat = S
  omega

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

theorem simdLoadRegs_status_pc (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).status = s.status ∧ (simdLoadRegs sz m n vt ea s).pc = s.pc
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_status_pc sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_ldpx (a b : Reg) (addr : AddrMode) : Good (.ldp .W64 false a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.readSized, State.writeReg] <;> rfl
  · simp only [eff, State.advancePC, writeReg64_status, wbk_status]
  · simp only [eff, State.advancePC, writeReg64_pc, wbk_pc]

theorem good_stpx (a b : Reg) (addr : AddrMode) : Good (.stp .W64 a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.writeSized] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_multi (l q : Bool) (size : BitVec 2) (n : Nat) (rn : Reg) (post : Bool) (rm vt : BitVec 5) :
    Good (.simdLdSt1Multi l q size n rn post rm vt) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 28888 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : bsslAeadText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AeadNoLeaksK9Fw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AeadNoLeaksK9Fw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AeadNoLeaksK9Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AeadNoLeaksK9Fw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AeadNoLeaksK9Fw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

/-- Writing a general register outside `B`. -/
theorem rel_wgpr {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 5} (ha : a ∉ B) (x : BitVec 64) : Rel B s0 d (s.writeReg64 (.gpr a) x) := by
  refine ⟨fun n hn => ?_, r.sp, r.al, r.mono⟩
  have hne : n ≠ a := fun e => ha (e ▸ hn)
  by_cases h : a = 31#5
  · subst h; simp only [State.writeReg64, beq_self_eq_true, if_true]; exact r.regs n hn
  · simp only [State.writeReg64, beq_iff_eq, h, if_false, RegFile.write, hne]
    exact r.regs n hn

theorem simdLoadRegs_rest (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).regs = s.regs ∧ (simdLoadRegs sz m n vt ea s).sp = s.sp ∧
        (simdLoadRegs sz m n vt ea s).mem = s.mem
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    exact simdLoadRegs_rest sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))

theorem one_ldpx_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) (ha : a ∉ B) (hb : b ∉ B) :
    One B (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 8, false⟩, ⟨some n, d n + off.toNat + 8, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (addr_off r hn h31 off),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + off + 8#64 = _
    rw [addr_off r hn h31 off, BitVec.add_assoc, BitVec.ofNat_add (d n + off.toNat) 8]
  · exact rel_of (rel_wgpr (rel_wgpr r ha _) hb _) rfl rfl (Mono.refl _)

theorem one_ldpx_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) (ha : a ∉ B) (hb : b ∉ B) :
    One B (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 8, false⟩, ⟨some n, d n + 8, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 8#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 8]
  · exact rel_of (rel_wgpr (rel_wgpr (rel_write r hn h31 off) ha _) hb _) rfl rfl (Mono.refl _)

theorem one_stpx_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 8, true⟩, ⟨some n, d n + off.toNat + 8, 8, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_cons_self ..)) (addr_off r hn h31 off),
    perm_wr r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + off + 8#64 = _
    rw [addr_off r hn h31 off, BitVec.add_assoc, BitVec.ofNat_add (d n + off.toNat) 8]
  · exact rel_of r rfl rfl (Mono.trans (mono_write64 _ _ _) (mono_write64 _ _ _))

/-! ## The ChaCha20-Poly1305 kernels' extra shapes

Base-register offsets are natural numbers read modulo `2^64` (`BitVec.ofNat 64`): a decrement
(`sub xn, xn, #imm`, `ldrb wt, [xn, #-1]!`) adds `2^64 - imm` and reduces modulo `2^64`. -/

theorem mono_storeRegs (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory),
      Mono m (simdStoreRegs .Q128 rd k vt ea m)
  | 0, _, _, m => Mono.refl m
  | k + 1, vt, ea, m => by
    rw [simdStoreRegs]
    exact Mono.trans (mono_write128 m ea (rd vt)) (mono_storeRegs rd k _ _ _)

/-- `ld1 {vt.16b, …}, [xn], #16k`. -/
theorem one_ld1n_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (k : Nat) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz k (.gpr n) true 31#5 vt) d
      (upd d n (d n + (BitVec.ofNat 64 (k * 16)).toNat)) [⟨some n, d n, k * 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have hl := simdLoadRegs_rest (SimdMemSize.ofQ true) s.mem k vt (s.readReg64 (.gpr n)) s
  have r1 := rel_of r hl.1 hl.2.1 (by rw [hl.2.2]; exact Mono.refl _)
  have r2 := rel_write r1 hn h31 (BitVec.ofNat 64 (k * 16))
  have e2 : ∀ ea : BitVec 64, (simdLoadRegs (SimdMemSize.ofQ true) s.mem k vt ea s).readReg64 (.gpr n) =
      s.readReg64 (.gpr n) := fun ea => by
    have := (simdLoadRegs_rest (SimdMemSize.ofQ true) s.mem k vt ea s).1
    rw [AeadNoLeaksK9Fw.readGpr_eq _ n h31, AeadNoLeaksK9Fw.readGpr_eq _ n h31, this]
  rw [e2] at r2
  exact rel_of r2 rfl rfl (Mono.refl _)

/-- `st1 {vt.16b, …}, [xn], #16k`. -/
theorem one_st1n_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (k : Nat) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz k (.gpr n) true 31#5 vt) d
      (upd d n (d n + (BitVec.ofNat 64 (k * 16)).toNat)) [⟨some n, d n, k * 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (simdStoreRegs .Q128 s.readVReg128 k vt (s.readReg64 (.gpr n)) s.mem)) :=
    rel_of r rfl rfl (mono_storeRegs _ _ _ _ _)
  exact rel_of (rel_write r1 hn h31 (BitVec.ofNat 64 (k * 16))) rfl rfl (Mono.refl _)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run2
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach cpu (P pl ex) s' Q) is s)
    (hgk : gateOk is = true := by decide +kernel) : Reach cpu (P pl ex) s Q := by
  refine reach_chain' is s hg (gate_of_ok hcpu hgk) hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-- An unconditional branch. -/
theorem reach_b {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.b off))
    (k : Reach cpu p { s with pc := s.pc + off } Q) : Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_b]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

theorem cond_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt ≤ a.toInt) := by
  have h : (AddWithCarry64 a (~~~b) true).2.n = (a - b).msb := by
    show (AddWithCarry64 a (~~~b) true).1.msb = _
    rw [awc_sub]
  have hv : (AddWithCarry64 a (~~~b) true).2.v =
      ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) := by
    show (_ != (AddWithCarry64 a (~~~b) true).1.msb) = _
    rw [awc_sub]; rfl
  have hs : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) =
      a.signExtend 65 - b.signExtend 65 := by
    rw [BitVec.signExtend_not (by omega : 0 < 64), BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have hw : (a.signExtend 65 - b.signExtend 65).toInt = a.toInt - b.toInt := by
    have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
    have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  show ((AddWithCarry64 a (~~~b) true).2.n == (AddWithCarry64 a (~~~b) true).2.v) = _
  rw [h, hv, hs]
  have m65 : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt - b.toInt < 0) := by
    rw [BitVec.msb_eq_toInt, hw]
  have m64 : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [m65, m64, BitVec.toInt_sub]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have key : (decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) ==
      (decide (a.toInt - b.toInt < 0) != decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0))) =
      !(decide (a.toInt - b.toInt < 0)) := by
    cases decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) <;>
      cases decide (a.toInt - b.toInt < 0) <;> rfl
  rw [key, ← decide_not, decide_eq_decide]
  omega

theorem cond_lt (a b : BitVec 64) :
    ConditionHolds .LT (AddWithCarry64 a (~~~b) true).2 = decide (a.toInt < b.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .LT ps = !(ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, ← decide_not, decide_eq_decide]
  omega

theorem cond_gt (a b : BitVec 64) :
    ConditionHolds .GT (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt < a.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .GT ps = (!ps.z && ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, res_eq]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.RunOff
/-! # Regions at an offset from a base register (for generated segments) -/

set_option autoImplicit false

namespace AeadNoLeaksK9Kern
open Arm64 AeadNoLeaksK9Fw

theorem Rd.perm_off {s : State} {b : Option (BitVec 5)} {c o len n : Nat}
    (h : Rd s.mem (baseVal s b + BitVec.ofNat 64 c) n) (hl : c ≤ o ∧ o - c + len ≤ n) :
    Perm0 s ⟨b, o, len, false⟩ := by
  have := h (o - c) len hl.2
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hl.1] at this
  exact this

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Sym
/-! # The symbolic executor of the ChaCha20-Poly1305 kernels

`T.run is T.init` executes the instruction list `is` symbolically (by evaluation, `decide +kernel`):
the result `σ` holds, for each register, an expression (`T.E` for vector, `T.A` for general
registers) over the entry state, the memory as a chain of stores (`T.M`), and the flags.
`T.run_agree` (soundness): `T.Agree s (runI is s) σ`, i.e. every register of the state after the
block (`runI`, the success branch of every memory access) is the denotation of its expression.

The denotations use the named operations of `Ops.lean` (`add4s`, `rev32h`, `sli4s`, `tbl1`,
`mulLo`, `umulh`, `adcV`, `adcC`, ...) and BitVec `^^^ &&& ||| ~~~ + - >>>`, plus the few
operations below that `Ops.lean` lacks (`extr64`, `cselF`, `ldb`, `umovW`, `insE`).

**Flags and carries.** `σ.f = some (x, y, c)` means the flags are those of
`AddWithCarry64 x y c` (`ADDS x, y`: `(x, y, false)`; `SUBS x, y`: `(x, ~~~y, true)`;
`ADCS x, y`: `(x, y, carry-in)`; `SBCS x, y`: `(x, ~~~y, carry-in)`); `none`: the entry flags.
A carry-in is a `T.C`: a literal, the entry carry, or `carry x y c` (the carry out of
`AddWithCarry64 x y c`, denoted `adcC`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw

/-! ## Operations not in `Ops.lean` -/

theorem cselF_cs (x y : BitVec 64) (c : Bool) (a b : BitVec 64) :
    cselF .CS x y c a b = if adcC x y c = true then a else b := rfl

namespace T

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

section
variable {s0 s : State} {σ : SSt}

theorem cin_ok (h : Agree s0 s σ) : s.pstate.c = σ.cin.den s0 := by
  rw [h.f]
  unfold SSt.cin flagsDen
  rcases σ.f with _ | ⟨x, y, c⟩ <;> rfl

theorem rdX_ok (h : Agree s0 s σ) {r : Reg} {a : A} (e : rdX σ r = some a) : s.readReg64 r = a.den s0 := by
  cases r with
  | gpr n =>
    simp only [rdX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      rw [AeadNoLeaksK9Fw.readGpr_eq s n hn]; exact h.x n
  | xzr => cases e; rfl
  | sp => cases e; exact h.sp

theorem ag_adv (h : Agree s0 s σ) : Agree s0 s.advancePC σ := ⟨h.v, h.x, h.m, h.f, h.sp⟩

theorem ag_wv (h : Agree s0 s σ) (d : BitVec 5) (e : E) {x : BitVec 128} (hx : x = e.den s0) :
    Agree s0 (s.writeVReg128 d x) (σ.setV d e) := by
  refine ⟨fun j => ?_, h.x, h.m, h.f, h.sp⟩
  show (if j = d then x else s.vregs.regs j) = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem ag_wx (h : Agree s0 s σ) {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ') {x : BitVec 64}
    (hx : x = a.den s0) : Agree s0 (s.writeReg64 r x) σ' := by
  cases r with
  | gpr n =>
    simp only [wrX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      have hw : s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
        have := AeadNoLeaksK9Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
        rw [AeadNoLeaksK9Fw.mkS_self, if_neg hn] at this
        exact this
      rw [hw]
      refine ⟨h.v, fun k => ?_, h.m, h.f, h.sp⟩
      show upd s.regs.regs n x k = (upd σ.x n a k).den s0
      unfold upd
      split
      · exact hx
      · exact h.x k
  | xzr => cases e; exact ⟨h.v, h.x, h.m, h.f, h.sp⟩
  | sp => cases e

theorem ag_ps (h : Agree s0 s σ) (t : A × A × C) {ps : PState} (hp : ps = flagsDen s0 (some t)) :
    Agree s0 (s.setPState ps) (σ.setF t) := ⟨h.v, h.x, h.m, hp, h.sp⟩

theorem ag_mem (h : Agree s0 s σ) (me : M) {mm : Memory} (hm : mm = me.den s0) :
    Agree s0 (s.setMem mm) (σ.setM me) := ⟨h.v, h.x, hm, h.f, h.sp⟩

theorem addOff_den (b : A) (off : BitVec 64) : (addOff b off).den s0 = b.den s0 + off := by
  unfold addOff
  split
  · rename_i h; subst h; simp
  · rfl

/-- A vector instruction writing `d`. -/
theorem ag_v1 (h : Agree s0 s σ) {i : Instr} {d : BitVec 5} {e : E} (x : BitVec 128)
    (he : eff i s = (s.writeVReg128 d x).advancePC) (hx : x = e.den s0) : Agree s0 (eff i s) (σ.setV d e) := by
  rw [he]; exact ag_adv (ag_wv h d e hx)

/-- An integer instruction writing `r`. -/
theorem ag_x1 (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (x : BitVec 64) (he : eff i s = (s.writeReg64 r x).advancePC) (hx : x = a.den s0) :
    Agree s0 (eff i s) σ' := by
  rw [he]; exact ag_adv (ag_wx h e hx)

/-- An integer instruction writing `r` and the flags. -/
theorem ag_xf (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (t : A × A × C) (x : BitVec 64) (ps : PState)
    (he : eff i s = ((s.writeReg64 r x).setPState ps).advancePC) (hx : x = a.den s0)
    (hp : ps = flagsDen s0 (some t)) : Agree s0 (eff i s) (σ'.setF t) := by
  rw [he]; exact ag_adv (ag_ps (ag_wx h e hx) t hp)

end

/-! ## Vector instructions -/

theorem snd_three {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {rm opc rn rd : BitVec 5} (hs : sThree q u size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdThreeSame q u size rm opc rn rd) s) σ' := by
  unfold sThree at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · refine ag_v1 h (s.readVReg128 rn ^^^ s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; simp only [BitVec.xor_self]; rfl
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (s.readVReg128 rn &&& s.readVReg128 rm) rfl (by simp only [E.den, ← h.v]; rfl)
  · refine ag_v1 h (s.readVReg128 rn ||| s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; rw [BitVec.or_self]; exact h.v rn
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (add4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sub4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_two {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {opc rn rd : BitVec 5} (hs : sTwo q u size opc rn rd σ = some σ') :
    Agree s0 (eff (.simdTwoRegMisc q u size opc rn rd) s) σ' := by
  unfold sTwo at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (~~~(s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (rev32h (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_shift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {immh : BitVec 4}
    {immb : BitVec 3} {opc rn rd : BitVec 5} (hs : sShift q op immh immb opc rn rd σ = some σ') :
    Agree s0 (eff (.simdImmShift q op immh immb opc rn rd) s) σ' := by
  unfold sShift at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (ushr4s 20 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (ushr4s 25 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 12 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 7 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_ext {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sExt q rm imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdExt q rm imm4 rn rd) s) σ' := by
  unfold sExt at hs
  cases q
  · cases hs
  · simp only [if_true, Option.some.injEq] at hs; subst hs
    exact ag_v1 h (ext16 (s.readVReg128 rn) (s.readVReg128 rm) imm4.toNat) rfl
      (by simp only [E.den, ← h.v]; rfl)

theorem snd_perm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {size : BitVec 2}
    {rm : BitVec 5} {opc : BitVec 3} {rn rd : BitVec 5} (hs : sPerm q size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdPermute q size rm opc rn rd) s) σ' := by
  unfold sPerm at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (zipE 32 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 32 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem tbl_eq (s : State) (rm rn rd : BitVec 5) :
    eff (.simdTbl true rm 0#2 false rn rd) s =
      (s.writeVReg128 rd (tbl1 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  show (s.writeVReg128 rd _).advancePC = _
  congr 2
  have key : ∀ (i ix : Nat), (if ix < 16 * ((0#2).toNat + 1) then
      s.readVReg128 (rn + BitVec.ofNat 5 (ix / 16)) >>> (ix % 16 * 8) &&& 255#128
      else if false = true then s.readVReg128 rd >>> (i * 8) &&& 255#128 else 0#128) =
      (if ix < 16 * 1 then (s.readVReg128 rn >>> ((ix % 16) * 8)) &&& 0xff#128 else 0#128) := by
    intro i ix
    by_cases hlt : ix < 16
    · rw [if_pos (by simpa using hlt), if_pos (by simpa using hlt), Nat.div_eq_of_lt hlt]
      simp
    · have h1 : ¬ ix < 16 * ((0#2).toNat + 1) := by simpa using hlt
      have h2 : ¬ ix < 16 * 1 := by simpa using hlt
      simp only [h1, h2, if_false, Bool.false_eq_true]
  simp only [key]
  rfl

theorem snd_tbl {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5} {len : BitVec 2}
    {isTbx : Bool} {rn rd : BitVec 5} (hs : sTbl q rm len isTbx rn rd σ = some σ') :
    Agree s0 (eff (.simdTbl q rm len isTbx rn rd) s) σ' := by
  unfold sTbl at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  exact ag_v1 h _ (tbl_eq s rm rn rd) (by simp only [E.den, ← h.v]; rfl)

theorem snd_ins {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {imm5 : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sIns q op imm5 imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdInsDup q op imm5 imm4 rn rd) s) σ' := by
  unfold sIns at hs
  split at hs
  · exact ag_x1 h hs (umovW 8 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 1 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  all_goals first
    | (obtain ⟨a, ha, hs⟩ := Option.map_eq_some_iff.mp hs
       subst hs
       have hx := rdX_ok h ha
       first
         | exact ag_v1 h (insX 8 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 32 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 1 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | skip)
    | (simp only [Option.some.injEq] at hs; subst hs
       exact ag_v1 h (insE 32 0 0 (s.readVReg128 rn) (s.readVReg128 rd)) rfl
         (by simp only [E.den, ← h.v]; rfl))
    | cases hs
  · refine ag_v1 h (dup4s (s.readReg64 (Reg.fromZRBits rn))) rfl ?_
    simp only [E.den, ← hx]

/-! ## Integer instructions -/

theorem snd_carry {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} (hs : sCarry w op rd rn rm σ = some σ') :
    Agree s0 (eff (.addSubCarry w op rd rn rm) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  have hc := cin_ok h
  cases op
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)

theorem snd_addShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sAddShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.addSubShift w op rd rn rm sh amt) s) σ' := by
  unfold sAddShift at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_false_fst, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1
        (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).2 rfl
        (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).2 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
  · cases hs

theorem snd_imm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn : Reg} {imm : BitVec 12} {sh : Bool} (hs : sImm w op rd rn imm sh σ = some σ') :
    Agree s0 (eff (.addSubImm w op rd rn imm sh) s) σ' := by
  unfold sImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1 rfl
        (by rw [awc_false_fst, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1
        (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).2 rfl
        (by rw [hx]; rfl) (by rw [hx]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1 rfl
        (by rw [awc_sub, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).2 rfl
        (by rw [awc_sub, hx]; rfl) (by rw [hx]; rfl)
  · cases hs

theorem snd_logImm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64} (hs : sLogImm w op rd rn mask σ = some σ') :
    Agree s0 (eff (.logicalImm w op rd rn mask) s) σ' := by
  unfold sLogImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    exact ag_x1 h hs (s.readReg64 rn &&& mask) rfl (by rw [hx]; rfl)
  · exact ag_x1 h hs (0#64 ||| mask) rfl (by rw [BitVec.zero_or]; rfl)
  · cases hs

theorem snd_logShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sLogShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.logicalShift w op rd rn rm sh amt) s) σ' := by
  unfold sLogShift at hs
  split at hs
  · obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hy := rdX_ok h hb
    exact ag_x1 h hs (0#64 ||| (s.readReg64 rm <<< 0)) rfl
      (by rw [BitVec.shiftLeft_zero, BitVec.zero_or, hy])
  · cases hs

theorem snd_movz {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : MoveWideOp}
    {rd : Reg} {imm : BitVec 16} {hw : Nat} (hs : sMovz w op rd imm hw σ = some σ') :
    Agree s0 (eff (.moveWide w op rd imm hw) s) σ' := by
  unfold sMovz at hs
  split at hs
  · exact ag_x1 h hs ((imm.zeroExtend 64) <<< hw) rfl rfl
  · cases hs

theorem ubfm_lsr (dst src : BitVec 64) (r : Nat) (hr : r < 64) :
    evalBitfield .W64 .UBFM dst src r 63 = src >>> r := by
  simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]

theorem snd_bf {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : BitfieldOp}
    {rd rn : Reg} {immr imms : Nat} (hs : sBf w op rd rn immr imms σ = some σ') :
    Agree s0 (eff (.bitfield w op rd rn immr imms) s) σ' := by
  unfold sBf at hs
  split at hs
  · split at hs
    · rename_i hr
      obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
      have hx := rdX_ok h ha
      exact ag_x1 h hs (evalBitfield .W64 .UBFM (s.readReg64 rd) (s.readReg64 rn) immr 63) rfl
        (by rw [ubfm_lsr _ _ _ hr, hx]; rfl)
    · cases hs
  · cases hs

theorem snd_extr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {rd rn rm : Reg} {lsb : Nat}
    (hs : sExtr w rd rn rm lsb σ = some σ') : Agree s0 (eff (.extr w rd rn rm lsb) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  exact ag_x1 h hs (extr64 (s.readReg64 rn) (s.readReg64 rm) lsb) rfl (by rw [hx, hy]; rfl)

theorem snd_dp3 {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : DataProc3Op}
    {rd rn rm ra : Reg} (hs : sDp3 w op rd rn rm ra σ = some σ') :
    Agree s0 (eff (.dataProc3 w op rd rn rm ra) s) σ' := by
  unfold sDp3 at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (mulLo (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (umulh (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · cases hs

theorem snd_csel {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : CondSelectOp}
    {rd rn rm : Reg} {cc : CondCode} (hs : sCsel w op rd rn rm cc σ = some σ') :
    Agree s0 (eff (.condSelect w op rd rn rm cc) s) σ' := by
  unfold sCsel at hs
  split at hs
  · rename_i x y c hf
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    have hp : s.pstate = (AddWithCarry64 (x.den s0) (y.den s0) (c.den s0)).2 := by rw [h.f, hf]; rfl
    exact ag_x1 h hs (if ConditionHolds cc s.pstate = true then s.readReg64 rn else s.readReg64 rm) rfl
      (by rw [hx, hy, hp]; rfl)
  · cases hs

/-! ## Memory instructions -/

theorem snd_ldp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {signed : Bool}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sLdp w signed rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.ldp w signed rt1 rt2 addr) s) σ' := by
  unfold sLdp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.Offset (.gpr n) off)) s =
        ((s.writeReg64 rt1 (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h1 (by simp only [A.den, M.den, addOff_den, ← h.m, hb])) hs
      (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt1
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) h1
      (by simp only [A.den, M.den, ← h.m, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_stp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sStp w rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.stp w rt1 rt2 addr) s) σ' := by
  unfold sStp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    have e : eff (.stp .W64 rt1 rt2 (.Offset (.gpr n) off)) s =
        (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n) + off) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + off + 8#64) (s.readReg64 rt2))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_mem h _ (by simp only [A.den, M.den, addOff_den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.stp .W64 rt1 rt2 (.PostIndex (.gpr n) off)) s =
        ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + 8#64) (s.readReg64 rt2))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
      hs (by simp only [A.den, hb]))
  · cases hs

theorem snd_ldr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {sz : MemWidth}
    {signed : Bool} {rt : Reg} {addr : AddrMode} (hs : sLdr w sz signed rt addr σ = some σ') :
    Agree s0 (eff (.ldr w sz signed rt addr) s) σ' := by
  unfold sLdr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.ldr .W64 .X64 false rt (.Offset (.gpr n) off)) s =
        (s.writeReg64 rt (s.mem.read64 (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx h hs (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldr .W32 .B8 false rt (.PreIndex (.gpr n) off)) s =
        ((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt
          (ldb s.mem (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_str {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (hs : sStr sz rt addr σ = some σ') : Agree s0 (eff (.str sz rt addr) s) σ' := by
  unfold sStr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.str .B8 rt (.PostIndex (.gpr n) off)) s =
        ((s.setMem (s.mem.writeSized .B8 (s.readReg64 (.gpr n)) (s.readReg64 rt))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha])) hs
      (by simp only [A.den, hb]))
  · cases hs

theorem ldRegs_ok {s0 : State} (m : M) (mem : Memory) (hm : mem = m.den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (s : State) (σ : SSt) (ea : BitVec 64),
      Agree s0 s σ → ea = b.den s0 + off →
      Agree s0 (simdLoadRegs .Q128 mem k vt ea s) (ldRegs m k vt b off σ)
  | 0, _, _, _, _, _, h, _ => h
  | k + 1, vt, off, s, σ, ea, h, he => by
    rw [simdLoadRegs, ldRegs]
    refine ldRegs_ok m mem hm b k (vt + 1#5) (off + 16#64) _ _ _ (ag_wv h vt _ ?_) ?_
    · simp only [E.den, addOff_den, ← hm, ← he]; rfl
    · rw [he, BitVec.add_assoc]

theorem stRegs_ok {s0 : State} (rd : BitVec 5 → BitVec 128) (vals : BitVec 5 → E)
    (hv : ∀ j, rd j = (vals j).den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (mem : Memory) (me : M) (ea : BitVec 64),
      mem = me.den s0 → ea = b.den s0 + off →
      simdStoreRegs .Q128 rd k vt ea mem = (stRegs vals k vt b off me).den s0
  | 0, _, _, _, _, _, hm, _ => hm
  | k + 1, vt, off, mem, me, ea, hm, he => by
    rw [simdStoreRegs, stRegs]
    refine stRegs_ok rd vals hv b k (vt + 1#5) (off + 16#64) _ _ _ ?_ ?_
    · simp only [M.den, addOff_den, ← hm, ← he, ← hv]; rfl
    · rw [he, BitVec.add_assoc]

theorem snd_multi {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {isLoad q : Bool} {size : BitVec 2}
    {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (hs : sMulti isLoad q nregs rn postIdx rm vt σ = some σ') :
    Agree s0 (eff (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) σ' := by
  unfold sMulti at hs
  split at hs
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    cases hs
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) false rm vt) s =
        (simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).advancePC := rfl
    rw [e]
    exact ag_adv (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero]))
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) true 31#5 vt) s =
        ((simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero])) hs ?_)
    simp only [A.den, hb]
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi false true size nregs (.gpr n) true 31#5 vt) s =
        ((s.setMem (simdStoreRegs .Q128 s.readVReg128 nregs vt (s.readReg64 (.gpr n)) s.mem)).writeReg64
          (.gpr n) (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ag_mem h _ ?_) hs ?_)
    · exact stRegs_ok _ _ h.v _ _ _ _ _ _ _ h.m (by rw [hb, BitVec.add_zero])
    · simp only [A.den, hb]
  · cases hs

/-! ## One instruction, a block -/

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  cases i
  case simdThreeSame => exact snd_three h hs
  case simdTwoRegMisc => exact snd_two h hs
  case simdImmShift => exact snd_shift h hs
  case simdExt => exact snd_ext h hs
  case simdPermute => exact snd_perm h hs
  case simdTbl => exact snd_tbl h hs
  case simdInsDup => exact snd_ins h hs
  case simdLdSt1Multi => exact snd_multi h hs
  case addSubCarry => exact snd_carry h hs
  case addSubShift => exact snd_addShift h hs
  case addSubImm => exact snd_imm h hs
  case logicalImm => exact snd_logImm h hs
  case logicalShift => exact snd_logShift h hs
  case moveWide => exact snd_movz h hs
  case bitfield => exact snd_bf h hs
  case extr => exact snd_extr h hs
  case dataProc3 => exact snd_dp3 h hs
  case condSelect => exact snd_csel h hs
  case nop => cases hs; exact ag_adv h
  case ldp => exact snd_ldp h hs
  case stp => exact snd_stp h hs
  case ldr => exact snd_ldr h hs
  case str => exact snd_str h hs
  all_goals cases hs

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

/-! ## Snapshots (for the generated files)

`snap σ` lists the 32 vector expressions, the 32 general-register expressions, the memory and the
flags; one `decide +kernel` evaluates `run` once and compares the whole snapshot. -/

theorem snap_v {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.v (BitVec.ofNat 5 j) = V.getD j (.lit 0#128) := by
  have := congrArg (fun t => t.1.getD j (.lit 0#128)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_x {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.x (BitVec.ofNat 5 j) = X.getD j (.lit 0#64) := by
  have := congrArg (fun t => t.2.1.getD j (.lit 0#64)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_m {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.m = m := congrArg (fun t => t.2.2.1) h

theorem snap_f {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.f = f := congrArg (fun t => t.2.2.2) h

/-- From one evaluation: the block runs symbolically, with snapshot `t`. -/
theorem of_snap {is : List Instr} {t : List E × List A × M × Option (A × A × C)}
    (h : (run is init).map snap = some t) :
    ∃ σ, run is init = some σ ∧ snap σ = t := by
  cases e : run is init with
  | none => rw [e] at h; cases h
  | some σ => rw [e] at h; exact ⟨σ, rfl, Option.some.inj h⟩

end T
end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Within
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1


theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (within_elim X)

end AeadNoLeaksK9Kern.W
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.SealMath
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-!
# Pure-math facts about the RFC 8439 reference functions, for the seal kernel

Lengths, the block structure of `chacha20Encrypt`, the Poly1305 loop `accumulate` on 16-aligned
pieces, the AEAD message `macData`, and the order in which the seal kernel hashes
`ct ++ ex ++ pad16 (ct ++ ex)`. `List.replicate n 0#8` plays the role of `zeros n`.
-/

namespace AeadNoLeaksK9S

open ChachaPolyBoringssl Poly1305Boringssl

/-! ## ChaCha20 block length -/

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  simp [qround]

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem foldl_innerBlock_length (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons _ l ih => simp [List.foldl_cons, ih, innerBlock_length]

theorem leWords_length (bs : List (BitVec 8)) (n : Nat) : (leWords bs n).length = n := by
  simp [leWords]

theorem initState_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (initState key c nonce).length = 16 := by
  simp [initState, leWords_length, constants]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => rfl
  | cons w st ih =>
    simp only [serialize, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at *
    rw [ih]; simp only [List.length_cons]; omega

theorem chacha20Block_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (chacha20Block key c nonce).length = 64 := by
  simp [chacha20Block, serialize_length, foldl_innerBlock_length, initState_length]

/-! ## xorBytes -/

theorem xorBytes_length (xs ks : List (BitVec 8)) :
    (xorBytes xs ks).length = min xs.length ks.length := by
  simp [xorBytes]

theorem xorBytes_nil (ks : List (BitVec 8)) : xorBytes [] ks = [] := rfl

theorem xorBytes_chunk (y ks : List (BitVec 8)) (n m : Nat) :
    ((xorBytes y ks).drop n).take m = xorBytes ((y.drop n).take m) ((ks.drop n).take m) := by
  simp [xorBytes, List.drop_zipWith, List.take_zipWith]

/-! ## ChaCha20 encryption: block structure -/

theorem chacha20Encrypt_nil (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    chacha20Encrypt key c nonce [] = [] := by
  simp [chacha20Encrypt]

/-- One block off the front. -/
theorem chacha20Encrypt_cons_block (key : List (BitVec 8)) (c : BitVec 32)
    (nonce x : List (BitVec 8)) (hx : x ≠ []) :
    chacha20Encrypt key c nonce x =
      xorBytes (x.take 64) (chacha20Block key c nonce) ++
        chacha20Encrypt key (c + 1#32) nonce (x.drop 64) := by
  have hl : 0 < x.length := List.length_pos_iff.mpr hx
  unfold chacha20Encrypt
  have : (x.length + 63) / 64 = ((x.drop 64).length + 63) / 64 + 1 := by
    simp only [List.length_drop]; omega
  rw [this, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.mul_zero, List.drop_zero, BitVec.add_zero]
  congr 1
  refine congrArg (fun f => List.flatMap f _) (funext fun j => ?_)
  have h1 : 64 * Nat.succ j = 64 + 64 * j := by omega
  have h2 : c + BitVec.ofNat 32 (Nat.succ j) = c + 1#32 + BitVec.ofNat 32 j := by bv_omega
  rw [h1, h2, List.drop_drop]

theorem chacha20Encrypt_length (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8)) :
    (chacha20Encrypt key c nonce x).length = x.length := by
  suffices h : ∀ k (x : List (BitVec 8)) c, x.length ≤ 64 * k →
      (chacha20Encrypt key c nonce x).length = x.length from h x.length x c (by omega)
  intro k
  induction k with
  | zero =>
    intro x c h
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chacha20Encrypt_nil]
  | succ k ih =>
    intro x c h
    by_cases hx : x = []
    · subst hx; simp [chacha20Encrypt_nil]
    · rw [chacha20Encrypt_cons_block key c nonce x hx, List.length_append, xorBytes_length,
        chacha20Block_length, ih _ _ (by simp only [List.length_drop]; omega)]
      simp only [List.length_take, List.length_drop]; omega

/-- A message of at most one block. -/
theorem chacha20Encrypt_short (key : List (BitVec 8)) (c : BitVec 32) (nonce y : List (BitVec 8))
    (hy : y.length ≤ 64) :
    chacha20Encrypt key c nonce y = xorBytes y (chacha20Block key c nonce) := by
  by_cases h : y = []
  · subst h; simp [chacha20Encrypt_nil, xorBytes_nil]
  · rw [chacha20Encrypt_cons_block key c nonce y h, List.take_of_length_le hy,
      List.drop_eq_nil_of_le hy, chacha20Encrypt_nil, List.append_nil]

/-- Splitting the message at a block boundary. -/
theorem chacha20Encrypt_split (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8))
    (j : Nat) (hj : 64 * j ≤ x.length) :
    chacha20Encrypt key c nonce x =
      chacha20Encrypt key c nonce (x.take (64 * j)) ++
        chacha20Encrypt key (c + BitVec.ofNat 32 j) nonce (x.drop (64 * j)) := by
  induction j generalizing c x with
  | zero => simp [chacha20Encrypt_nil]
  | succ j ih =>
    have hx : x ≠ [] := by
      intro h; subst h; simp at hj
    have hx' : x.take (64 * (j + 1)) ≠ [] := by
      intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h
      · omega
      · exact hx h
    rw [chacha20Encrypt_cons_block key c nonce x hx,
      chacha20Encrypt_cons_block key c nonce _ hx', List.take_take,
      List.drop_take, ih (c + 1#32) (x.drop 64) (by simp only [List.length_drop]; omega),
      List.drop_drop]
    have h1 : min 64 (64 * (j + 1)) = 64 := by omega
    have h2 : 64 * (j + 1) - 64 = 64 * j := by omega
    have h3 : 64 + 64 * j = 64 * (j + 1) := by omega
    have h4 : c + 1#32 + BitVec.ofNat 32 j = c + BitVec.ofNat 32 (j + 1) := by bv_omega
    rw [h1, h2, h3, h4, List.append_assoc]

/-- Block `j` of the ciphertext. -/
theorem chacha20Encrypt_block (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8))
    (j : Nat) (hj : 64 * j ≤ x.length) :
    ((chacha20Encrypt key c nonce x).drop (64 * j)).take 64 =
      xorBytes ((x.drop (64 * j)).take 64) (chacha20Block key (c + BitVec.ofNat 32 j) nonce) := by
  rw [chacha20Encrypt_split key c nonce x j hj, List.drop_left' (by
    rw [chacha20Encrypt_length, List.length_take]; omega)]
  generalize x.drop (64 * j) = x'
  generalize c + BitVec.ofNat 32 j = c'
  by_cases h : 64 ≤ x'.length
  · rw [chacha20Encrypt_split key c' nonce x' 1 (by omega), List.take_left' (by
      rw [chacha20Encrypt_length, List.length_take]; omega)]
    exact chacha20Encrypt_short key c' nonce _ (by simp only [List.length_take]; omega)
  · rw [List.take_of_length_le (by rw [chacha20Encrypt_length]; omega),
      List.take_of_length_le (by omega)]
    exact chacha20Encrypt_short key c' nonce _ (by omega)

/-! ## pad16 and the AEAD message -/

theorem pad16_length (x : List (BitVec 8)) : (pad16 x).length = (16 - x.length % 16) % 16 := by
  unfold pad16
  split <;> simp_all <;> omega

theorem append_pad16_length (x : List (BitVec 8)) :
    (x ++ pad16 x).length = 16 * ((x.length + 15) / 16) := by
  rw [List.length_append, pad16_length]; omega

theorem append_pad16_length_mod (x : List (BitVec 8)) : (x ++ pad16 x).length % 16 = 0 := by
  rw [append_pad16_length]; omega

theorem pad16_nil : pad16 [] = [] := by simp [pad16]

theorem pad16_of_mod_ne_zero (x : List (BitVec 8)) (h : x.length % 16 ≠ 0) :
    pad16 x = List.replicate (16 - x.length % 16) 0#8 := by
  simp [pad16, h]

/-- `pad16` only depends on the length modulo 16. -/
theorem pad16_congr (x y : List (BitVec 8)) (h : x.length % 16 = y.length % 16) :
    pad16 x = pad16 y := by
  simp only [pad16, h]

theorem numTo8LeBytes_length (n : Nat) : (numTo8LeBytes n).length = 8 := by
  simp [numTo8LeBytes]

theorem macData_length (ad ct : List (BitVec 8)) :
    (macData ad ct).length = (ad ++ pad16 ad).length + (ct ++ pad16 ct).length + 16 := by
  simp only [macData, List.length_append, numTo8LeBytes_length]; omega

theorem macData_eq (ad ct : List (BitVec 8)) :
    macData ad ct = (ad ++ pad16 ad) ++ ((ct ++ pad16 ct) ++
      (numTo8LeBytes ad.length ++ numTo8LeBytes ct.length)) := by
  simp [macData, List.append_assoc]

/-! ## Little-endian values -/

theorem leBytesToNum_nil : leBytesToNum [] = 0 := rfl

theorem leBytesToNum_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNum (b :: bs) = b.toNat + 256 * leBytesToNum bs := rfl

theorem leBytesToNum_append (xs ys : List (BitVec 8)) :
    leBytesToNum (xs ++ ys) = leBytesToNum xs + 256 ^ xs.length * leBytesToNum ys := by
  induction xs with
  | nil => simp [leBytesToNum_nil]
  | cons x xs ih =>
    rw [List.cons_append, leBytesToNum_cons, leBytesToNum_cons, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (256 ^ xs.length) 256,
      Nat.mul_assoc]

theorem leBytesToNum_lt (b : List (BitVec 8)) : leBytesToNum b < 256 ^ b.length := by
  induction b with
  | nil => simp [leBytesToNum_nil]
  | cons x xs ih =>
    rw [leBytesToNum_cons, List.length_cons, Nat.pow_succ]
    have hx := x.isLt
    have : 256 * (leBytesToNum xs + 1) ≤ 256 * 256 ^ xs.length := Nat.mul_le_mul_left _ ih
    simp only [Nat.reducePow] at hx
    rw [Nat.mul_comm (256 ^ xs.length)]; omega

theorem leBytesToNum_replicate_zero (n : Nat) : leBytesToNum (List.replicate n 0#8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, leBytesToNum_cons, ih]; rfl

theorem leBytesToNum_append_zeros (w : List (BitVec 8)) (n : Nat) :
    leBytesToNum (w ++ List.replicate n 0#8) = leBytesToNum w := by
  rw [leBytesToNum_append, leBytesToNum_replicate_zero, Nat.mul_zero, Nat.add_zero]

theorem leBytesToNum_append_one (b : List (BitVec 8)) :
    leBytesToNum (b ++ [1#8]) = leBytesToNum b + 256 ^ b.length := by
  rw [leBytesToNum_append, show leBytesToNum [1#8] = 1 from rfl, Nat.mul_one]

theorem leBytesToNum_append_one16 (b : List (BitVec 8)) (hb : b.length = 16) :
    leBytesToNum (b ++ [1#8]) = leBytesToNum b + 2 ^ 128 := by
  rw [leBytesToNum_append_one, hb]
  all_goals exact rfl

theorem leBytesToNum_leBytes (a n : Nat) :
    leBytesToNum ((List.range n).map fun i => BitVec.ofNat 8 (a / 256 ^ i)) = a % 256 ^ n := by
  induction n with
  | zero => simp [leBytesToNum_nil, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.map_append, leBytesToNum_append, ih, List.length_map,
      List.length_range, Nat.pow_succ, Nat.mod_mul]
    simp [leBytesToNum_cons, leBytesToNum_nil, BitVec.toNat_ofNat]

theorem leBytesToNum_numTo8LeBytes (a : Nat) : leBytesToNum (numTo8LeBytes a) = a % 2 ^ 64 := by
  rw [numTo8LeBytes, leBytesToNum_leBytes]
  all_goals exact rfl

/-- The lengths block of the AEAD message. -/
theorem leBytesToNum_lengths (a b : Nat) :
    leBytesToNum (numTo8LeBytes a ++ numTo8LeBytes b) = a % 2 ^ 64 + 2 ^ 64 * (b % 2 ^ 64) := by
  rw [leBytesToNum_append, leBytesToNum_numTo8LeBytes, leBytesToNum_numTo8LeBytes,
    numTo8LeBytes_length]
  all_goals exact rfl

/-! ## The Poly1305 loop -/

theorem accumulate_nil (r a : Nat) : accumulate r a [] = a := by
  simp [accumulate]

/-- A full 16-byte block off the front. -/
theorem accumulate_block_append (r a : Nat) (b ys : List (BitVec 8)) (hb : b.length = 16) :
    accumulate r a (b ++ ys) = accumulate r (r * (a + leBytesToNum (b ++ [1#8])) % p1305) ys := by
  unfold accumulate
  have : ((b ++ ys).length + 15) / 16 = (ys.length + 15) / 16 + 1 := by
    simp only [List.length_append, hb]; omega
  rw [this, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero, List.take_left' hb]
  congr 1
  funext a i
  have : 16 * Nat.succ i = 16 + 16 * i := by omega
  rw [this, ← List.drop_drop, List.drop_left' hb]

/-- A message of one (possibly short) block. -/
theorem accumulate_single (r a : Nat) (b : List (BitVec 8)) (h0 : 0 < b.length)
    (h16 : b.length ≤ 16) :
    accumulate r a b = r * (a + leBytesToNum (b ++ [1#8])) % p1305 := by
  unfold accumulate
  have : (b.length + 15) / 16 = 1 := by omega
  rw [this]
  simp [List.take_of_length_le h16]

theorem accumulate_block (r a : Nat) (b : List (BitVec 8)) (hb : b.length = 16) :
    accumulate r a b = r * (a + leBytesToNum b + 2 ^ 128) % p1305 := by
  rw [accumulate_single r a b (by omega) (by omega), leBytesToNum_append_one16 b hb,
    Nat.add_assoc]

/-- Splitting the message after a 16-aligned prefix. -/
theorem accumulate_append (r a : Nat) (xs ys : List (BitVec 8)) (h : xs.length % 16 = 0) :
    accumulate r a (xs ++ ys) = accumulate r (accumulate r a xs) ys := by
  obtain ⟨k, hk⟩ : ∃ k, xs.length = 16 * k := ⟨xs.length / 16, by omega⟩
  induction k generalizing a xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [accumulate_nil]
  | succ k ih =>
    have e : xs = xs.take 16 ++ xs.drop 16 := (List.take_append_drop 16 xs).symm
    have ht : (xs.take 16).length = 16 := by simp; omega
    rw [e, List.append_assoc, accumulate_block_append r a _ _ ht,
      accumulate_block_append r a _ _ ht,
      ih _ _ (by simp; omega) (by simp; omega)]

/-- The loop respects congruence modulo `p` of the starting value. -/
theorem accumulate_mod_congr (r a a' : Nat) (xs : List (BitVec 8)) (h : a % p1305 = a' % p1305) :
    accumulate r a xs % p1305 = accumulate r a' xs % p1305 := by
  unfold accumulate
  generalize List.range ((xs.length + 15) / 16) = l
  induction l generalizing a a' with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod,
      Nat.mul_mod r, Nat.add_mod a', ← Nat.add_mod, ← Nat.mul_mod]

/-- Padded tail block. -/
theorem accumulate_pad16_tail (r a : Nat) (w : List (BitVec 8)) (h0 : 0 < w.length)
    (h16 : w.length < 16) :
    accumulate r a (w ++ pad16 w) =
      r * (a + leBytesToNum (w ++ List.replicate (16 - w.length) 0#8) + 2 ^ 128) % p1305 := by
  rw [pad16_of_mod_ne_zero w (by omega), Nat.mod_eq_of_lt h16]
  exact accumulate_block r a _ (by simp; omega)

theorem accumulate_pad16_tail' (r a : Nat) (w : List (BitVec 8)) (h0 : 0 < w.length)
    (h16 : w.length < 16) :
    accumulate r a (w ++ pad16 w) = r * (a + leBytesToNum w + 2 ^ 128) % p1305 := by
  rw [accumulate_pad16_tail r a w h0 h16, leBytesToNum_append_zeros]

/-! ## The AEAD tag -/

/-- The AEAD message hashed piece by piece. -/
theorem accumulate_macData (r a : Nat) (ad ct : List (BitVec 8)) :
    accumulate r a (macData ad ct) =
      r * (accumulate r (accumulate r a (ad ++ pad16 ad)) (ct ++ pad16 ct) +
        (ad.length % 2 ^ 64 + 2 ^ 64 * (ct.length % 2 ^ 64)) + 2 ^ 128) % p1305 := by
  rw [macData_eq, accumulate_append _ _ _ _ (append_pad16_length_mod ad),
    accumulate_append _ _ _ _ (append_pad16_length_mod ct),
    accumulate_block _ _ _ (by simp [numTo8LeBytes_length]), leBytesToNum_lengths]

theorem aeadTag_eq (key nonce ad ct : List (BitVec 8)) :
    aeadTag key nonce ad ct =
      numTo16LeBytes
        (accumulate (clamp (leBytesToNum ((chacha20Block key 0#32 nonce).take 16))) 0
            (macData ad ct) +
          leBytesToNum (((chacha20Block key 0#32 nonce).drop 16).take 16)) := by
  simp only [aeadTag, poly1305Mac, poly1305KeyGen, List.take_take, List.drop_take]
  rfl

/-! ## The order in which the seal kernel hashes `ct ++ ex` -/

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.FinHxCode
attribute [-instance] _root_.AeadNoLeaksK9Kern.T.decEqFlags _root_.AeadNoLeaksK9Kern.T.decEqSnapO
/-! # The code of the seal kernel from `0xd50` to `0xf4c` (extra ciphertext, finalize, epilogue)

`wT`: the 127 words at function offsets `0xd50 … 0xf48`; `At pl o` the address of function offset
`o`; `go`: one instruction at an offset in that range; `polyBlk`: the block `umov x11/x12` of a
vector register, `poly_add`, `poly_mul` (at `0xd60`, `0xe04`, `0xe80`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem wT_length : wT.length = 127 := rfl

theorem sT : Slice FT wT := by
  unfold Slice wT FT
  decide +kernel

theorem nrT : (bsslAeadText.relocs.all
    fun r => decide (r.off < FT ∨ FT + 508 ≤ r.off)) = true := by decide +kernel

theorem At4 {pl : Placement} (o : Nat) : At pl o + 4#64 = At pl (o + 4) := by
  unfold At
  rw [show 0x2fc0 + (o + 4) = 0x2fc0 + o + 4 by omega, BitVec.ofNat_add (0x2fc0 + o) 4,
    BitVec.add_assoc]

theorem Ak {pl : Placement} (o j : Nat) : At pl o + BitVec.ofNat 64 j = At pl (o + j) := by
  unfold At
  rw [show 0x2fc0 + (o + j) = 0x2fc0 + o + j by omega, BitVec.ofNat_add (0x2fc0 + o) j,
    BitVec.add_assoc]

theorem brT {pl : Placement} (o o' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (0x2fc0 + o) + off = BitVec.ofNat 64 (0x2fc0 + o')) : At pl o + off = At pl o' := by
  unfold At; rw [BitVec.add_assoc, h]

theorem pcAt_eq (c : Ctx) (o : Nat) : c.pcAt o = At c.env.pl o := rfl

section
variable {pl : Placement} {ex : String → Option (State → State)}

/-- Fetch at function offset `o` of the range. -/
theorem ftT (hP : bsslAeadLib.Placeable pl) {m : Memory} (hC : (P pl ex).CodeLoaded m) {o : Nat}
    (ho : 0xd50 ≤ o ∧ o < 0xf4c ∧ o % 4 = 0) {ins : Instr}
    (hd : wT[(o - 0xd50) / 4]?.bind decode = some ins) :
    (P pl ex).fetchMem m (At pl o) = some ins := by
  have hk' : (o - 0xd50) / 4 < wT.length := by rw [wT_length]; omega
  have hw : wT[(o - 0xd50) / 4]? = some wT[(o - 0xd50) / 4] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  have e : At pl o = pl.base + BitVec.ofNat 64 (FT + 4 * ((o - 0xd50) / 4)) := by
    unfold At FT; congr 2; omega
  rw [e]
  exact fetch_slice hP hC sT _ _ hw ⟨rfl, by unfold FT; omega, by unfold FT; omega⟩
    (relocAt_none_of_range nrT (by unfold FT; omega) (by unfold FT; omega)) hd

end

section run
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem go (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State}
    (hrun : s0.status = .Running) {m : Memory} (hC : (P pl ex).CodeLoaded m) {o : Nat}
    (ho : 0xd50 ≤ o ∧ o < 0xf4c ∧ o % 4 = 0) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : wT[(o - 0xd50) / 4]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (At pl o) r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has hcpu (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (At pl o) r sp ps m v) Q :=
  Reach.step hrun (ftT hP hC ho hd) he h hg

theorem keep814_trans {r0 r1 r2 : BitVec 5 → BitVec 64} (h1 : Keep814 r0 r1) (h2 : Keep814 r1 r2) :
    Keep814 r0 r2 := fun i hi => (h2 i hi).trans (h1 i hi)

theorem keep814_upd {r0 r : BitVec 5 → BitVec 64} (h : Keep814 r0 r) {d : BitVec 5}
    (hd : 8 ≤ d.toNat ∧ d.toNat ≤ 14) (x : BitVec 64) : Keep814 r0 (upd r d x) := by
  intro i hi
  have : i ≠ d := by rintro rfl; omega
  rw [upd_ne _ _ this]; exact h i hi

/-- The fetches of a block at `o`: `umov x11, v_n.d[0]; umov x12, v_n.d[1]; adds; adcs; adc`, then
`poly_mul`. -/
theorem blk_fetch (hP : bsslAeadLib.Placeable pl) {m : Memory} (hC : (P pl ex).CodeLoaded m) (o : Nat)
    (n : BitVec 5) (hon : (o = 0xd60 ∧ n = 20#5) ∨ (o = 0xe04 ∧ n = 20#5) ∨ (o = 0xe80 ∧ n = 31#5)) :
    (P pl ex).fetchMem m (At pl o) = some (.simdInsDup true false 8#5 7#4 n 11#5) ∧
    (P pl ex).fetchMem m (At pl (o + 4)) = some (.simdInsDup true false 24#5 7#4 n 12#5) ∧
    (P pl ex).fetchMem m (At pl (o + 4 + 4)) =
      some (.addSubShift .W64 .ADDS (.gpr 8#5) (.gpr 8#5) (.gpr 11#5) .LSL 0) ∧
    (P pl ex).fetchMem m (At pl (o + 4 + 4 + 4)) =
      some (.addSubCarry .W64 .ADDS (.gpr 9#5) (.gpr 9#5) (.gpr 12#5)) ∧
    (P pl ex).fetchMem m (At pl (o + 4 + 4 + 4 + 4)) =
      some (.addSubCarry .W64 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 15#5)) ∧
    ∀ k, k < 26 → (P pl ex).fetchMem m (At pl (o + 4 + 4 + 4 + 4 + 4) + BitVec.ofNat 64 (4 * k)) =
      (polyMulWords[k]?).bind decode := by
  have pm : ∀ k, k < 26 → polyMulWords[k]? = wT[9 + k]? ∧ polyMulWords[k]? = wT[50 + k]? ∧
      polyMulWords[k]? = wT[81 + k]? := by decide +kernel
  have fpm : ∀ j, j = 9 ∨ j = 50 ∨ j = 81 → ∀ k, k < 26 →
      (P pl ex).fetchMem m (At pl (0xd50 + 4 * j) + BitVec.ofNat 64 (4 * k)) =
        (polyMulWords[k]?).bind decode := by
    intro j hj k hk
    rw [Ak]
    have hk' : j + k < wT.length := by rw [wT_length]; omega
    have hw : wT[j + k]? = some wT[j + k] := List.getElem?_eq_getElem hk'
    have hpk : polyMulWords[k]? = wT[j + k]? := by
      rcases hj with rfl | rfl | rfl
      · exact (pm k hk).1
      · exact (pm k hk).2.1
      · exact (pm k hk).2.2
    rw [hpk, hw]
    cases hdk : decode wT[j + k] with
    | none =>
      exfalso
      have : ∀ i, i < 127 → (wT[i]?.bind decode).isSome = true := by decide +kernel
      have := this (j + k) (by omega)
      rw [hw] at this
      simp [hdk] at this
    | some ins =>
      rw [Option.bind_some, hdk]
      refine ftT (o := 0xd50 + 4 * j + 4 * k) hP hC ⟨by omega, by omega, by omega⟩ ?_
      rw [show (0xd50 + 4 * j + 4 * k - 0xd50) / 4 = j + k by omega, hw, Option.bind_some, hdk]
  rcases hon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ftT hP hC (by omega) (by decide), ftT hP hC (by omega) (by decide),
      ftT hP hC (by omega) (by decide), ftT hP hC (by omega) (by decide),
      ftT hP hC (by omega) (by decide), fpm 9 (by omega)⟩
  · exact ⟨ftT hP hC (by omega) (by decide), ftT hP hC (by omega) (by decide),
      ftT hP hC (by omega) (by decide), ftT hP hC (by omega) (by decide),
      ftT hP hC (by omega) (by decide), fpm 50 (by omega)⟩
  · exact ⟨ftT hP hC (by omega) (by decide), ftT hP hC (by omega) (by decide),
      ftT hP hC (by omega) (by decide), ftT hP hC (by omega) (by decide),
      ftT hP hC (by omega) (by decide), fpm 81 (by omega)⟩

/-- A whole block from vector register `n`: `poly_add` of `v_n` (with the `2^128` bit) and `poly_mul`. -/
theorem polyBlk (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State}
    (hrun : s0.status = .Running) {m : Memory} (hC : (P pl ex).CodeLoaded m) (o : Nat) (n : BitVec 5)
    (hon : (o = 0xd60 ∧ n = 20#5) ∨ (o = 0xe04 ∧ n = 20#5) ∨ (o = 0xe80 ∧ n = 31#5))
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
    (h10 : (r 10#5).toNat ≤ 4) (h15 : r 15#5 = 1#64) (h16 : (r 16#5).toNat < 2 ^ 60)
    (h17 : (r 17#5).toNat < 2 ^ 60) :
    Reach cpu (P pl ex) (mkS s0 (At pl o) r sp ps m v) (fun s => ∃ r' ps',
      s = mkS s0 (At pl (o + 124)) r' sp ps' m v ∧ Keep814 r r' ∧ (r' 10#5).toNat ≤ 4 ∧
      ∃ H, accR r' + (2 ^ 130 - 5) * H = (accR r + (v n).toNat + 2 ^ 128) * keyR r) := by
  have hn31 : n ≠ 31#5 ∨ True := Or.inr trivial
  obtain ⟨f0, f1, f2, f3, f4, fpm⟩ := blk_fetch hP hC o n hon
  have gu : ∀ k d : BitVec 5, Gate cpu (.simdInsDup true false k 7#4 n d) := fun k d =>
    Gate.of_has hcpu (by intro b hb; simp [V2.baseReqs] at hb; simpa [V2.fpsimd, bits] using hb)
      (fun rt h => by cases h)
  refine Reach.step hrun f0 (HashAd.ex_umov_d0 11#5 n (by decide)) ?_ (gu _ _)
  rw [At4]
  refine Reach.step hrun f1 (HashAd.ex_umov_d1 12#5 n (by decide)) ?_ (gu _ _)
  rw [At4]
  generalize hX : lo (v n) = X
  generalize hY : hi (v n) = Y
  have hn : X.toNat + 2 ^ 64 * Y.toNat = (v n).toNat := by rw [← hX, ← hY, HashAd.lo_hi_toNat]
  refine Reach.step hrun f2
    (ex_adds_v 8#5 8#5 11#5 (by decide) (by decide) (by decide) (x := r 8#5) (y := X)
      (by simp) (by simp)) ?_
  rw [At4]
  refine Reach.step hrun f3
    (ex_adcs_v 9#5 9#5 12#5 (by decide) (by decide) (by decide) (x := r 9#5) (y := Y)
      (c := (awc (r 8#5) X false).2) (by simp) (by simp) rfl) ?_
  rw [At4]
  refine Reach.step hrun f4
    (ex_adc_v 10#5 10#5 15#5 (by decide) (by decide) (by decide) (x := r 10#5) (y := 1#64)
      (c := (awc (r 9#5) Y (awc (r 8#5) X false).2).2) (by simp) (by simp [h15]) rfl) ?_
  rw [At4]
  obtain ⟨b10, hacc⟩ := HashAd.add_block (r 8#5) (r 9#5) (r 10#5) X Y h10
  generalize hr1 : upd (upd (upd (upd (upd r 11#5 X) 12#5 Y) 8#5
    (awc (r 8#5) X false).1) 9#5 (awc (r 9#5) Y (awc (r 8#5) X false).2).1) 10#5
    (awc (r 10#5) 1#64 (awc (r 9#5) Y (awc (r 8#5) X false).2).2).1 = r1
  have k1 : Keep814 r r1 := by
    rw [← hr1]
    refine keep814_upd (keep814_upd (keep814_upd (keep814_upd (keep814_upd (fun _ _ => rfl) ?_ _) ?_ _) ?_ _)
      ?_ _) ?_ _ <;> decide
  have a1 : accR r1 = accR r + (v n).toNat + 2 ^ 128 := by
    rw [← hr1]; unfold accR; simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [hacc, ← hn]
  have e10 : r1 10#5 = (awc (r 10#5) 1#64 (awc (r 9#5) Y (awc (r 8#5) X false).2).2).1 := by
    rw [← hr1]; simp
  have e16 : r1 16#5 = r 16#5 := by rw [← hr1]; simp
  have e17 : r1 17#5 = r 17#5 := by rw [← hr1]; simp
  have kr : keyR r1 = keyR r := by unfold keyR; rw [e16, e17]
  refine Reach.mono (reach_polyMul hrun fpm r1 _
    (Q := fun s => ∃ r' ps', s = mkS s0 (At pl (o + 124)) r' sp ps' m v ∧ PolyMulOut r1 r')
    (fun r' ps' ho => ⟨r', ps', by
      rw [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, Ak,
        show o + 4 + 4 + 4 + 4 + 4 + 104 = o + 124 by omega], ho⟩)) ?_
  rintro _ ⟨r', ps', rfl, ho⟩
  obtain ⟨b10', H, hH⟩ := polyMul_acc ho (by rw [e10]; exact le_trans b10 (by decide))
    (by rw [e16]; exact h16) (by rw [e17]; exact h17)
  exact ⟨r', ps', rfl, keep814_trans k1 (fun i hi => ho.2.2.2 i hi), b10', H, by rw [hH, a1, kr]⟩

end run

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.FinCChain
/-! Generated by `gen.py`: segment `FinC`, function offsets 0xefc to 0xf34 of
`chacha20_poly1305_seal` (text offsets 0x3ebc to 0x3ef4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sFinC : Slice 16060 wFinC := by unfold Slice wFinC; decide +kernel
theorem dFinC : wFinC.map decode = iFinC.map some := by decide +kernel
theorem gFinC : ∀ i ∈ iFinC, Good i := by
  unfold iFinC
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainFinC (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hT : Wr s.mem (baseVal s (some 5#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [5#5] s d (runI iFinC s) → d 5#5 = 0 → Q (runI iFinC s)) :
    chain Q iFinC s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [5#5] iFinC (fun _ => 0) d acc ∧ (d 5#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iFinC
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_stpx_off 0x08#5 0x09#5 0x05#5 0x0000000000000000#64 (by decide) (by decide)) <|
      Sim.nil _ _))))))))))))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hT.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachFinC {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16060) (hal : s.spAligned = true)
    (hT : Wr s.mem (baseVal s (some 5#5)) 16)
    (h : (runI iFinC s).status = .Running →
      (runI iFinC s).pc = pl.base + BitVec.ofNat 64 16116 →
      (P pl ex).CodeLoaded (runI iFinC s).mem → (runI iFinC s).sp = s.sp →
      Mono s.mem (runI iFinC s).mem → Reach cpu (P pl ex) (runI iFinC s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sFinC dFinC gFinC (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainFinC s _ hal hT (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.FinCRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `FinC`
(function offsets 0xefc to 0xf34 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.FinCSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iFinC T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iFinC) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iFinC s) sym := T.run_agree run_eq.1 s

theorem out_x8 (s : State) : (runI iFinC s).regs.regs 8#5 =
    (adcV (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false) (s.regs.regs 8#5)) (umovL 64 0 (s.vregs.regs 27#5)) false) := by
  rw [(agree s).x, T.snap_x run_eq.2 8 (by decide)]
  show T.A.den s (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x9 (s : State) : (runI iFinC s).regs.regs 9#5 =
    (adcV (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (s.regs.regs 9#5)) (umovL 64 1 (s.vregs.regs 27#5)) (adcC (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false) (s.regs.regs 8#5)) (umovL 64 0 (s.vregs.regs 27#5)) false)) := by
  rw [(agree s).x, T.snap_x run_eq.2 9 (by decide)]
  show T.A.den s (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.reg 9#5)) (.lane 64 1 (.v 27#5)) (.carry (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[8#5, 9#5, 10#5, 11#5, 12#5, 13#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([8#5, 9#5, 10#5, 11#5, 12#5, 13#5] : List (BitVec 5))) :
    (runI iFinC s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([8#5, 9#5, 10#5, 11#5, 12#5, 13#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iFinC s).mem =
    (Memory.write64 (Memory.write64 s.mem (s.regs.regs 5#5) (adcV (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false) (s.regs.regs 8#5)) (umovL 64 0 (s.vregs.regs 27#5)) false)) ((s.regs.regs 5#5) + 8#64) (adcV (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (s.regs.regs 9#5)) (umovL 64 1 (s.vregs.regs 27#5)) (adcC (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false) (s.regs.regs 8#5)) (umovL 64 0 (s.vregs.regs 27#5)) false))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w64 (.w64 .init (.reg 5#5) (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false))) (.add (.reg 5#5) 8#64) (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.reg 9#5)) (.lane 64 1 (.v 27#5)) (.carry (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.FinCSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.FinOk
/-! # Finalize (`0xe80–0xf30`) and the epilogue of the seal kernel

From `FinInv`: the lengths block `v31` is hashed (`polyBlk` at `0xe80`), the accumulator reduced and
`s` added (the generated segment `FinC`, `0xefc–0xf34`, which also stores the tag at `x5`), then the
epilogue returns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem umovL_lane (v : BitVec 128) (j : Nat) :
    (umovL 64 j v).toNat = (v.toNat / 2 ^ (j * 64)) % 2 ^ 64 := by
  have e : ((1#128 <<< 64) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [umovL, getSimdLane, e, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [show (2 ^ 64 - 1) % 2 ^ 128 = 2 ^ 64 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  have : v.toNat / 2 ^ (j * 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  rw [Nat.mod_eq_of_lt this]

theorem umovL_val (v : BitVec 128) :
    (umovL 64 0 v).toNat + 2 ^ 64 * (umovL 64 1 v).toNat = v.toNat := by
  rw [umovL_lane, umovL_lane]
  have := v.isLt
  simp only [Nat.zero_mul, pow_zero, Nat.div_one, Nat.one_mul]
  omega

theorem unpack64_pair (a b : BitVec 64) :
    unpack64 a ++ unpack64 b = numTo16LeBytes (a.toNat + 2 ^ 64 * b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  simp only [unpack64, numTo16LeBytes, List.range, List.range.loop, List.map, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    norm_num
    omega

/-- The final reduction, `+ s`, as the tag bytes. -/
theorem fin_tag (a0 a1 a2 x15 : BitVec 64) (w : BitVec 128) (h2 : a2.toNat ≤ 4) (h15 : x15 = 1#64)
    (r : Nat) (msg : List (BitVec 8)) (hm : msg ≠ [])
    (hA : acc3 a0 a1 a2 % p1305 = accumulate r 0 msg % p1305) :
    numTo16LeBytes
      ((adcV (cselF .CS a2 (~~~3#64) (adcC a1 (~~~(0#64 - x15)) (adcC a0 (BitVec.zeroExtend 64 5#12) false))
            (adcV a0 (BitVec.zeroExtend 64 5#12) false) a0) (umovL 64 0 w) false).toNat +
        2 ^ 64 * (adcV (cselF .CS a2 (~~~3#64) (adcC a1 (~~~(0#64 - x15)) (adcC a0 (BitVec.zeroExtend 64 5#12) false))
            (adcV a1 (~~~(0#64 - x15)) (adcC a0 (BitVec.zeroExtend 64 5#12) false)) a1) (umovL 64 1 w)
          (adcC (cselF .CS a2 (~~~3#64) (adcC a1 (~~~(0#64 - x15)) (adcC a0 (BitVec.zeroExtend 64 5#12) false))
            (adcV a0 (BitVec.zeroExtend 64 5#12) false) a0) (umovL 64 0 w) false)).toNat) =
      numTo16LeBytes (accumulate r 0 msg + w.toNat) := by
  subst h15
  rw [tag_bytes (acc3 a0 a1 a2) r msg hm hA _ _ _ _ ?_, umovL_val]
  rw [cselF_cs, cselF_cs]
  exact finalReduce_val a0 a1 a2 _ _ h2 (by decide) (by decide) _ (by decide)

/-- Writable bytes from owned bytes. -/
theorem wr_of_bytes {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (n : Nat) (hn : n ≤ bs.length) : Wr m a n := by
  intro k len hkl
  refine canWrite_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (sat_bytes_read hs (k + i) (by omega)).2.1

theorem splice_two (bs A B : List (BitVec 8)) (hA : A.length = 8) (hB : B.length = 8)
    (hbs : 16 ≤ bs.length) : splice (splice bs 0 A) 8 B = A ++ B ++ bs.drop 16 := by
  have e1 := splice_prefix [] bs A hA (by omega)
  simp only [List.nil_append, List.length_nil] at e1
  rw [e1]
  have e2 := splice_prefix A (bs.drop 8) B hB (by simp; omega)
  rw [hA] at e2
  rw [e2, List.drop_drop]

theorem restV_trunc (v v0 : BitVec 5 → BitVec 128) (k : BitVec 5) (h1 : 8 ≤ k.toNat)
    (h2 : k.toNat < 16) : (restV v v0 k).truncate 64 = (v0 k).truncate 64 := by
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  have z : ∀ w : BitVec 128, ((w.truncate 64).zeroExtend 128).truncate 64 = w.truncate 64 := by
    intro w; apply BitVec.eq_of_toNat_eq; simp
  interval_cases j <;> simp [restV, upd, z]

/-- The buffers at the end, as the postcondition has them. -/
theorem ioMid_post {b : IoBuf} (y : List (BitVec 8)) (n : Nat) (hy : y.length = n) (hna : b.NoAlias) :
    ioMid b y n = b.post (y ++ b.o.drop n) := by
  rw [ioMid_end y n hy]
  unfold IoBuf.NoAlias at hna
  cases hm : b.mode with
  | inPlace => rfl
  | separate ro => rfl
  | overlap => exact absurd hm hna

theorem exists_rest (a : BitVec 64) (t rest : List (BitVec 8)) (h : rest.length = 48) :
    (a ↦ₛ (t ++ rest)) ⊢ (∃∗ rest' : List (BitVec 8), ⌜rest'.length = 48⌝ ∗ (a ↦ₛ (t ++ rest'))) := by
  intro hh hp
  exact SepProp.holds_sepExists_iff.mpr ⟨rest, pure_sepConj_holds.mpr ⟨h, hp⟩⟩

theorem cpuHas_of_env {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hEnv : EnvOk cpu env ex) : CpuHas bits cpu := by
  intro b hb
  simp only [bits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (cpuOk hEnv).1
  · exact (cpuOk hEnv).2

theorem kernelPre_of (c : Ctx) (hc : Hyp c) : KernelPre c.g c.s0 := by
  have h1 := hc.entry.2.2.2.1
  simp only [kernelSealSpec, sepConj_assoc, sat_pure_sep] at h1
  exact h1.1

theorem dataBytes_length (c : Ctx) (hc : Hyp c) : c.dataBytes.length = 64 := by
  have hK := kernelPre_of c hc
  simp [Ctx.dataBytes, zeros, leN, hK.2.1, hK.2.2.1]

theorem al_sub80 (x : BitVec 64) (h : x &&& 0b1111#64 = 0#64) : (x - 80#64) &&& 0b1111#64 = 0#64 := by
  have e : ∀ y : BitVec 64, (y &&& 0b1111#64).toNat = y.toNat % 16 := fun y => by
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  rw [e] at h1 ⊢
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat] at h1 ⊢
  omega

theorem sEpi : Slice 16116 epiWords := by
  unfold Slice epiWords
  decide +kernel

theorem fin_ok (c : Ctx) (hc : Hyp c) : KFin c := by
  intro s hs
  obtain ⟨hEnv, -, -, -, hal0, -⟩ := hc.entry
  have hP := placeable hEnv
  have hcpu : CpuHas bits c.cpu := cpuHas_of_env hEnv
  have hK := kernelPre_of c hc
  obtain ⟨fix, hpc, poly, hmem⟩ := hs
  rw [← mkS_self s, hpc, pcAt_eq]
  refine Reach.trans (polyBlk hcpu hP fix.run fix.cl 0xe80 31#5 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    s.regs.regs s.sp s.pstate s.vregs.regs poly.a10 fix.x15 poly.k16 poly.k17) ?_
  rintro _ ⟨r', ps', rfl, hk, b10, H, hH⟩
  have hmem' : s.mem ⊨ (c.data ↦ₛ c.dataBytes) ∗ (ioMid c.g.io c.ct c.n ∗ argPost c.g.adAt c.adPtr c.g.ad ∗
      bytesIn c.g.roE c.g.exPtr c.g.ex ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗
      Lent c.env.pl ∗ c.R) :=
    Satisfies.of_eq hmem (by simp only [Ctx.memK, Ctx.rest]; ac_rfl)
  have r5 : r' 5#5 = c.data := by rw [hk 5#5 (by decide)]; exact fix.x5
  have hal1 : c.sp1 &&& 0b1111#64 = 0#64 := al_sub80 _ hal0
  refine reachFinC hP _ _ fix.run fix.cl rfl (by simp [fix.sp, hal1]) ?_ ?_ (hcpu := hcpu)
  · show Wr s.mem (r' 5#5) 16
    rw [r5]; exact wr_of_bytes hmem' 16 (by rw [dataBytes_length c hc]; omega)
  intro hrun1 hpc1 hCL1 hsp1 _
  generalize hS : mkS s (At c.env.pl (0xe80 + 124)) r' s.sp ps' s.mem s.vregs.regs = S at hrun1 hpc1 hCL1 hsp1
  have hSr : S.regs.regs = r' := by rw [← hS]; rfl
  have hSv : S.vregs.regs = s.vregs.regs := by rw [← hS]; rfl
  have hSm : S.mem = s.mem := by rw [← hS]; rfl
  have hSsp : S.sp = c.sp1 := by rw [← hS, ← fix.sp]; rfl
  generalize hT : runI iFinC S = T at hrun1 hpc1 hCL1 hsp1
  have hTm : T.mem = (s.mem.write64 c.data (T.regs.regs 8#5)).write64 (c.data + 8#64) (T.regs.regs 9#5) := by
    rw [← hT, FinCSeg.out_mem, FinCSeg.out_x8, FinCSeg.out_x9, hSm, hSr, r5]
  obtain ⟨-, -, -, hM⟩ := frame_pair hmem' 0 (by rw [dataBytes_length c hc]; omega) (T.regs.regs 8#5)
    (T.regs.regs 9#5) c.data (by simp)
  rw [← hTm] at hM
  simp only [Nat.mul_zero, Nat.zero_add] at hM
  rw [splice_two _ _ _ (by simp) (by simp) (by rw [dataBytes_length c hc]; omega),
    unpack64_pair] at hM
  rw [← mkS_self T, hpc1, hsp1, hSsp]
  refine epilogue hP hcpu sEpi (fun k hk => relocAt_none_of_range nrT (by unfold FT; omega)
    (by unfold FT; omega)) ⟨by decide, by decide⟩ hrun1 hCL1 hal1 c.s0.regs.regs c.s0.vregs.regs
    (Rst := (c.data ↦ₛ (numTo16LeBytes ((T.regs.regs 8#5).toNat + 2 ^ 64 * (T.regs.regs 9#5).toNat) ++
      c.dataBytes.drop 16)) ∗ ioMid c.g.io c.ct c.n ∗ argPost c.g.adAt c.adPtr c.g.ad ∗
      bytesIn c.g.roE c.g.exPtr c.g.ex ∗ Lent c.env.pl ∗ c.R)
    (Satisfies.of_eq hM (by ac_rfl)) ?_
  intro _
  refine Reach.done (done_of_mkS hrun1 rfl ?_ ?_ (fun k h1 h2 => restV_trunc _ _ k h1 h2) ?_)
  · exact BitVec.sub_add_cancel _ _
  · intro k h1 h2
    have k30 : k ≠ 30#5 := by rintro rfl; simp at h2
    rw [upd_ne _ _ k30]
    by_cases k29 : k = 29#5
    · subst k29; rw [upd_same]
    · rw [upd_ne _ _ k29, ← hT, FinCSeg.x_keep S k (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp at h1), hSr, hk k (Or.inr (by omega))]
      exact fix.cs k h1 (by
        have : k.toNat ≠ 29 := fun e => k29 (BitVec.eq_of_toNat_eq (by simpa using e))
        omega)
  · have r15 : r' 15#5 = 1#64 := by rw [hk 15#5 (by decide)]; exact fix.x15
    have hstl : c.st.length = c.n + c.g.ex.length := by
      simp only [Ctx.st, Ctx.ct, Ctx.n, List.length_append, chacha20Encrypt_length]
    have hL : (s.vregs.regs 31#5).toNat = c.g.ad.length % 2 ^ 64 + 2 ^ 64 * (c.st.length % 2 ^ 64) := by
      rw [fix.v31, ← HashAd.lo_hi_toNat, lenV, lo_append, hi_append, hstl]
      simp only [BitVec.toNat_ofNat]
    have hA : acc3 (r' 8#5) (r' 9#5) (r' 10#5) % p1305 =
        accumulate c.rN 0 (macData c.g.ad c.st) % p1305 := by
      show accR r' % p1305 = _
      rw [HashAd.modstep (accR s.regs.regs) _ ((s.vregs.regs 31#5).toNat + 2 ^ 128) (keyR s.regs.regs)
        (accR r') H poly.acc (by rw [hH, Nat.add_assoc]), poly.key, accumulate_macData, Nat.mod_mod,
        Ctx.adP, accumulate_append _ _ _ _ (append_pad16_length_mod c.g.ad), hL]
      simp only [Nat.add_assoc]
    have hsN : c.sN < 2 ^ 128 := by
      unfold Ctx.sN
      refine lt_of_lt_of_le (AeadNoLeaksK9S.leBytesToNum_lt _) ?_
      rw [show (2 : Nat) ^ 128 = 256 ^ 16 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by simp)
    have hne : macData c.g.ad c.st ≠ [] := by
      intro h; have := macData_length c.g.ad c.st; rw [h, List.length_nil] at this; omega
    have htag : numTo16LeBytes ((T.regs.regs 8#5).toNat + 2 ^ 64 * (T.regs.regs 9#5).toNat) =
        aeadTag c.g.key c.g.nonce c.g.ad c.st := by
      rw [← hT, FinCSeg.out_x8, FinCSeg.out_x9, hSr, hSv, fin_tag _ _ _ _ _ b10 r15 c.rN _ hne hA,
        poly.v27, aeadTag_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsN]
      rfl
    rw [htag] at hM
    have e3 : c.s0.readReg64 .x3 = c.adPtr := readGpr_eq _ _ (by decide)
    have e5 : c.s0.readReg64 .x5 = c.data := readGpr_eq _ _ (by decide)
    have hctl : c.ct.length = c.n := by simp only [Ctx.ct, Ctx.n, chacha20Encrypt_length]
    have eio : ioMid c.g.io c.ct c.n = c.g.io.post (c.ct ++ c.g.io.o.drop c.n) :=
      ioMid_post _ _ hctl hK.1
    have efr : (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ⊢ frame c.s0 80 := by
      have := bytes_entails_memRegion c.sp1 (saved c.s0.regs.regs c.s0.vregs.regs)
      rw [saved_length] at this
      exact this
    have eex := exists_rest c.data (aeadTag c.g.key c.g.nonce c.g.ad c.st) (c.dataBytes.drop 16)
      (by simp [dataBytes_length c hc])
    show T.mem ⊨ (c.g.io.post (c.ct ++ c.g.io.o.drop c.n) ∗ argPost c.g.adAt (c.s0.readReg64 .x3) c.g.ad ∗
      (∃∗ rest : List (BitVec 8), ⌜rest.length = 48⌝ ∗
        (c.s0.readReg64 .x5 ↦ₛ (aeadTag c.g.key c.g.nonce c.g.ad c.st ++ rest))) ∗
      bytesIn c.g.roE c.g.exPtr c.g.ex ∗ frame c.s0 80) ∗ Lent c.env.pl ∗ c.R
    rw [e3, e5]
    refine Satisfies.mono (sepConj_mono (sepConj_mono (Entails.of_eq eio) (sepConj_mono (Entails.refl _)
      (sepConj_mono eex (sepConj_mono (Entails.refl _) efr)))) (Entails.refl _))
      (Satisfies.of_eq hM (by ac_rfl))

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainPAChain
/-! Generated by `gen.py`: segment `MainPA`, function offsets 0x5a4 to 0x5b4 of
`chacha20_poly1305_seal` (text offsets 0x3564 to 0x3574). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainPA : Slice 13668 wMainPA := by unfold Slice wMainPA; decide +kernel
theorem dMainPA : wMainPA.map decode = iMainPA.map some := by decide +kernel
theorem gMainPA : ∀ i ∈ iMainPA, Good i := by
  unfold iMainPA
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainPA (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hA : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iMainPA s) → d 3#5 = 16 → Q (runI iMainPA s)) :
    chain Q iMainPA s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [3#5] iMainPA (fun _ => 0) d acc ∧ (d 3#5 = 16) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainPA
      exact
      (Sim.cons (one_ldpx_post 0x0b#5 0x0c#5 0x03#5 0x0000000000000010#64 (by decide) (by decide) (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hA.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachMainPA {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13668) (hal : s.spAligned = true)
    (hA : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iMainPA s).status = .Running →
      (runI iMainPA s).pc = pl.base + BitVec.ofNat 64 13684 →
      (P pl ex).CodeLoaded (runI iMainPA s).mem → (runI iMainPA s).sp = s.sp →
      Mono s.mem (runI iMainPA s).mem → Reach cpu (P pl ex) (runI iMainPA s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainPA dMainPA gMainPA (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainPA s _ hal hA (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainPARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainPA`
(function offsets 0x5a4 to 0x5b4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.MainPASeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainPA T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainPA) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainPA s) sym := T.run_agree run_eq.1 s

theorem out_x3 (s : State) : (runI iMainPA s).regs.regs 3#5 =
    ((s.regs.regs 3#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 3 (by decide)]
  show T.A.den s (.add (.reg 3#5) 0x0000000000000010#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x8 (s : State) : (runI iMainPA s).regs.regs 8#5 =
    (adcV (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false) := by
  rw [(agree s).x, T.snap_x run_eq.2 8 (by decide)]
  show T.A.den s (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x9 (s : State) : (runI iMainPA s).regs.regs 9#5 =
    (adcV (s.regs.regs 9#5) (Memory.read64 s.mem ((s.regs.regs 3#5) + 8#64)) (adcC (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false)) := by
  rw [(agree s).x, T.snap_x run_eq.2 9 (by decide)]
  show T.A.den s (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x10 (s : State) : (runI iMainPA s).regs.regs 10#5 =
    (adcV (s.regs.regs 10#5) (s.regs.regs 15#5) (adcC (s.regs.regs 9#5) (Memory.read64 s.mem ((s.regs.regs 3#5) + 8#64)) (adcC (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false))) := by
  rw [(agree s).x, T.snap_x run_eq.2 10 (by decide)]
  show T.A.den s (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[3#5, 8#5, 9#5, 10#5, 11#5, 12#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5))) :
    (runI iMainPA s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainPA s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainPA s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainPASeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainPBChain
/-! Generated by `gen.py`: segment `MainPB`, function offsets 0x748 to 0x758 of
`chacha20_poly1305_seal` (text offsets 0x3708 to 0x3718). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainPB : Slice 14088 wMainPB := by unfold Slice wMainPB; decide +kernel
theorem dMainPB : wMainPB.map decode = iMainPB.map some := by decide +kernel
theorem gMainPB : ∀ i ∈ iMainPB, Good i := by
  unfold iMainPB
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainPB (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hA : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iMainPB s) → d 3#5 = 16 → Q (runI iMainPB s)) :
    chain Q iMainPB s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [3#5] iMainPB (fun _ => 0) d acc ∧ (d 3#5 = 16) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainPB
      exact
      (Sim.cons (one_ldpx_post 0x0b#5 0x0c#5 0x03#5 0x0000000000000010#64 (by decide) (by decide) (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hA.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachMainPB {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 14088) (hal : s.spAligned = true)
    (hA : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iMainPB s).status = .Running →
      (runI iMainPB s).pc = pl.base + BitVec.ofNat 64 14104 →
      (P pl ex).CodeLoaded (runI iMainPB s).mem → (runI iMainPB s).sp = s.sp →
      Mono s.mem (runI iMainPB s).mem → Reach cpu (P pl ex) (runI iMainPB s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainPB dMainPB gMainPB (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainPB s _ hal hA (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainPBRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainPB`
(function offsets 0x748 to 0x758 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.MainPBSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainPB T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainPB) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainPB s) sym := T.run_agree run_eq.1 s

theorem out_x3 (s : State) : (runI iMainPB s).regs.regs 3#5 =
    ((s.regs.regs 3#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 3 (by decide)]
  show T.A.den s (.add (.reg 3#5) 0x0000000000000010#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x8 (s : State) : (runI iMainPB s).regs.regs 8#5 =
    (adcV (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false) := by
  rw [(agree s).x, T.snap_x run_eq.2 8 (by decide)]
  show T.A.den s (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x9 (s : State) : (runI iMainPB s).regs.regs 9#5 =
    (adcV (s.regs.regs 9#5) (Memory.read64 s.mem ((s.regs.regs 3#5) + 8#64)) (adcC (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false)) := by
  rw [(agree s).x, T.snap_x run_eq.2 9 (by decide)]
  show T.A.den s (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x10 (s : State) : (runI iMainPB s).regs.regs 10#5 =
    (adcV (s.regs.regs 10#5) (s.regs.regs 15#5) (adcC (s.regs.regs 9#5) (Memory.read64 s.mem ((s.regs.regs 3#5) + 8#64)) (adcC (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false))) := by
  rw [(agree s).x, T.snap_x run_eq.2 10 (by decide)]
  show T.A.den s (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[3#5, 8#5, 9#5, 10#5, 11#5, 12#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5))) :
    (runI iMainPB s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainPB s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainPB s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainPBSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV1Chain
/-! Generated by `gen.py`: segment `MainV1`, function offsets 0x480 to 0x5a4 of
`chacha20_poly1305_seal` (text offsets 0x3440 to 0x3564). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainV1 : Slice 13376 wMainV1 := by unfold Slice wMainV1; decide +kernel
theorem dMainV1 : wMainV1.map decode = iMainV1.map some := by decide +kernel
theorem gMainV1 : ∀ i ∈ iMainV1, Good i := by
  unfold iMainV1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainV1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainV1 s) → Q (runI iMainV1 s)) :
    chain Q iMainV1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainV1 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainV1
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainV1 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13376) (hal : s.spAligned = true)
    (h : (runI iMainV1 s).status = .Running →
      (runI iMainV1 s).pc = pl.base + BitVec.ofNat 64 13668 →
      (P pl ex).CodeLoaded (runI iMainV1 s).mem → (runI iMainV1 s).sp = s.sp →
      Mono s.mem (runI iMainV1 s).mem → Reach cpu (P pl ex) (runI iMainV1 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainV1 dMainV1 gMainV1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainV1 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainV1`
(function offsets 0x480 to 0x5a4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 2 parts `MainV1Seg.P<k>` (`iMainV1P<k>`, function offsets 0x480, 0x598); `MainV1Seg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw

theorem iMainV1_parts : iMainV1 = iMainV1P1 ++ iMainV1P2 := by decide +kernel

theorem MainV1Seg.runI_parts (s : State) : runI iMainV1 s = runI iMainV1P2 (runI iMainV1P1 s) := by
  rw [iMainV1_parts]
  simp only [runI, List.foldl_append]

end AeadNoLeaksK9Kern

namespace AeadNoLeaksK9Kern.MainV1Seg.P1
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainV1P1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainV1P1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainV1P1 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iMainV1P1 s).vregs.regs 0#5 =
    (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iMainV1P1 s).vregs.regs 1#5 =
    (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iMainV1P1 s).vregs.regs 2#5 =
    (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v3 (s : State) : (runI iMainV1P1 s).vregs.regs 3#5 =
    (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 3 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v4 (s : State) : (runI iMainV1P1 s).vregs.regs 4#5 =
    (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 4 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iMainV1P1 s).vregs.regs 5#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iMainV1P1 s).vregs.regs 6#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iMainV1P1 s).vregs.regs 7#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v8 (s : State) : (runI iMainV1P1 s).vregs.regs 8#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 8 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v9 (s : State) : (runI iMainV1P1 s).vregs.regs 9#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iMainV1P1 s).vregs.regs 10#5 =
    (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iMainV1P1 s).vregs.regs 11#5 =
    (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iMainV1P1 s).vregs.regs 12#5 =
    (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v13 (s : State) : (runI iMainV1P1 s).vregs.regs 13#5 =
    (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 13 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainV1P1 s).vregs.regs 14#5 =
    (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iMainV1P1 s).vregs.regs 15#5 =
    (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iMainV1P1 s).vregs.regs 16#5 =
    (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iMainV1P1 s).vregs.regs 17#5 =
    (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v18 (s : State) : (runI iMainV1P1 s).vregs.regs 18#5 =
    (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 18 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainV1P1 s).vregs.regs 19#5 =
    (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainV1P1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5))) :
    (runI iMainV1P1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainV1P1 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainV1Seg.P1

namespace AeadNoLeaksK9Kern.MainV1Seg.P2
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainV1P2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainV1P2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainV1P2 s) sym := T.run_agree run_eq.1 s

theorem out_v9 (s : State) : (runI iMainV1P2 s).vregs.regs 9#5 =
    (ext16 (s.vregs.regs 9#5) (s.vregs.regs 9#5) 4) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.ext16 (.v 9#5) (.v 9#5) 4) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainV1P2 s).vregs.regs 14#5 =
    (ext16 (s.vregs.regs 14#5) (s.vregs.regs 14#5) 8) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.ext16 (.v 14#5) (.v 14#5) 8) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainV1P2 s).vregs.regs 19#5 =
    (ext16 (s.vregs.regs 19#5) (s.vregs.regs 19#5) 12) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.ext16 (.v 19#5) (.v 19#5) 12) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainV1P2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[9#5, 14#5, 19#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([9#5, 14#5, 19#5] : List (BitVec 5))) :
    (runI iMainV1P2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainV1P2 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainV1Seg.P2
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV2Chain
/-! Generated by `gen.py`: segment `MainV2`, function offsets 0x61c to 0x740 of
`chacha20_poly1305_seal` (text offsets 0x35dc to 0x3700). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainV2 : Slice 13788 wMainV2 := by unfold Slice wMainV2; decide +kernel
theorem dMainV2 : wMainV2.map decode = iMainV2.map some := by decide +kernel
theorem gMainV2 : ∀ i ∈ iMainV2, Good i := by
  unfold iMainV2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainV2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainV2 s) → Q (runI iMainV2 s)) :
    chain Q iMainV2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainV2 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainV2
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainV2 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13788) (hal : s.spAligned = true)
    (h : (runI iMainV2 s).status = .Running →
      (runI iMainV2 s).pc = pl.base + BitVec.ofNat 64 14080 →
      (P pl ex).CodeLoaded (runI iMainV2 s).mem → (runI iMainV2 s).sp = s.sp →
      Mono s.mem (runI iMainV2 s).mem → Reach cpu (P pl ex) (runI iMainV2 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainV2 dMainV2 gMainV2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainV2 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainV2`
(function offsets 0x61c to 0x740 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 2 parts `MainV2Seg.P<k>` (`iMainV2P<k>`, function offsets 0x61c, 0x734); `MainV2Seg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw

theorem iMainV2_parts : iMainV2 = iMainV2P1 ++ iMainV2P2 := by decide +kernel

theorem MainV2Seg.runI_parts (s : State) : runI iMainV2 s = runI iMainV2P2 (runI iMainV2P1 s) := by
  rw [iMainV2_parts]
  simp only [runI, List.foldl_append]

end AeadNoLeaksK9Kern

namespace AeadNoLeaksK9Kern.MainV2Seg.P1
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainV2P1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainV2P1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainV2P1 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iMainV2P1 s).vregs.regs 0#5 =
    (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iMainV2P1 s).vregs.regs 1#5 =
    (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iMainV2P1 s).vregs.regs 2#5 =
    (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v3 (s : State) : (runI iMainV2P1 s).vregs.regs 3#5 =
    (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 3 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v4 (s : State) : (runI iMainV2P1 s).vregs.regs 4#5 =
    (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 4 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iMainV2P1 s).vregs.regs 5#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iMainV2P1 s).vregs.regs 6#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iMainV2P1 s).vregs.regs 7#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v8 (s : State) : (runI iMainV2P1 s).vregs.regs 8#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 8 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v9 (s : State) : (runI iMainV2P1 s).vregs.regs 9#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iMainV2P1 s).vregs.regs 10#5 =
    (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iMainV2P1 s).vregs.regs 11#5 =
    (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iMainV2P1 s).vregs.regs 12#5 =
    (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v13 (s : State) : (runI iMainV2P1 s).vregs.regs 13#5 =
    (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 13 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainV2P1 s).vregs.regs 14#5 =
    (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iMainV2P1 s).vregs.regs 15#5 =
    (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iMainV2P1 s).vregs.regs 16#5 =
    (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iMainV2P1 s).vregs.regs 17#5 =
    (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v18 (s : State) : (runI iMainV2P1 s).vregs.regs 18#5 =
    (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 18 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainV2P1 s).vregs.regs 19#5 =
    (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainV2P1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5))) :
    (runI iMainV2P1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainV2P1 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainV2Seg.P1

namespace AeadNoLeaksK9Kern.MainV2Seg.P2
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainV2P2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainV2P2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainV2P2 s) sym := T.run_agree run_eq.1 s

theorem out_v9 (s : State) : (runI iMainV2P2 s).vregs.regs 9#5 =
    (ext16 (s.vregs.regs 9#5) (s.vregs.regs 9#5) 12) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.ext16 (.v 9#5) (.v 9#5) 12) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainV2P2 s).vregs.regs 14#5 =
    (ext16 (s.vregs.regs 14#5) (s.vregs.regs 14#5) 8) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.ext16 (.v 14#5) (.v 14#5) 8) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainV2P2 s).vregs.regs 19#5 =
    (ext16 (s.vregs.regs 19#5) (s.vregs.regs 19#5) 4) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.ext16 (.v 19#5) (.v 19#5) 4) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainV2P2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[9#5, 14#5, 19#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([9#5, 14#5, 19#5] : List (BitVec 5))) :
    (runI iMainV2P2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainV2P2 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainV2Seg.P2
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainX6Chain
/-! Generated by `gen.py`: segment `MainX6`, function offsets 0x740 to 0x744 of
`chacha20_poly1305_seal` (text offsets 0x3700 to 0x3704). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainX6 : Slice 14080 wMainX6 := by unfold Slice wMainX6; decide +kernel
theorem dMainX6 : wMainX6.map decode = iMainX6.map some := by decide +kernel
theorem gMainX6 : ∀ i ∈ iMainX6, Good i := by
  unfold iMainX6
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainX6 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainX6 s) → Q (runI iMainX6 s)) :
    chain Q iMainX6 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainX6 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainX6
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainX6 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 14080) (hal : s.spAligned = true)
    (h : (runI iMainX6 s).status = .Running →
      (runI iMainX6 s).pc = pl.base + BitVec.ofNat 64 14084 →
      (P pl ex).CodeLoaded (runI iMainX6 s).mem → (runI iMainX6 s).sp = s.sp →
      Mono s.mem (runI iMainX6 s).mem → Reach cpu (P pl ex) (runI iMainX6 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainX6 dMainX6 gMainX6 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainX6 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainX6Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainX6`
(function offsets 0x740 to 0x744 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.MainX6Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainX6 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainX6) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainX6 s) sym := T.run_agree run_eq.1 s

theorem out_x6 (s : State) : (runI iMainX6 s).regs.regs 6#5 =
    ((s.regs.regs 6#5) - ((0x001#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[6#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([6#5] : List (BitVec 5))) :
    (runI iMainX6 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([6#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainX6 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainX6 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iMainX6 s).pstate =
    (AddWithCarry64 (s.regs.regs 6#5) (~~~((0x001#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainX6Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainX7Chain
/-! Generated by `gen.py`: segment `MainX7`, function offsets 0x7c0 to 0x7c4 of
`chacha20_poly1305_seal` (text offsets 0x3780 to 0x3784). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainX7 : Slice 14208 wMainX7 := by unfold Slice wMainX7; decide +kernel
theorem dMainX7 : wMainX7.map decode = iMainX7.map some := by decide +kernel
theorem gMainX7 : ∀ i ∈ iMainX7, Good i := by
  unfold iMainX7
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainX7 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainX7 s) → Q (runI iMainX7 s)) :
    chain Q iMainX7 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainX7 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainX7
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainX7 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 14208) (hal : s.spAligned = true)
    (h : (runI iMainX7 s).status = .Running →
      (runI iMainX7 s).pc = pl.base + BitVec.ofNat 64 14212 →
      (P pl ex).CodeLoaded (runI iMainX7 s).mem → (runI iMainX7 s).sp = s.sp →
      Mono s.mem (runI iMainX7 s).mem → Reach cpu (P pl ex) (runI iMainX7 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainX7 dMainX7 gMainX7 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainX7 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainX7Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainX7`
(function offsets 0x7c0 to 0x7c4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.MainX7Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainX7 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainX7) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainX7 s) sym := T.run_agree run_eq.1 s

theorem out_x7 (s : State) : (runI iMainX7 s).regs.regs 7#5 =
    ((s.regs.regs 7#5) - ((0x001#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 7 (by decide)]
  show T.A.den s (.sub (.reg 7#5) (.lit ((0x001#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[7#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([7#5] : List (BitVec 5))) :
    (runI iMainX7 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([7#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainX7 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainX7 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iMainX7 s).pstate =
    (AddWithCarry64 (s.regs.regs 7#5) (~~~((0x001#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 7#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainX7Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64aChain
/-! Generated by `gen.py`: segment `T64a`, function offsets 0xba4 to 0xbac of
`chacha20_poly1305_seal` (text offsets 0x3b64 to 0x3b6c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sT64a : Slice 15204 wT64a := by unfold Slice wT64a; decide +kernel
theorem dT64a : wT64a.map decode = iT64a.map some := by decide +kernel
theorem gT64a : ∀ i ∈ iT64a, Good i := by
  unfold iT64a
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainT64a (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hD : Rd s.mem (baseVal s (some 5#5) + BitVec.ofNat 64 48) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [5#5] s d (runI iT64a s) → d 5#5 = 0 → Q (runI iT64a s)) :
    chain Q iT64a s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [5#5] iT64a (fun _ => 0) d acc ∧ (d 5#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iT64a
      exact
      (Sim.cons (one_ldpx_off 0x03#5 0x04#5 0x05#5 0x0000000000000030#64 (by decide) (by decide) (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hD.perm_off (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachT64a {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 15204) (hal : s.spAligned = true)
    (hD : Rd s.mem (baseVal s (some 5#5) + BitVec.ofNat 64 48) 16)
    (h : (runI iT64a s).status = .Running →
      (runI iT64a s).pc = pl.base + BitVec.ofNat 64 15212 →
      (P pl ex).CodeLoaded (runI iT64a s).mem → (runI iT64a s).sp = s.sp →
      Mono s.mem (runI iT64a s).mem → Reach cpu (P pl ex) (runI iT64a s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sT64a dT64a gT64a (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainT64a s _ hal hD (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64aRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64a`
(function offsets 0xba4 to 0xbac of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.T64aSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iT64a T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iT64a) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iT64a s) sym := T.run_agree run_eq.1 s

theorem out_x3 (s : State) : (runI iT64a s).regs.regs 3#5 =
    (Memory.read64 s.mem ((s.regs.regs 5#5) + 0x0000000000000030#64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 3 (by decide)]
  show T.A.den s (.ld .init (.add (.reg 5#5) 0x0000000000000030#64)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x4 (s : State) : (runI iT64a s).regs.regs 4#5 =
    (Memory.read64 s.mem (((s.regs.regs 5#5) + 0x0000000000000030#64) + 8#64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 4 (by decide)]
  show T.A.den s (.ld .init (.add (.add (.reg 5#5) 0x0000000000000030#64) 8#64)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[3#5, 4#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([3#5, 4#5] : List (BitVec 5))) :
    (runI iT64a s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([3#5, 4#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iT64a s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iT64a s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iT64a s).pstate =
    (AddWithCarry64 (s.regs.regs 2#5) (~~~((0x010#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 2#5), (.not (.lit ((0x010#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.T64aSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64bChain
/-! Generated by `gen.py`: segment `T64b`, function offsets 0xbb0 to 0xbcc of
`chacha20_poly1305_seal` (text offsets 0x3b70 to 0x3b8c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sT64b : Slice 15216 wT64b := by unfold Slice wT64b; decide +kernel
theorem dT64b : wT64b.map decode = iT64b.map some := by decide +kernel
theorem gT64b : ∀ i ∈ iT64b, Good i := by
  unfold iT64b
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainT64b (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [1#5] s d (runI iT64b s) → d 1#5 = 16 → Q (runI iT64b s)) :
    chain Q iT64b s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [1#5] iT64b (fun _ => 0) d acc ∧ (d 1#5 = 16) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iT64b
      exact
      (Sim.cons (one_ld1n_post 0x0#2 1 0x14#5 0x01#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _)))))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachT64b {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 15216) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 16)
    (h : (runI iT64b s).status = .Running →
      (runI iT64b s).pc = pl.base + BitVec.ofNat 64 15244 →
      (P pl ex).CodeLoaded (runI iT64b s).mem → (runI iT64b s).sp = s.sp →
      Mono s.mem (runI iT64b s).mem → Reach cpu (P pl ex) (runI iT64b s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sT64b dT64b gT64b (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainT64b s _ hal hI (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64bRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64b`
(function offsets 0xbb0 to 0xbcc of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.T64bSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iT64b T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iT64b) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iT64b s) sym := T.run_agree run_eq.1 s

theorem out_v20 (s : State) : (runI iT64b s).vregs.regs 20#5 =
    ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 20 (by decide)]
  show T.E.den s (.xor (.q .init (.reg 1#5)) (.v 0#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iT64b s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 16#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 16#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x8 (s : State) : (runI iT64b s).regs.regs 8#5 =
    (adcV (s.regs.regs 8#5) (umovL 64 0 ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5))) false) := by
  rw [(agree s).x, T.snap_x run_eq.2 8 (by decide)]
  show T.A.den s (.adc (.reg 8#5) (.lane 64 0 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.lit false)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x9 (s : State) : (runI iT64b s).regs.regs 9#5 =
    (adcV (s.regs.regs 9#5) (umovL 64 1 ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5))) (adcC (s.regs.regs 8#5) (umovL 64 0 ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5))) false)) := by
  rw [(agree s).x, T.snap_x run_eq.2 9 (by decide)]
  show T.A.den s (.adc (.reg 9#5) (.lane 64 1 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.carry (.reg 8#5) (.lane 64 0 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.lit false))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x10 (s : State) : (runI iT64b s).regs.regs 10#5 =
    (adcV (s.regs.regs 10#5) (s.regs.regs 15#5) (adcC (s.regs.regs 9#5) (umovL 64 1 ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5))) (adcC (s.regs.regs 8#5) (umovL 64 0 ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5))) false))) := by
  rw [(agree s).x, T.snap_x run_eq.2 10 (by decide)]
  show T.A.den s (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.carry (.reg 8#5) (.lane 64 0 (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.lit false)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[1#5, 8#5, 9#5, 10#5, 11#5, 12#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([1#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5))) :
    (runI iT64b s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([1#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5] : List (BitVec 5))) :
    (runI iT64b s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iT64b s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.T64bSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64cChain
/-! Generated by `gen.py`: segment `T64c`, function offsets 0xc34 to 0xc48 of
`chacha20_poly1305_seal` (text offsets 0x3bf4 to 0x3c08). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sT64c : Slice 15348 wT64c := by unfold Slice wT64c; decide +kernel
theorem dT64c : wT64c.map decode = iT64c.map some := by decide +kernel
theorem gT64c : ∀ i ∈ iT64c, Good i := by
  unfold iT64c
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainT64c (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hO : Wr s.mem (baseVal s (some 0#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5] s d (runI iT64c s) → d 0#5 = 16 → Q (runI iT64c s)) :
    chain Q iT64c s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5] iT64c (fun _ => 0) d acc ∧ (d 0#5 = 16) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iT64c
      exact
      (Sim.cons (one_st1n_post 0x0#2 1 0x14#5 0x00#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _)))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachT64c {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 15348) (hal : s.spAligned = true)
    (hO : Wr s.mem (baseVal s (some 0#5)) 16)
    (h : (runI iT64c s).status = .Running →
      (runI iT64c s).pc = pl.base + BitVec.ofNat 64 15368 →
      (P pl ex).CodeLoaded (runI iT64c s).mem → (runI iT64c s).sp = s.sp →
      Mono s.mem (runI iT64c s).mem → Reach cpu (P pl ex) (runI iT64c s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sT64c dT64c gT64c (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainT64c s _ hal hO (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.T64cRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64c`
(function offsets 0xc34 to 0xc48 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.T64cSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iT64c T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iT64c) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iT64c s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iT64c s).vregs.regs 0#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.v 5#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iT64c s).vregs.regs 5#5 =
    (s.vregs.regs 10#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.v 10#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iT64c s).vregs.regs 10#5 =
    (s.vregs.regs 15#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.v 15#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x0 (s : State) : (runI iT64c s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 16#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 16#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x2 (s : State) : (runI iT64c s).regs.regs 2#5 =
    ((s.regs.regs 2#5) - ((0x010#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 2 (by decide)]
  show T.A.den s (.sub (.reg 2#5) (.lit ((0x010#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 2#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 2#5] : List (BitVec 5))) :
    (runI iT64c s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 2#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 5#5, 10#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 5#5, 10#5] : List (BitVec 5))) :
    (runI iT64c s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 5#5, 10#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iT64c s).mem =
    (Memory.write128 s.mem (s.regs.regs 0#5) (s.vregs.regs 20#5)) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 .init (.reg 0#5) (.v 20#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.T64cSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.TailLib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the seal kernel

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.TB

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## From `Hyp` -/

section hyp
variable {c : Ctx}

theorem hP (hc : Hyp c) : bsslAeadLib.Placeable c.env.pl := placeable hc.entry.1

theorem hcpu (hc : Hyp c) : CpuHas kbits c.cpu := by
  intro b hb
  simp only [kbits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (cpuOk hc.entry.1).1
  · exact (cpuOk hc.entry.1).2

theorem pre (hc : Hyp c) : KernelPre c.g c.s0 ∧ c.g.io.Ok := by
  have h := W.unwithin hc.within
  simp only [kernelSealSpec] at h
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  unfold IoBuf.pre at h2
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h2
  exact h2.1

theorem n_le_o (hc : Hyp c) : c.n ≤ c.g.io.o.length := (pre hc).1.2.2.2.1

theorem n_lt (hc : Hyp c) : c.n < 2 ^ 38 := by
  have := (pre hc).1.2.2.2.2.2.2.1
  unfold Ctx.n; omega

theorem ct_length (c : Ctx) : c.ct.length = c.n := by
  unfold Ctx.ct Ctx.n; exact chacha20Encrypt_length _ _ _ _

theorem al (hc : Hyp c) {s : State} (h : s.sp = c.sp1) : s.spAligned = true := by
  have h0 : (c.s0.sp &&& 0b1111#64) = 0#64 := hc.entry.2.2.2.2.1
  unfold State.spAligned
  rw [h]
  unfold Ctx.sp1
  have e : ∀ x : BitVec 64, (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    intro x
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h1 : c.s0.sp.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat h0; rw [e] at this; simpa using this
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

end hyp

/-! ## Permissions -/

theorem rd_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (off n : Nat)
    (hn : off + n ≤ bs.length) : Rd m (a + BitVec.ofNat 64 off) n := by
  intro k len hk
  rw [add_add_ofNat]
  exact canRead_slice h _ _ (by omega)

theorem wr_of {m : Memory} {b : BitVec 64} {n : Nat}
    (h : ∀ i < n, ((fun p : Option Perm => p.w && !p.x) (m.perm (b + BitVec.ofNat 64 i))) = true) :
    Wr m b n := by
  intro k len hk
  refine (Frozen.allPerm_iff m _ _ len).2 fun i hi => ?_
  rw [add_add_ofNat]
  exact h (k + i) (by omega)

theorem wr_of_canWrite {m : Memory} {b : BitVec 64} {n : Nat} (h : m.canWrite b n = true) : Wr m b n :=
  wr_of fun _ hi => (Frozen.allPerm_iff m _ b n).1 h _ hi

/-! ## Values -/

theorem vbytes_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    vbytes (m.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  apply List.ext_getElem
  · simp [vbytes_length]; omega
  · intro j h1 h2
    simp only [vbytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [read128_of h off hn j (by simpa [vbytes_length] using h1)]

theorem extract8_eq (w : BitVec 128) (i : Nat) :
    w.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

theorem leBytesToNum_vbytes (w : BitVec 128) : leBytesToNum (vbytes w) = w.toNat := by
  have e : vbytes w = (List.range 16).map fun i => BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
    simp only [vbytes, extract8_eq]
  rw [e, leBytesToNum_leBytes]
  exact Nat.mod_eq_of_lt (by have := w.isLt; simpa using this)

theorem umov_val (w : BitVec 128) :
    (umovL 64 0 w).toNat + 2 ^ 64 * (umovL 64 1 w).toNat = w.toNat := by
  simp only [umovL, getSimdLane, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm : ((1#128 <<< 64) - 1#128).toNat = 2 ^ 64 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have := w.isLt
  simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.one_mul]
  omega

theorem extract8_eq' {w : Nat} (v : BitVec w) (i : Nat) :
    v.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (v.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

theorem leBytes_eq_leN {w : Nat} (v : BitVec w) (n : Nat) : leBytes n v = leN n v.toNat := by
  simp only [leBytes, leN, extract8_eq']

theorem leBytesToNum_leN (n a : Nat) : leBytesToNum (leN n a) = a % 256 ^ n :=
  leBytesToNum_leBytes a n

/-! ## The ciphertext 16 bytes at a time -/

theorem take16_of_take64 (l : List (BitVec 8)) (a b : Nat) (hb : b + 16 ≤ 64) :
    (((l.drop a).take 64).drop b).take 16 = (l.drop (a + b)).take 16 := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem kb_succ (c : Ctx) (j : Nat) :
    chacha20Block c.g.key (1#32 + BitVec.ofNat 32 j) c.g.nonce = c.kb (1 + j) := by
  unfold Ctx.kb
  congr 1
  rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]

/-- Bytes `[k, k + 16)` of the ciphertext: the input's, xored with bytes `k % 64 …` of block `1 + k / 64`. -/
theorem ct_chunk (c : Ctx) (k : Nat) (hk16 : k % 16 = 0) (hk : k + 16 ≤ c.n) :
    (c.ct.drop k).take 16 =
      xorBytes ((c.g.io.x.drop k).take 16) (((c.kb (1 + k / 64)).drop (k % 64)).take 16) := by
  have hb : k % 64 + 16 ≤ 64 := by omega
  have hk' : k = 64 * (k / 64) + k % 64 := by omega
  have h1 := AeadNoLeaksK9S.chacha20Encrypt_block c.g.key 1#32 c.g.nonce c.g.io.x (k / 64)
    (by unfold Ctx.n at hk; omega)
  rw [kb_succ] at h1
  have e1 : (c.ct.drop k).take 16 = (((c.ct.drop (64 * (k / 64))).take 64).drop (k % 64)).take 16 := by
    rw [take16_of_take64 _ _ _ hb, ← hk']
  have e2 : (c.g.io.x.drop k).take 16 =
      (((c.g.io.x.drop (64 * (k / 64))).take 64).drop (k % 64)).take 16 := by
    rw [take16_of_take64 _ _ _ hb, ← hk']
  rw [e1, e2]
  unfold Ctx.ct
  rw [h1, AeadNoLeaksK9S.xorBytes_chunk]

/-! ## One Poly1305 block on the registers -/

theorem accR_eq (r : BitVec 5 → BitVec 64) : accR r = acc3 (r 8#5) (r 9#5) (r 10#5) := rfl

theorem modstep (A Ac n R A' H : Nat) (hA : A % p1305 = Ac % p1305)
    (h : A' + (2 ^ 130 - 5) * H = (A + n) * R) : A' % p1305 = R * (Ac + n) % p1305 := by
  have h1 : A' % p1305 = ((A + n) * R) % p1305 := by
    rw [← h]; unfold p1305; simp [Nat.add_mul_mod_self_left]
  rw [h1, Nat.mul_comm, Nat.mul_mod, Nat.add_mod, hA, ← Nat.add_mod, ← Nat.mul_mod]

/-- `poly_add` of `m0 + 2^64 m1` (the 16 bytes `blk`) from `r` to `r1`, then `poly_mul` to `r'`:
the accumulator of `adP ++ msg` becomes that of `adP ++ (msg ++ blk)`. -/
theorem poly_blk (c : Ctx) {msg blk : List (BitVec 8)} (hmsg : msg.length % 16 = 0)
    (hblk : blk.length = 16) {r r1 r' : BitVec 5 → BitVec 64} {m0 m1 : BitVec 64}
    (hacc : accR r % p1305 = accumulate c.rN 0 (c.adP ++ msg) % p1305) (hkey : keyR r = c.rN)
    (h16 : (r 16#5).toNat < 2 ^ 60) (h17 : (r 17#5).toNat < 2 ^ 60) (h10 : (r 10#5).toNat ≤ 4)
    (h15 : r 15#5 = 1#64)
    (e8 : r1 8#5 = adcV (r 8#5) m0 false) (e9 : r1 9#5 = adcV (r 9#5) m1 (adcC (r 8#5) m0 false))
    (e10 : r1 10#5 = adcV (r 10#5) (r 15#5) (adcC (r 9#5) m1 (adcC (r 8#5) m0 false)))
    (e16 : r1 16#5 = r 16#5) (e17 : r1 17#5 = r 17#5)
    (hm : m0.toNat + 2 ^ 64 * m1.toNat = leBytesToNum blk) (ho : PolyMulOut r1 r') :
    (r' 10#5).toNat ≤ 4 ∧ accR r' % p1305 = accumulate c.rN 0 (c.adP ++ (msg ++ blk)) % p1305 ∧
      r' 16#5 = r 16#5 ∧ r' 17#5 = r 17#5 := by
  have h15' : (r 15#5).toNat = 1 := by rw [h15]; rfl
  obtain ⟨b10, hsum⟩ := polyAdd_val (r 8#5) (r 9#5) (r 10#5) m0 m1 (r 15#5) h10 h15'
  have a1 : accR r1 = accR r + leBytesToNum blk + 2 ^ 128 := by
    rw [accR_eq, accR_eq, e8, e9, e10, hsum, hm]
  have k1 : keyR r1 = c.rN := by unfold keyR; rw [e16, e17]; exact hkey
  obtain ⟨b10', H, hH⟩ := polyMul_acc ho (by rw [e10]; omega) (by rw [e16]; exact h16)
    (by rw [e17]; exact h17)
  have o16 : r' 16#5 = r 16#5 := by rw [ho.2.2.2 16#5 (by decide), e16]
  have o17 : r' 17#5 = r 17#5 := by rw [ho.2.2.2 17#5 (by decide), e17]
  refine ⟨b10', ?_, o16, o17⟩
  have hl : (c.adP ++ msg).length % 16 = 0 := by
    unfold Ctx.adP
    rw [List.length_append, Nat.add_mod, AeadNoLeaksK9S.append_pad16_length_mod, hmsg]
  rw [← List.append_assoc, AeadNoLeaksK9S.accumulate_append _ _ _ _ hl,
    AeadNoLeaksK9S.accumulate_block _ _ _ hblk, Nat.mod_mod]
  have := modstep (accR r) (accumulate c.rN 0 (c.adP ++ msg)) (leBytesToNum blk + 2 ^ 128) c.rN
    (accR r') H hacc (by rw [hH, a1, k1, Nat.add_assoc])
  rw [this, Nat.add_assoc]

/-! ## `poly_mul` fetched at a text offset -/

theorem pm_dec : polyMulWords.map decode = pmIs.map some := by decide +kernel
theorem pm_get : ∀ k, k < 26 → (polyMulWords[k]?).bind decode = pmIs[k]? := by decide +kernel
theorem pm_len : pmIs.length = 26 := by decide +kernel

theorem pm_fetch {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {F : Nat} (S : Slice F polyMulWords) (hF : F % 4 = 0) (hlen : F + 4 * polyMulWords.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * polyMulWords.length ≤ r.off)) = true)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    ∀ k, k < 26 → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) =
      (polyMulWords[k]?).bind decode := by
  intro k hk
  rw [pm_get k hk, List.getElem?_eq_getElem (by rw [pm_len]; exact hk)]
  exact fetch_block hP S pm_dec hF hlen hrel m k _ hCL

/-! ## Memory at the labels -/

section memk
variable {c : Ctx}

theorem dataBytes_length (hc : Hyp c) : c.dataBytes.length = 64 := by
  have h := (pre hc).1
  unfold Ctx.dataBytes
  simp only [List.length_append, h.2.1, h.2.2.1, zeros, List.length_replicate, leN, List.length_map,
    List.length_range]

theorem data_readable {m : Memory} {k : Nat} (hm : m ⊨ c.memK k) : Readable m c.data c.dataBytes := by
  unfold Ctx.memK Ctx.rest at hm
  exact readable_of_rw (Satisfies.of_eq hm (by ac_rfl) :
    m ⊨ (c.data ↦ₛ c.dataBytes) ∗ (ioMid c.g.io c.ct k ∗ argPost c.g.adAt c.adPtr c.g.ad ∗
      bytesIn c.g.roE c.g.exPtr c.g.ex ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗
        Lent c.env.pl ∗ c.R))

theorem toNat_leBytes8 (v : BitVec 64) : v.toNat = leBytesToNum (leBytes 8 v) := by
  rw [leBytes_eq_leN, leBytesToNum_leN]
  exact (Nat.mod_eq_of_lt (by have := v.isLt; simpa using this)).symm

theorem leBytes_read64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    leBytes 8 (m.read64 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 8 := by
  apply List.ext_getElem
  · simp [leBytes_length]; omega
  · intro j h1 h2
    rw [leBytes_getElem, read64_of h off hn j (by simpa [leBytes_length] using h1)]
    simp

theorem dataBytes_split (hc : Hyp c) :
    c.dataBytes = (c.g.key ++ zeros 4 ++ c.g.nonce) ++ (leN 8 c.g.exPtr.toNat ++ leN 8 c.g.ex.length) := by
  unfold Ctx.dataBytes; simp only [List.append_assoc]

theorem prefix_length (hc : Hyp c) : (c.g.key ++ zeros 4 ++ c.g.nonce).length = 48 := by
  have h := (pre hc).1
  simp only [List.length_append, h.2.1, h.2.2.1, zeros, List.length_replicate]

theorem leN_length (n a : Nat) : (leN n a).length = n := by simp [leN]

/-- `ldp x3, x4, [x5, #48]` reads the extra ciphertext's address and length. -/
theorem data_x3 (hc : Hyp c) {m : Memory} {k : Nat} (hm : m ⊨ c.memK k) :
    m.read64 (c.data + 0x0000000000000030#64) = c.g.exPtr := by
  have h := leBytes_read64 (data_readable hm) 48 (by rw [dataBytes_length hc]; omega)
  rw [dataBytes_split hc, List.drop_left' (prefix_length hc), List.take_left' (leN_length _ _),
    leBytes_eq_leN] at h
  apply BitVec.eq_of_toNat_eq
  have h2 := congrArg leBytesToNum h
  rw [leBytesToNum_leN, leBytesToNum_leN] at h2
  have b1 := (m.read64 (c.data + BitVec.ofNat 64 48)).isLt
  have b2 := c.g.exPtr.isLt
  simp only [Nat.reducePow] at b1 b2 h2
  exact (Nat.mod_eq_of_lt b1).symm.trans (h2.trans (Nat.mod_eq_of_lt b2))

theorem data_x4 (hc : Hyp c) {m : Memory} {k : Nat} (hm : m ⊨ c.memK k) :
    m.read64 (c.data + 0x0000000000000030#64 + 8#64) = BitVec.ofNat 64 c.g.ex.length := by
  have h := leBytes_read64 (data_readable hm) 56 (by rw [dataBytes_length hc])
  have e : c.dataBytes = (c.g.key ++ zeros 4 ++ c.g.nonce ++ leN 8 c.g.exPtr.toNat) ++
      leN 8 c.g.ex.length := rfl
  have el : (c.g.key ++ zeros 4 ++ c.g.nonce ++ leN 8 c.g.exPtr.toNat).length = 56 := by
    rw [List.length_append, prefix_length hc, leN_length]
  rw [e, List.drop_left' el, List.take_of_length_le (by rw [leN_length]), leBytes_eq_leN] at h
  rw [show (0x0000000000000030#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  have h2 := congrArg leBytesToNum h
  rw [leBytesToNum_leN, leBytesToNum_leN] at h2
  have b1 := (m.read64 (c.data + BitVec.ofNat 64 56)).isLt
  simp only [Nat.reducePow] at b1 h2
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt b1).symm.trans h2

/-- The input from byte `k` on. -/
theorem inp_readable (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) :
    Readable m (c.g.io.inp + BitVec.ofNat 64 k) (c.g.io.x.drop k) :=
  ioMid_readable (pre hc).2 (by rw [ct_length]; exact hk) hm

theorem rd_inp (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) (len : Nat)
    (hl : k + len ≤ c.n) : Rd m (c.g.io.inp + BitVec.ofNat 64 k) len := by
  have := rd_of (inp_readable hc hk hm) 0 len (by simp; unfold Ctx.n at hl; omega)
  simpa using this

theorem read_inp (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) (off : Nat)
    (hl : k + off + 16 ≤ c.n) :
    vbytes (m.read128 (c.g.io.inp + BitVec.ofNat 64 k + BitVec.ofNat 64 off)) =
      (c.g.io.x.drop (k + off)).take 16 := by
  rw [vbytes_read128 (inp_readable hc hk hm) off (by simp; unfold Ctx.n at hl; omega), List.drop_drop]

/-- Storing the 16 ciphertext bytes `[k, k + 16)`. -/
theorem store16 (hc : Hyp c) {m : Memory} {k : Nat} (hk : k + 16 ≤ c.n) (hm : m ⊨ c.memK k)
    (w : BitVec 128) (hw : vbytes w = (c.ct.drop k).take 16) :
    m.canWrite (c.g.io.out + BitVec.ofNat 64 k) 16 = true ∧
      (m.write128 (c.g.io.out + BitVec.ofNat 64 k) w ⊨ c.memK (k + 16)) :=
  ioMid_write128 (by rw [ct_length]; exact hk) (by have := n_le_o hc; omega) hm w hw

end memk

/-! ## Chained Poly1305 blocks and `poly_mul` as a step -/

theorem accOk_congr {c : Ctx} {msg : List (BitVec 8)} {r r' : BitVec 5 → BitVec 64}
    (h : AccOk c msg r) (e : ∀ i : BitVec 5, (8 ≤ i.toNat ∧ i.toNat ≤ 10) ∨ i.toNat = 15 ∨ i.toNat = 16 ∨
      i.toNat = 17 → r' i = r i) : AccOk c msg r' := by
  have e8 := e 8#5 (by decide)
  have e9 := e 9#5 (by decide)
  have e10 := e 10#5 (by decide)
  have e15 := e 15#5 (by decide)
  have e16 := e 16#5 (by decide)
  have e17 := e 17#5 (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, by rw [e16]; exact h3, by rw [e17]; exact h4, by rw [e10]; exact h5, by rw [e15]; exact h6⟩
  · unfold accR; rw [e8, e9, e10]; exact h1
  · unfold keyR; rw [e16, e17]; exact h2

theorem pm_step {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} (S : Slice F polyMulWords) (hF : F % 4 = 0)
    (hlen : F + 4 * polyMulWords.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * polyMulWords.length ≤ r.off)) = true)
    (t : State) {Q : State → Prop} (hrun : t.status = .Running) (hCL : (P pl ex).CodeLoaded t.mem)
    (hpc : t.pc = pl.base + BitVec.ofNat 64 F)
    (K : ∀ r' ps', PolyMulOut t.regs.regs r' →
      Reach cpu (P pl ex) (mkS t (t.pc + 104#64) r' t.sp ps' t.mem t.vregs.regs) Q) :
    Reach cpu (P pl ex) t Q := by
  have h := reach_polyMul (cpu := cpu) (p := P pl ex) (s0 := t) (pc := t.pc) (sp := t.sp) (m := t.mem)
    (v := t.vregs.regs) hrun (by rw [hpc]; exact pm_fetch hP S hF hlen hrel hCL) t.regs.regs t.pstate
    (Q := fun s' => ∃ r' ps', s' = mkS t (t.pc + 104#64) r' t.sp ps' t.mem t.vregs.regs ∧
      PolyMulOut t.regs.regs r') (fun r' ps' ho => ⟨r', ps', rfl, ho⟩)
  rw [mkS_self] at h
  refine Reach.trans h ?_
  rintro _ ⟨r', ps', rfl, ho⟩
  exact K r' ps' ho

/-! ## 64 bytes at a time -/

end AeadNoLeaksK9S.TB
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.HxOk
/-! # The extra-ciphertext loop of the seal kernel (`0xd50–0xe7c`)

From `HxInv` at `0xd50`: `cbz x4` to finalize; the loop at `0xd54` hashes whole 16-byte blocks of
the extra ciphertext (`ld1 {v20.16b}, [x3], #16`, `polyBlk` at `0xd60`, `x4 -= 16`); the last partial
block is gathered into `v20` byte by byte from its end (`0xdf0–0xe00`) and hashed as a full block
(`polyBlk` at `0xe04`), which is `pad16`; then finalize (`KFin`). Memory is only read. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `ldrb wt, [xn, #off]!`. -/
theorem ex_ldrb_pre (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PreIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht,
    hn, Memory.readSized, AddrMode.baseReg, State.writeReg]

/-- `add xd, xn, xk`. -/
theorem ex_add_reg (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  rw [ex_add_shift d n k hd hn hk]; simp [shift64]

end exec

/-! ## A loaded block -/

theorem toNat_leBytes16 (x : BitVec 128) : x.toNat = leBytesToNum (leBytes 16 x) := by
  simp only [leBytes, List.range, List.range.loop, List.map, leBytesToNum, List.foldr_cons,
    List.foldr_nil, BitVec.extractLsb'_toNat]
  have := x.isLt
  omega

theorem read128_val {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    (m.read128 (a + BitVec.ofNat 64 off)).toNat = leBytesToNum ((bs.drop off).take 16) := by
  rw [toNat_leBytes16]
  congr 1
  apply List.ext_getElem
  · simp [leBytes_length]; omega
  intro j h1 h2
  rw [leBytes_getElem _ _ _ h1, read128_of h off hn j (by simpa [leBytes_length] using h1)]
  simp

/-! ## What the code keeps -/

theorem base_r {c : Ctx} {s0 : State} {r r' : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {m : Memory} (b : Base c s0 r sp v m) (h : KeepH r r') :
    Base c s0 r' sp v m := by
  have g : ∀ i : BitVec 5, (i = 5#5 ∨ 15 ≤ i.toNat) → r' i = r i := by
    intro i hi
    refine h i ?_ ?_ ?_
    · rintro rfl; simp at hi
    · rintro rfl; simp at hi
    · rcases hi with rfl | hi
      · left; decide
      · right; omega
  refine ⟨b.run, b.cl, b.sp, ?_, ?_, ?_, b.v31, ?_, ?_, ?_, b.v27, b.mem⟩
  · rw [g 5#5 (Or.inl rfl)]; exact b.x5
  · rw [g 15#5 (Or.inr (by decide))]; exact b.x15
  · intro k h1 h2; rw [g k (Or.inr (by omega))]; exact b.cs k h1 h2
  · unfold keyR; rw [g 16#5 (Or.inr (by decide)), g 17#5 (Or.inr (by decide))]; exact b.key
  · rw [g 16#5 (Or.inr (by decide))]; exact b.k16
  · rw [g 17#5 (Or.inr (by decide))]; exact b.k17

theorem base_v {c : Ctx} {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {v v' : BitVec 5 → BitVec 128} {m : Memory} (b : Base c s0 r sp v m)
    (h : ∀ i : BitVec 5, i ≠ 20#5 → v' i = v i) : Base c s0 r sp v' m :=
  ⟨b.run, b.cl, b.sp, b.x5, b.x15, b.cs, by rw [h 31#5 (by decide)]; exact b.v31, b.key, b.k16, b.k17,
    by rw [h 27#5 (by decide)]; exact b.v27, b.mem⟩

theorem keepH_upd {r0 r : BitVec 5 → BitVec 64} (h : KeepH r0 r) {d : BitVec 5}
    (hd : d = 3#5 ∨ d = 4#5 ∨ (8 ≤ d.toNat ∧ d.toNat ≤ 14)) (x : BitVec 64) : KeepH r0 (upd r d x) := by
  intro i a b c
  have : i ≠ d := by
    rintro rfl
    rcases hd with rfl | rfl | hd
    · exact a rfl
    · exact b rfl
    · omega
  rw [upd_ne _ _ this]; exact h i a b c

theorem keepH_of_814 {r r' : BitVec 5 → BitVec 64} (h : Keep814 r r') : KeepH r r' :=
  fun i _ _ c => h i c

/-- Finalize from an `mkS` state. -/
theorem fin_of {c : Ctx} (hf : KFin c) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {m : Memory} (b : Base c s0 r sp v m)
    (h10 : (r 10#5).toNat ≤ 4) (hacc : accR r % p1305 = tgt c) :
    Reach c.cpu c.p (mkS s0 (At c.env.pl 0xe80) r sp ps m v) c.Q :=
  hf _ ⟨⟨b.run, b.cl, b.sp, b.x5, b.x15, b.cs, b.v31⟩, rfl, ⟨b.key, b.k16, b.k17, b.v27, h10, hacc⟩,
    b.mem⟩

/-- The extra ciphertext is readable. -/
theorem ex_readable {c : Ctx} {m : Memory} (h : m ⊨ c.memK c.n) : Readable m c.g.exPtr c.g.ex := by
  have h' : m ⊨ bytesIn c.g.roE c.g.exPtr c.g.ex ∗ (ioMid c.g.io c.ct c.n ∗
      argPost c.g.adAt c.adPtr c.g.ad ∗ (c.data ↦ₛ c.dataBytes) ∗
      (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R) :=
    Satisfies.of_eq h (by simp only [Ctx.memK, Ctx.rest]; ac_rfl)
  exact readable_of_bytesIn h'

theorem ex_bound (c : Ctx) (hc : Hyp c) : c.g.ex.length < 2 ^ 38 := by
  have := (kernelPre_of c hc).2.2.2.2.2.2.1
  omega

/-! ## The byte loop (`0xdf0–0xe00`) -/

section run
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem dec_one (q : BitVec 64) (j : Nat) (hj : 1 ≤ j) (hj' : j < 2 ^ 64) :
    q + BitVec.ofNat 64 j + 0xffffffffffffffff#64 = q + BitVec.ofNat 64 (j - 1) := by
  rw [BitVec.add_assoc]
  refine congrArg (q + ·) ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- One pass of the byte loop on byte `j - 1` of `w` (at `q`). -/
theorem biter (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State}
    (hrun : s0.status = .Running) {m : Memory} (hC : (P pl ex).CodeLoaded m) (q : BitVec 64)
    (w : List (BitVec 8)) (hw : w.length < 16) (hq : Readable m q w) (j : Nat)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
    (hj1 : 1 ≤ j) (hj : j ≤ w.length) (h4 : r 4#5 = BitVec.ofNat 64 j)
    (h3 : r 3#5 = q + BitVec.ofNat 64 j) (hv : (v 20#5).toNat = leBytesToNum (w.drop j)) :
    Reach cpu (P pl ex) (mkS s0 (At pl 0xdf0) r sp ps m v) (fun s => ∃ r' ps' v',
      s = mkS s0 (At pl (if 2 ≤ j then 0xdf0 else 0xe04)) r' sp ps' m v' ∧
      (∀ i, i ≠ 3#5 → i ≠ 4#5 → i ≠ 11#5 → r' i = r i) ∧ r' 3#5 = q + BitVec.ofNat 64 (j - 1) ∧
      r' 4#5 = BitVec.ofNat 64 (j - 1) ∧ (v' 20#5).toNat = leBytesToNum (w.drop (j - 1)) ∧
      ∀ i, i ≠ 20#5 → v' i = v i) := by
  have ea : r 3#5 + 0xffffffffffffffff#64 = q + BitVec.ofNat 64 (j - 1) := by
    rw [h3]; exact dec_one q j hj1 (by omega)
  have hrd : m.canRead (r 3#5 + 0xffffffffffffffff#64) 1 = true := by
    rw [ea]; exact canRead_slice hq _ 1 (by omega)
  have hbyte : m.read8 (r 3#5 + 0xffffffffffffffff#64) = w[j - 1]'(by omega) := by
    rw [ea]; exact read8_of hq _ (by omega)
  have hlt : (v 20#5).toNat < 2 ^ 120 := by
    rw [hv]
    refine lt_of_lt_of_le (AeadNoLeaksK9S.leBytesToNum_lt _) ?_
    rw [show (2 : Nat) ^ 120 = 256 ^ 15 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by simp; omega)
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_ext 20#5 20#5 20#5 0xf#4) ?_
  rw [At4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_ldrb_pre 11#5 3#5 (by decide) (by decide) 0xffffffffffffffff#64 (by simpa using hrd)) ?_
  rw [At4]
  refine go hcpu hP hrun hC (by omega) _ (by decide) (HashAd.ex_ins_b0 20#5 11#5 (by decide)) ?_
  rw [At4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (HashAd.ex_subs_imm 4#5 4#5 (by decide) (by decide) 0x001#12) ?_
  rw [At4]
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_bcond .GT 0xfffffffffffffff0#64) ?_
  generalize hR : upd (upd r 3#5 (r 3#5 + 0xffffffffffffffff#64)) 11#5
    ((m.read8 (r 3#5 + 0xffffffffffffffff#64)).zeroExtend 64) = R
  have R4 : R 4#5 = BitVec.ofNat 64 j := by rw [← hR]; simp [upd, h4]
  have R3 : R 3#5 = q + BitVec.ofNat 64 (j - 1) := by rw [← hR]; simp [upd, ea]
  have R11 : R 11#5 = (w[j - 1]'(by omega)).zeroExtend 64 := by rw [← hR]; simp [upd, hbyte]
  have Rk : ∀ i, i ≠ 3#5 → i ≠ 4#5 → i ≠ 11#5 → R i = r i := by
    intro i a b c; rw [← hR]; simp [upd, a, c]
  have hv' : ((upd (upd v 20#5 (((v 20#5 ++ v 20#5) >>> ((0xf#4 : BitVec 4).toNat * 8)).truncate 128))
      20#5 (((upd v 20#5 (((v 20#5 ++ v 20#5) >>> ((0xf#4 : BitVec 4).toNat * 8)).truncate 128)) 20#5 &&&
        ~~~0xff#128) ||| (R 11#5).zeroExtend 128 &&& 0xff#128)) 20#5).toNat =
        leBytesToNum (w.drop (j - 1)) := by
    simp only [upd_same]
    have hd : leBytesToNum (w.drop (j - 1)) = (w[j - 1]'(by omega)).toNat + 256 * leBytesToNum (w.drop j) := by
      rw [List.drop_eq_getElem_cons (show j - 1 < w.length by omega), show j - 1 + 1 = j by omega]; rfl
    rw [show (0xf#4 : BitVec 4).toNat * 8 = 15 * 8 from rfl, R11, HashAd.ext_ins _ _ hlt, hv, hd]
    omega
  have hcond : ConditionHolds .GT (AddWithCarry64 (R 4#5) (~~~((0x001#12 : BitVec 12).zeroExtend 64)) true).2 =
      decide (2 ≤ j) := by
    rw [cond_gt, R4, toInt_small _ (by first | decide | (simp only [BitVec.toNat_ofNat]; omega)),
      toInt_small _ (by first | decide | (simp only [BitVec.toNat_ofNat]; omega))]
    simp only [BitVec.toNat_ofNat, decide_eq_decide]
    rw [Nat.mod_eq_of_lt (by omega)]
    show ((1 : Nat) : Int) < (j : Int) ↔ 2 ≤ j
    omega
  have R4' : R 4#5 - (0x001#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (j - 1) := by
    rw [R4]; apply BitVec.eq_of_toNat_eq; simp; omega
  have hvo : ∀ x y : BitVec 128, ∀ i, i ≠ 20#5 → upd (upd v 20#5 x) 20#5 y i = v i := by
    intro x y i hi; simp [upd, hi]
  have hRo : ∀ i, i ≠ 3#5 → i ≠ 4#5 → i ≠ 11#5 → upd R 4#5 (R 4#5 - (0x001#12 : BitVec 12).zeroExtend 64) i = r i := by
    intro i a b c; rw [upd_ne _ _ b]; exact Rk i a b c
  rw [hcond]
  by_cases hj2 : 2 ≤ j
  · rw [if_pos (by simpa using hj2), brT 0xe00 0xdf0 _ (by decide)]
    refine Reach.done ⟨_, _, _, by rw [if_pos hj2], hRo, by rw [upd_ne _ _ (by decide), R3], by rw [upd_same, R4'],
      hv', hvo _ _⟩
  · rw [if_neg (by simpa using hj2), At4]
    refine Reach.done ⟨_, _, _, by rw [if_neg hj2], hRo, by rw [upd_ne _ _ (by decide), R3], by rw [upd_same, R4'],
      hv', hvo _ _⟩

/-- The byte loop from byte `k` (`x4 = k + 1`) down to byte `0`. -/
theorem bloop (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State}
    (hrun : s0.status = .Running) {m : Memory} (hC : (P pl ex).CodeLoaded m) (q : BitVec 64)
    (w : List (BitVec 8)) (hw : w.length < 16) (hq : Readable m q w) (sp : BitVec 64) :
    ∀ (k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128),
      k + 1 ≤ w.length → r 4#5 = BitVec.ofNat 64 (k + 1) → r 3#5 = q + BitVec.ofNat 64 (k + 1) →
      (v 20#5).toNat = leBytesToNum (w.drop (k + 1)) →
      Reach cpu (P pl ex) (mkS s0 (At pl 0xdf0) r sp ps m v) (BDone pl s0 sp m w r v) := by
  intro k
  induction k with
  | zero =>
    intro r ps v hk h4 h3 hv
    refine Reach.mono (biter hcpu hP hrun hC q w hw hq 1 r sp ps v (by omega) hk h4 h3 hv) ?_
    rintro _ ⟨r', ps', v', rfl, hr, -, -, hvv, hvo⟩
    exact ⟨r', ps', v', rfl, hr, by simpa using hvv, hvo⟩
  | succ k ih =>
    intro r ps v hk h4 h3 hv
    refine Reach.trans (biter hcpu hP hrun hC q w hw hq (k + 2) r sp ps v (by omega) hk h4 h3 hv) ?_
    rintro _ ⟨r', ps', v', rfl, hr, h3', h4', hvv, hvo⟩
    rw [if_pos (by omega)]
    refine Reach.mono (ih r' ps' v' (by omega) (by simpa using h4') (by simpa using h3')
      (by simpa using hvv)) ?_
    rintro _ ⟨r'', ps'', v'', rfl, hr', hvv', hvo'⟩
    refine ⟨r'', ps'', v'', rfl, ?_, hvv', ?_⟩
    · intro i a b c; rw [hr' i a b c, hr i a b c]
    · intro i hi; rw [hvo' i hi, hvo i hi]

end run

/-! ## The last partial block (`0xde8–0xe7c`) and the loop -/

/-- One whole block of the extra ciphertext. -/
theorem acc_step (r A A' : Nat) (ex : List (BitVec 8)) (t : Nat) (hl : t + 16 ≤ ex.length)
    (hA' : A' % p1305 = r * (A + leBytesToNum ((ex.drop t).take 16) + 2 ^ 128) % p1305) :
    accumulate r A' (ex.drop (t + 16) ++ pad16 (ex.drop (t + 16))) % p1305 =
      accumulate r A (ex.drop t ++ pad16 (ex.drop t)) % p1305 := by
  have hsplit : ex.drop t = (ex.drop t).take 16 ++ ex.drop (t + 16) := by
    have := List.take_append_drop 16 (ex.drop t)
    rw [List.drop_drop] at this
    exact this.symm
  have hl16 : ((ex.drop t).take 16).length = 16 := by
    simp only [List.length_take, List.length_drop]; omega
  have hpad : pad16 (ex.drop t) = pad16 (ex.drop (t + 16)) :=
    pad16_congr _ _ (by simp only [List.length_drop]; omega)
  symm
  rw [hpad]
  conv_lhs => rw [hsplit]
  rw [List.append_assoc, accumulate_block_append r A _ (ex.drop (t + 16) ++ pad16 (ex.drop (t + 16))) hl16,
    leBytesToNum_append_one16 _ hl16]
  refine accumulate_mod_congr _ _ _ _ ?_
  rw [hA', Nat.mod_mod, Nat.add_assoc]

section main
variable {c : Ctx}

theorem accR_eq {r r' : BitVec 5 → BitVec 64} (h8 : r' 8#5 = r 8#5) (h9 : r' 9#5 = r 9#5)
    (h10 : r' 10#5 = r 10#5) : accR r' = accR r := by
  unfold accR; rw [h8, h9, h10]

/-- The partial block: `0 < |ex| - t < 16` bytes left. -/
theorem htail (hc : Hyp c) (hf : KFin c) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {m : Memory} (b : Base c s0 r sp v m) (t : Nat)
    (ht0 : 0 < c.g.ex.length - t) (ht16 : c.g.ex.length - t < 16)
    (h3 : r 3#5 = c.g.exPtr + BitVec.ofNat 64 t) (h4 : r 4#5 = BitVec.ofNat 64 (c.g.ex.length - t))
    (h10 : (r 10#5).toNat ≤ 4)
    (hacc : accumulate c.rN (accR r) (c.g.ex.drop t ++ pad16 (c.g.ex.drop t)) % p1305 = tgt c) :
    Reach c.cpu c.p (mkS s0 (At c.env.pl 0xde8) r sp ps m v) c.Q := by
  obtain ⟨hEnv, -, -, -, -, -⟩ := hc.entry
  have hP := placeable hEnv
  have hcpu : CpuHas bits c.cpu := cpuHas_of_env hEnv
  have hrd := HashAd.readable_drop (ex_readable b.mem) t
  have hwl : (c.g.ex.drop t).length = c.g.ex.length - t := by simp
  have hb := ex_bound c hc
  refine go hcpu hP b.run b.cl (by omega) _ (by decide) (ex_veor 20#5 20#5 20#5) ?_
  rw [At4]
  refine go hcpu hP b.run b.cl (by omega) _ (by decide) (ex_add_reg 3#5 3#5 4#5 (by decide) (by decide)
    (by decide)) ?_
  rw [At4]
  refine Reach.trans (bloop hcpu hP b.run b.cl _ (c.g.ex.drop t) (by omega) hrd sp
    (c.g.ex.length - t - 1) _ ps _ (by omega) ?_ ?_ ?_) ?_
  · simp only [upd_ne _ _ (show (4#5 : BitVec 5) ≠ 3#5 by decide), h4]
    congr 1; omega
  · simp only [upd_same, h3, h4, add_add_ofNat]
    congr 2; omega
  · simp only [upd_same, BitVec.xor_self, BitVec.toNat_zero]
    rw [show c.g.ex.length - t - 1 + 1 = (c.g.ex.drop t).length by omega, List.drop_length]; rfl
  rintro _ ⟨r', ps', v', rfl, hr, hvv, hvo⟩
  have kr : KeepH r r' := by
    intro i a b' _
    by_cases i11 : i = 11#5
    · subst i11; simp at *
    · rw [hr i a b' i11]; simp [upd, a]
  have b1 : Base c s0 r' sp v' m := base_v (base_r b kr) (fun i hi => by rw [hvo i hi]; simp [upd, hi])
  have e8 : r' 8#5 = r 8#5 := hr 8#5 (by decide) (by decide) (by decide)
  have e9 : r' 9#5 = r 9#5 := hr 9#5 (by decide) (by decide) (by decide)
  have e10' : r' 10#5 = r 10#5 := hr 10#5 (by decide) (by decide) (by decide)
  refine Reach.trans (polyBlk hcpu hP b.run b.cl 0xe04 20#5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) r' sp ps' v'
    (by rw [e10']; exact h10) b1.x15 b1.k16 b1.k17) ?_
  rintro _ ⟨r'', ps'', rfl, hk, b10, H, hH⟩
  refine fin_of hf (base_r b1 (keepH_of_814 hk)) b10 ?_
  rw [HashAd.modstep (accR r') (accR r') ((v' 20#5).toNat + 2 ^ 128) (keyR r') (accR r'') H rfl
    (by rw [hH, Nat.add_assoc]), b1.key, hvv, accR_eq e8 e9 e10', ← hacc,
    accumulate_pad16_tail' _ _ _ (by omega) (by omega), Nat.mod_mod, Nat.add_assoc]

theorem acc_nil (c : Ctx) (r : BitVec 5 → BitVec 64) (t : Nat) (ht : c.g.ex.length - t = 0)
    (hacc : accumulate c.rN (accR r) (c.g.ex.drop t ++ pad16 (c.g.ex.drop t)) % p1305 = tgt c) :
    accR r % p1305 = tgt c := by
  rw [List.drop_eq_nil_of_le (by omega), pad16_nil, List.append_nil, accumulate_nil] at hacc
  exact hacc

theorem ofNat_eq_zero_iff (x : Nat) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; rw [h]

/-- The loop at `0xd54`, `n = |ex| - t` bytes left. -/
theorem hloop (hc : Hyp c) (hf : KFin c) {s0 : State} {sp : BitVec 64} {m : Memory} :
    ∀ (n t : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128),
      n = c.g.ex.length - t → Base c s0 r sp v m → t ≤ c.g.ex.length →
      r 3#5 = c.g.exPtr + BitVec.ofNat 64 t → r 4#5 = BitVec.ofNat 64 (c.g.ex.length - t) →
      (r 10#5).toNat ≤ 4 →
      accumulate c.rN (accR r) (c.g.ex.drop t ++ pad16 (c.g.ex.drop t)) % p1305 = tgt c →
      Reach c.cpu c.p (mkS s0 (At c.env.pl 0xd54) r sp ps m v) c.Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t r ps v hn b htl h3 h4 h10 hacc
  obtain ⟨hEnv, -, -, -, -, -⟩ := hc.entry
  have hP := placeable hEnv
  have hcpu : CpuHas bits c.cpu := cpuHas_of_env hEnv
  have hb := ex_bound c hc
  have hrd := ex_readable b.mem
  refine go hcpu hP b.run b.cl (by omega) _ (by decide) (ex_cmp_imm 4#5 (by decide) 0x010#12) ?_
  rw [At4]
  refine go hcpu hP b.run b.cl (by omega) _ (by decide) (ex_bcond .LT 0x8c#64) ?_
  have hcd : ConditionHolds .LT (AddWithCarry64 (r 4#5) (~~~((0x010#12 : BitVec 12).zeroExtend 64)) true).2 =
      decide (c.g.ex.length - t < 16) := by
    rw [cond_lt, h4, toInt_small _ (by first | decide | (simp only [BitVec.toNat_ofNat]; omega)),
      toInt_small _ (by first | decide | (simp only [BitVec.toNat_ofNat]; omega)), decide_eq_decide]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    show ((c.g.ex.length - t : Nat) : Int) < ((16 : Nat) : Int) ↔ _
    omega
  rw [hcd]
  by_cases hlt : c.g.ex.length - t < 16
  · -- the last partial block (or none)
    rw [if_pos (by simpa using hlt), brT 0xd58 0xde4 _ (by decide)]
    refine go hcpu hP b.run b.cl (by omega) _ (by decide) (ex_cbz 4#5 (by decide) 0x9c#64) ?_
    rw [h4]
    by_cases h0 : c.g.ex.length - t = 0
    · rw [if_pos ((ofNat_eq_zero_iff _ (by omega)).2 h0), brT 0xde4 0xe80 _ (by decide)]
      exact fin_of hf b h10 (acc_nil c r t h0 hacc)
    · rw [if_neg (fun h => h0 ((ofNat_eq_zero_iff _ (by omega)).1 h)), At4]
      exact htail hc hf b t (by omega) hlt h3 h4 h10 hacc
  · -- a whole block
    rw [if_neg (by simpa using hlt), At4]
    have hc16 : m.canRead (r 3#5) 16 = true := by rw [h3]; exact canRead_slice hrd t 16 (by omega)
    refine go hcpu hP b.run b.cl (by omega) _ (by decide)
      (ex_ld1_1_post 0#2 3#5 20#5 (by decide) hc16) ?_
    rw [At4]
    have hval : (m.read128 (r 3#5)).toNat = leBytesToNum ((c.g.ex.drop t).take 16) := by
      rw [h3]; exact read128_val hrd t (by omega)
    have kr : KeepH r (upd r 3#5 (r 3#5 + 16#64)) := keepH_upd (fun _ _ _ _ => rfl) (Or.inl rfl) _
    have b1 : Base c s0 (upd r 3#5 (r 3#5 + 16#64)) sp (upd v 20#5 (m.read128 (r 3#5))) m :=
      base_v (base_r b kr) (fun i hi => by simp [upd, hi])
    refine Reach.trans (polyBlk hcpu hP b.run b.cl 0xd60 20#5 (Or.inl ⟨rfl, rfl⟩) _ sp _ _
      (by simpa using h10) b1.x15 b1.k16 b1.k17) ?_
    rintro _ ⟨r', ps', rfl, hk, b10, H, hH⟩
    have b2 := base_r b1 (keepH_of_814 hk)
    refine go hcpu hP b.run b.cl (by omega) _ (by decide)
      (ex_sub_imm 4#5 4#5 (by decide) (by decide) 0x010#12) ?_
    rw [At4]
    refine go hcpu hP b.run b.cl (by omega) _ (by decide) (ex_b 0xffffffffffffff74#64) ?_
    rw [brT 0xde0 0xd54 _ (by decide)]
    have o3 : r' 3#5 = r 3#5 + 16#64 := by rw [hk 3#5 (by decide)]; simp
    have o4 : r' 4#5 = r 4#5 := by rw [hk 4#5 (by decide)]; simp
    refine ih (c.g.ex.length - (t + 16)) (by omega) (t + 16) _ ps' _ rfl
      (base_r b2 (keepH_upd (fun _ _ _ _ => rfl) (Or.inr (Or.inl rfl)) _)) (by omega) ?_ ?_ ?_ ?_
    · simp only [upd_ne _ _ (show (3#5 : BitVec 5) ≠ 4#5 by decide)]
      rw [o3, h3, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
    · simp only [upd_same]; rw [o4, h4]
      apply BitVec.eq_of_toNat_eq; simp; omega
    · simpa using b10
    · have e : accR (upd r' 4#5 (r' 4#5 - BitVec.zeroExtend 64 0x010#12)) = accR r' := by
        unfold accR; simp
      have kR : keyR (upd r 3#5 (r 3#5 + 16#64)) = c.rN := b1.key
      have aR : accR (upd r 3#5 (r 3#5 + 16#64)) = accR r := by unfold accR; simp
      rw [e, ← hacc]
      refine acc_step c.rN (accR r) (accR r') c.g.ex t (by omega) ?_
      rw [HashAd.modstep (accR (upd r 3#5 (r 3#5 + 16#64))) (accR r) _ _ (accR r') H (by rw [aR])
        (by rw [hH, Nat.add_assoc]), kR, upd_same, hval, Nat.add_assoc]

theorem hx_ok (c : Ctx) (hc : Hyp c) (hf : KFin c) : KHx c := by
  intro t s hs
  obtain ⟨hEnv, -, -, -, -, -⟩ := hc.entry
  have hP := placeable hEnv
  have hcpu : CpuHas bits c.cpu := cpuHas_of_env hEnv
  have hb := ex_bound c hc
  have b : Base c s s.regs.regs s.sp s.vregs.regs s.mem :=
    ⟨hs.fix.run, hs.fix.cl, hs.fix.sp, hs.fix.x5, hs.fix.x15, hs.fix.cs, hs.fix.v31, hs.key, hs.k16,
      hs.k17, hs.v27, hs.mem⟩
  have ht := hs.t_le
  rw [← mkS_self s, hs.pc, pcAt_eq]
  refine go hcpu hP b.run b.cl (by omega) _ (by decide) (ex_cbz 4#5 (by decide) 0x130#64) ?_
  rw [hs.x4]
  by_cases h0 : c.g.ex.length - t = 0
  · rw [if_pos ((ofNat_eq_zero_iff _ (by omega)).2 h0), brT 0xd50 0xe80 _ (by decide)]
    exact fin_of hf b hs.a10 (acc_nil c _ t h0 hs.acc)
  · rw [if_neg (fun h => h0 ((ofNat_eq_zero_iff _ (by omega)).1 h)), At4]
    exact hloop hc hf _ t _ _ _ rfl b ht hs.x3 hs.x4 hs.a10 hs.acc

end main

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainRound
/-! # The seal main loop's double round on five blocks (offsets 0x480–0x5a4 and 0x61c–0x740)

The column half `MainV1` and the diagonal half `MainV2` (a Poly1305 block runs between them, on
general registers only): the four vertical blocks get `vdbl`, the horizontal fifth block `dblH`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.ML

open Arm64 AeadNoLeaksK9Kern ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem mainRound (s t : State) (h26 : s.vregs.regs 26#5 = rol8C)
    (ht : t.vregs = (runI iMainV1 s).vregs) :
    vlist (runI iMainV2 t) = vdbl (vlist s) ∧ hrow (runI iMainV2 t) = dblH (hrow s) := by
  have tv : ∀ k, t.vregs.regs k = (runI iMainV1 s).vregs.regs k := fun k => by rw [ht]
  have a26 : (runI iMainV1P1 s).vregs.regs 26#5 = s.vregs.regs 26#5 := MainV1Seg.P1.v_keep s _ (by decide)
  have b26 : (runI iMainV2P1 t).vregs.regs 26#5 = t.vregs.regs 26#5 := MainV2Seg.P1.v_keep t _ (by decide)
  have a2 : ∀ k, k ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) →
      (runI iMainV1P2 (runI iMainV1P1 s)).vregs.regs k = (runI iMainV1P1 s).vregs.regs k :=
    fun k hk => MainV1Seg.P2.v_keep _ k hk
  have b2 : ∀ k, k ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) →
      (runI iMainV2P2 (runI iMainV2P1 t)).vregs.regs k = (runI iMainV2P1 t).vregs.regs k :=
    fun k hk => MainV2Seg.P2.v_keep _ k hk
  have t26 : t.vregs.regs 26#5 = rol8C := by
    rw [tv, MainV1Seg.runI_parts, a2 _ (by decide), a26, h26]
  simp only [vlist, hrow, MainV2Seg.runI_parts, MainV2Seg.P2.out_v9, MainV2Seg.P2.out_v14, MainV2Seg.P2.out_v19,
    b2 0#5 (by decide), b2 1#5 (by decide), b2 2#5 (by decide), b2 3#5 (by decide), b2 4#5 (by decide),
    b2 5#5 (by decide), b2 6#5 (by decide), b2 7#5 (by decide), b2 8#5 (by decide),
    b2 10#5 (by decide), b2 11#5 (by decide), b2 12#5 (by decide), b2 13#5 (by decide),
    b2 15#5 (by decide), b2 16#5 (by decide), b2 17#5 (by decide), b2 18#5 (by decide),
    MainV2Seg.P1.out_v0, MainV2Seg.P1.out_v1, MainV2Seg.P1.out_v2, MainV2Seg.P1.out_v3, MainV2Seg.P1.out_v4,
    MainV2Seg.P1.out_v5, MainV2Seg.P1.out_v6, MainV2Seg.P1.out_v7, MainV2Seg.P1.out_v8, MainV2Seg.P1.out_v9,
    MainV2Seg.P1.out_v10, MainV2Seg.P1.out_v11, MainV2Seg.P1.out_v12, MainV2Seg.P1.out_v13, MainV2Seg.P1.out_v14,
    MainV2Seg.P1.out_v15, MainV2Seg.P1.out_v16, MainV2Seg.P1.out_v17, MainV2Seg.P1.out_v18, MainV2Seg.P1.out_v19,
    t26, tv, MainV1Seg.runI_parts, MainV1Seg.P2.out_v9, MainV1Seg.P2.out_v14, MainV1Seg.P2.out_v19,
    a2 0#5 (by decide), a2 1#5 (by decide), a2 2#5 (by decide), a2 3#5 (by decide), a2 4#5 (by decide),
    a2 5#5 (by decide), a2 6#5 (by decide), a2 7#5 (by decide), a2 8#5 (by decide),
    a2 10#5 (by decide), a2 11#5 (by decide), a2 12#5 (by decide), a2 13#5 (by decide),
    a2 15#5 (by decide), a2 16#5 (by decide), a2 17#5 (by decide), a2 18#5 (by decide),
    MainV1Seg.P1.out_v0, MainV1Seg.P1.out_v1, MainV1Seg.P1.out_v2, MainV1Seg.P1.out_v3, MainV1Seg.P1.out_v4,
    MainV1Seg.P1.out_v5, MainV1Seg.P1.out_v6, MainV1Seg.P1.out_v7, MainV1Seg.P1.out_v8, MainV1Seg.P1.out_v9,
    MainV1Seg.P1.out_v10, MainV1Seg.P1.out_v11, MainV1Seg.P1.out_v12, MainV1Seg.P1.out_v13, MainV1Seg.P1.out_v14,
    MainV1Seg.P1.out_v15, MainV1Seg.P1.out_v16, MainV1Seg.P1.out_v17, MainV1Seg.P1.out_v18, MainV1Seg.P1.out_v19,
    h26]
  simp only [vdbl, qr4, dblH, qrH, List.getElem!_cons_succ, List.getElem!_cons_zero]
  all_goals first | trivial | rfl | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨trivial, trivial⟩ | exact ⟨rfl, rfl⟩

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainInvs
/-! # Seal main loop: the states inside one pass

`Core c k s`: what holds throughout a pass from `0x434` (the registers and memory of `MainInv` that
the pass keeps). `RInv`: the rounds loop head `0x480` after `d` double rounds and `h` Poly1305 blocks
of the pass; `x6 = e6` (signed), `x7 = e7`; `RAr`: the loop-count arithmetic. `XInv`: the loop exit
`0x7c8`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.ML

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem core_keep {c : Ctx} {k : Nat} {s s' : State} (h : Core c k s) (hrun : s'.status = .Running)
    (hcl : c.p.CodeLoaded s'.mem) (hsp : s'.sp = s.sp) (hx : ∀ i, KX i → s'.regs.regs i = s.regs.regs i)
    (hv : ∀ i : BitVec 5, 24 ≤ i.toNat → s'.vregs.regs i = s.vregs.regs i) (hm : s'.mem = s.mem) :
    Core c k s' := by
  have F := h.fix
  refine ⟨⟨hrun, hcl, by rw [hsp]; exact F.sp, by rw [hx _ (by unfold KX; decide)]; exact F.x5,
    by rw [hx _ (by unfold KX; decide)]; exact F.x15,
    fun j h1 h2 => by rw [hx _ (by unfold KX; omega)]; exact F.cs j h1 h2,
    by rw [hv _ (by decide)]; exact F.v31⟩,
    by rw [hx _ (by unfold KX; decide)]; exact h.x0, by rw [hx _ (by unfold KX; decide)]; exact h.x1,
    by rw [hx _ (by unfold KX; decide)]; exact h.x2,
    by rw [hv _ (by decide)]; exact h.v24, by rw [hv _ (by decide)]; exact h.v25,
    by rw [hv _ (by decide)]; exact h.v26, by rw [hv _ (by decide)]; exact h.v27,
    by rw [hv _ (by decide)]; exact h.v28, by rw [hv _ (by decide)]; exact h.v29,
    by rw [hv _ (by decide)]; exact h.v30, by rw [hm]; exact h.mem⟩

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainBlk
/-! # Seal main loop: one Poly1305 block of the written ciphertext

`ldp x11, x12, [x3], #16; adds x8, x8, x11; adcs x9, x9, x12; adc x10, x10, x15` (segments
`MainPA` at `0x5a4`, `MainPB` at `0x748`), then `poly_mul` (at `0x5b4`, `0x758`). The block is read
back from the output buffer, where the first `k` ciphertext bytes are written. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The bytes of the output buffer after `k` ciphertext bytes are written. -/
theorem out_readable {c : Ctx} {m : Memory} {k : Nat} (hm : m ⊨ c.memK k) :
    Readable m c.g.io.out (c.ct.take k ++ c.g.io.o.drop k) := by
  unfold Ctx.memK ioMid at hm
  cases hmode : c.g.io.mode with
  | overlap => rw [hmode] at hm; exact (sat_pure_sep.mp hm).1.elim
  | inPlace => rw [hmode] at hm; exact readable_of_rw hm
  | separate ro =>
    rw [hmode] at hm
    dsimp only at hm
    exact readable_of_rw (Satisfies.of_eq hm (by ac_rfl) :
      m ⊨ (c.g.io.out ↦ₛ (c.ct.take k ++ c.g.io.o.drop k)) ∗
        (bytesIn ro c.g.io.inp c.g.io.x ∗ (argPost c.g.adAt c.adPtr c.g.ad ∗ c.rest)))

theorem out_len {c : Ctx} (hc : Hyp c) {k : Nat} (hk : k ≤ c.n) :
    (c.ct.take k ++ c.g.io.o.drop k).length = c.g.io.o.length := by
  have := TB.n_le_o hc
  simp [TB.ct_length]; omega

theorem out_blk (c : Ctx) {k p : Nat} (hp : p + 16 ≤ k) (hk : k ≤ c.n) :
    ((c.ct.take k ++ c.g.io.o.drop k).drop p).take 16 = (c.ct.drop p).take 16 := by
  have hl : (c.ct.take k).length = k := by simp [TB.ct_length]; omega
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [TB.ct_length]; omega),
    List.drop_take, List.take_take]
  congr 1; omega

theorem block_val {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat +
        2 ^ 64 * (m.read64 (a + BitVec.ofNat 64 off + 8#64)).toNat =
      leBytesToNum ((bs.drop off).take 16) := by
  have e8 : a + BitVec.ofNat 64 off + 8#64 = a + BitVec.ofNat 64 (off + 8) := add_add_ofNat a off 8
  rw [e8, TB.toNat_leBytes8, TB.toNat_leBytes8, TB.leBytes_read64 h off (by omega),
    TB.leBytes_read64 h (off + 8) (by omega)]
  have e : (bs.drop off).take 16 = (bs.drop off).take 8 ++ (bs.drop (off + 8)).take 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop, Nat.add_comm]
  rw [e, AeadNoLeaksK9S.leBytesToNum_append]
  simp only [List.length_take, List.length_drop]
  rw [show min 8 (bs.length - off) = 8 by omega]
  norm_num

theorem notin_KP {i : BitVec 5} (h : KP i) (h3 : i ≠ 3#5) :
    i ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) := by
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  unfold KP at h
  rcases hm with hm | hm | hm | hm | hm | hm <;> subst hm <;> simp at h h3

theorem KX_KP {i : BitVec 5} (h : KX i) : KP i ∧ i ≠ 3#5 := by
  unfold KX at h; unfold KP
  refine ⟨by omega, fun e => by subst e; simp at h⟩

/-- One block: the segment `is` at offset `F` (`ldp` and `poly_add`), `poly_mul` at `F + 16`. -/
theorem blockM (c : Ctx) (hc : Hyp c) {is : List Instr} {F : Nat} (S : Slice (F + 16) polyMulWords)
    (hF : (F + 16) % 4 = 0) (hlen : F + 16 + 4 * polyMulWords.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F + 16 ∨ F + 16 + 4 * polyMulWords.length ≤ r.off)) = true)
    {k p : Nat} (t : State) {Q : State → Prop} (hM : Mid c k p t) (hp : p + 16 ≤ k) (hkn : k ≤ c.n) (hp16 : p % 16 = 0)
    (hpc : t.pc = c.env.pl.base + BitVec.ofNat 64 F)
    (hreach : t.status = .Running → c.p.CodeLoaded t.mem → t.pc = c.env.pl.base + BitVec.ofNat 64 F →
      t.spAligned = true → Rd t.mem (baseVal t (some 3#5)) 16 →
      ((runI is t).status = .Running →
        (runI is t).pc = c.env.pl.base + BitVec.ofNat 64 (F + 16) →
        c.p.CodeLoaded (runI is t).mem → (runI is t).sp = t.sp → Mono t.mem (runI is t).mem →
        Reach c.cpu c.p (runI is t) Q) → Reach c.cpu c.p t Q)
    (e3 : (runI is t).regs.regs 3#5 = t.regs.regs 3#5 + 0x0000000000000010#64)
    (e8 : (runI is t).regs.regs 8#5 = adcV (t.regs.regs 8#5) (t.mem.read64 (t.regs.regs 3#5)) false)
    (e9 : (runI is t).regs.regs 9#5 = adcV (t.regs.regs 9#5) (t.mem.read64 (t.regs.regs 3#5 + 8#64))
      (adcC (t.regs.regs 8#5) (t.mem.read64 (t.regs.regs 3#5)) false))
    (e10 : (runI is t).regs.regs 10#5 = adcV (t.regs.regs 10#5) (t.regs.regs 15#5)
      (adcC (t.regs.regs 9#5) (t.mem.read64 (t.regs.regs 3#5 + 8#64))
        (adcC (t.regs.regs 8#5) (t.mem.read64 (t.regs.regs 3#5)) false)))
    (xk : ∀ i, i ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) →
      (runI is t).regs.regs i = t.regs.regs i)
    (vk : ∀ i, (runI is t).vregs.regs i = t.vregs.regs i) (mk : (runI is t).mem = t.mem)
    (K : ∀ t' : State, Mid c k (p + 16) t' →
      t'.pc = c.env.pl.base + BitVec.ofNat 64 (F + 16) + 104#64 → t'.vregs = t.vregs →
      (∀ i : BitVec 5, KP i → i ≠ 3#5 → t'.regs.regs i = t.regs.regs i) → Reach c.cpu c.p t' Q) :
    Reach c.cpu c.p t Q := by
  have C := hM.core
  have F0 := C.fix
  have hR := out_readable C.mem
  have hL := out_len hc hkn
  have hno := TB.n_le_o hc
  refine hreach F0.run F0.cl hpc (TB.al hc F0.sp) ?_ ?_
  · simp only [baseVal]; rw [hM.x3]; exact TB.rd_of hR p 16 (by rw [hL]; omega)
  intro hrun1 hpc1 hcl1 hsp1 _
  refine TB.pm_step (TB.hP hc) S hF hlen hrel _ hrun1 hcl1 hpc1 fun r' ps' ho => ?_
  have hv : (t.mem.read64 (t.regs.regs 3#5)).toNat + 2 ^ 64 * (t.mem.read64 (t.regs.regs 3#5 + 8#64)).toNat =
      leBytesToNum ((c.ct.drop p).take 16) := by
    rw [hM.x3, block_val hR p (by rw [hL]; omega), out_blk c hp hkn]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM.acc
  obtain ⟨a10, acc, o16, o17⟩ := TB.poly_blk c (msg := c.ct.take p) (blk := (c.ct.drop p).take 16)
    (by rw [List.length_take, TB.ct_length, Nat.min_eq_left (by omega)]; exact hp16)
    (by rw [List.length_take, List.length_drop, TB.ct_length]; omega) h1 h2 h3 h4 h5 h6 e8 e9 e10
    (xk _ (by decide)) (xk _ (by decide)) hv ho
  have keep : ∀ i : BitVec 5, KP i → i ≠ 3#5 → r' i = t.regs.regs i := fun i hi h3 => by
    rw [ho.2.2.2 i hi, xk i (notin_KP hi h3)]
  refine K _ ⟨core_keep C hrun1 hcl1 hsp1 (fun i hi => keep i (KX_KP hi).1 (KX_KP hi).2) (fun i _ => vk i) mk, ?_, ?_⟩
    (by show (runI is t).pc + 104#64 = _; rw [hpc1]) (VRegFile.ext (funext vk)) keep
  · show r' 3#5 = _
    rw [ho.2.2.2 3#5 (by decide), e3, hM.x3, show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      add_add_ofNat]
  · have o15 : r' 15#5 = t.regs.regs 15#5 := keep _ (by unfold KP; decide) (by decide)
    refine ⟨?_, ?_, by show (r' 16#5).toNat < _; rw [o16]; exact h3, by show (r' 17#5).toNat < _; rw [o17]; exact h4,
      a10, by show r' 15#5 = _; rw [o15]; exact h6⟩
    · show accR r' % p1305 = _
      rw [acc, List.take_add]
    · show keyR r' = _
      unfold keyR; rw [o16, o17]; exact h2

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainLoop
/-! # Seal main loop: the rounds loop (`0x480–0x7c4`)

One pass of `0x480–0x744`: the column half (`MainV1`), a Poly1305 block (`MainPA`, `poly_mul`), the
diagonal half (`MainV2`), `subs x6, x6, #1; b.ge 0x480` (signed); on fall-through one more block
(`MainPB`, `poly_mul`) and `subs x7, x7, #1; b.gt 0x480`. By induction on the remaining double rounds
`Bod e6 e7`, the loop reaches `0x7c8` with ten double rounds done and the pass's `H` blocks hashed. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sBrGE : Slice 14084 [0x54ffe9ea#32] := by unfold Slice; decide +kernel
theorem sBrGT : Slice 14212 [0x54ffe5ec#32] := by unfold Slice; decide +kernel
theorem sPMa : Slice (13668 + 16) polyMulWords := by unfold Slice polyMulWords; decide +kernel
theorem sPMb : Slice (14088 + 16) polyMulWords := by unfold Slice polyMulWords; decide +kernel

theorem fBrGE {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 14084) = some (.bCond .GE 0xfffffffffffffd3c#64) :=
  fetch1 hP sBrGE (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem fBrGT {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 14212) = some (.bCond .GT 0xfffffffffffffcbc#64) :=
  fetch1 hP sBrGT (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem blkA (c : Ctx) (hc : Hyp c) {k p : Nat} (t : State) {Q : State → Prop} (hM : Mid c k p t)
    (hp : p + 16 ≤ k) (hkn : k ≤ c.n) (hp16 : p % 16 = 0)
    (hpc : t.pc = c.env.pl.base + BitVec.ofNat 64 13668)
    (K : ∀ t' : State, Mid c k (p + 16) t' →
      t'.pc = c.env.pl.base + BitVec.ofNat 64 (13668 + 16) + 104#64 → t'.vregs = t.vregs →
      (∀ i : BitVec 5, KP i → i ≠ 3#5 → t'.regs.regs i = t.regs.regs i) → Reach c.cpu c.p t' Q) :
    Reach c.cpu c.p t Q :=
  blockM c hc sPMa (by decide) (by decide) (by decide +kernel) t hM hp hkn hp16 hpc
    (fun hrun hcl hpc' hal hA h => reachMainPA (TB.hP hc) t Q hrun hcl hpc' hal hA h (TB.hcpu hc))
    (MainPASeg.out_x3 t) (MainPASeg.out_x8 t) (MainPASeg.out_x9 t) (MainPASeg.out_x10 t) (MainPASeg.x_keep t)
    (fun i => MainPASeg.v_keep t i (by simp)) (MainPASeg.out_mem t) K

theorem blkB (c : Ctx) (hc : Hyp c) {k p : Nat} (t : State) {Q : State → Prop} (hM : Mid c k p t)
    (hp : p + 16 ≤ k) (hkn : k ≤ c.n) (hp16 : p % 16 = 0)
    (hpc : t.pc = c.env.pl.base + BitVec.ofNat 64 14088)
    (K : ∀ t' : State, Mid c k (p + 16) t' →
      t'.pc = c.env.pl.base + BitVec.ofNat 64 (14088 + 16) + 104#64 → t'.vregs = t.vregs →
      (∀ i : BitVec 5, KP i → i ≠ 3#5 → t'.regs.regs i = t.regs.regs i) → Reach c.cpu c.p t' Q) :
    Reach c.cpu c.p t Q :=
  blockM c hc sPMb (by decide) (by decide) (by decide +kernel) t hM hp hkn hp16 hpc
    (fun hrun hcl hpc' hal hA h => reachMainPB (TB.hP hc) t Q hrun hcl hpc' hal hA h (TB.hcpu hc))
    (MainPBSeg.out_x3 t) (MainPBSeg.out_x8 t) (MainPBSeg.out_x9 t) (MainPBSeg.out_x10 t) (MainPBSeg.x_keep t)
    (fun i => MainPBSeg.v_keep t i (by simp)) (MainPBSeg.out_mem t) K

theorem hi_notin (i : BitVec 5) (h : 21 ≤ i.toNat) :
    i ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5,
      18#5, 19#5, 20#5] : List (BitVec 5)) := by
  have : ∀ j : BitVec 5, 21 ≤ j.toNat → j ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5,
      12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5)) := by decide
  exact this i h

theorem notin3 (i : BitVec 5) (h : 21 ≤ i.toNat) : i ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) := by
  have : ∀ j : BitVec 5, 21 ≤ j.toNat → j ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) := by decide
  exact this i h

theorem v1_x (s : State) (i : BitVec 5) : (runI iMainV1 s).regs.regs i = s.regs.regs i := by
  rw [MainV1Seg.runI_parts, MainV1Seg.P2.x_keep _ _ (by simp), MainV1Seg.P1.x_keep _ _ (by simp)]
theorem v1_v (s : State) (i : BitVec 5) (h : 21 ≤ i.toNat) :
    (runI iMainV1 s).vregs.regs i = s.vregs.regs i := by
  rw [MainV1Seg.runI_parts, MainV1Seg.P2.v_keep _ _ (notin3 i h), MainV1Seg.P1.v_keep _ _ (hi_notin i h)]
theorem v1_m (s : State) : (runI iMainV1 s).mem = s.mem := by
  rw [MainV1Seg.runI_parts, MainV1Seg.P2.out_mem, MainV1Seg.P1.out_mem]
theorem v2_x (s : State) (i : BitVec 5) : (runI iMainV2 s).regs.regs i = s.regs.regs i := by
  rw [MainV2Seg.runI_parts, MainV2Seg.P2.x_keep _ _ (by simp), MainV2Seg.P1.x_keep _ _ (by simp)]
theorem v2_v (s : State) (i : BitVec 5) (h : 21 ≤ i.toNat) :
    (runI iMainV2 s).vregs.regs i = s.vregs.regs i := by
  rw [MainV2Seg.runI_parts, MainV2Seg.P2.v_keep _ _ (notin3 i h), MainV2Seg.P1.v_keep _ _ (hi_notin i h)]
theorem v2_m (s : State) : (runI iMainV2 s).mem = s.mem := by
  rw [MainV2Seg.runI_parts, MainV2Seg.P2.out_mem, MainV2Seg.P1.out_mem]

theorem KX_ne {i : BitVec 5} (h : KX i) (j : BitVec 5) (hj : 2 < j.toNat ∧ j.toNat < 15 ∧ j.toNat ≠ 5) : i ≠ j := by
  rintro rfl; unfold KX at h; omega

theorem vlist_congr {s s' : State} (h : ∀ i, s'.vregs.regs i = s.vregs.regs i) : vlist s' = vlist s := by
  simp only [vlist, h]
theorem hrow_congr {s s' : State} (h : ∀ i, s'.vregs.regs i = s.vregs.regs i) : hrow s' = hrow s := by
  simp only [hrow, h]

theorem vlist_pc (s : State) (p : BitVec 64) : vlist { s with pc := p } = vlist s := rfl
theorem hrow_pc (s : State) (p : BitVec 64) : hrow { s with pc := p } = hrow s := rfl

theorem ofInt_sub1 (e : Int) : BitVec.ofInt 64 e - (0x001#12).zeroExtend 64 = BitVec.ofInt 64 (e - 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  rw [show ((0x001#12).zeroExtend 64 : BitVec 64).toInt = 1 by decide]
  simp

theorem toInt_ofInt_small (e : Int) (h1 : -100 ≤ e) (h2 : e ≤ 100) : (BitVec.ofInt 64 e).toInt = e := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ofNat_sub1 (e : Nat) : BitVec.ofNat 64 e - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 (e - 1) ∨ e = 0 := by
  by_cases h : e = 0
  · exact Or.inr h
  left
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show ((0x001#12).zeroExtend 64 : BitVec 64).toNat = 1 by decide]
  omega

theorem one_toInt : ((0x001#12).zeroExtend 64 : BitVec 64).toInt = 1 := by decide

theorem accOk_eq {c : Ctx} {msg : List (BitVec 8)} {r r' : BitVec 5 → BitVec 64} (h : TB.AccOk c msg r)
    (e : ∀ i : BitVec 5, KX i ∨ (8 ≤ i.toNat ∧ i.toNat ≤ 10) → r' i = r i) : TB.AccOk c msg r' :=
  TB.accOk_congr h fun i hi => e i (by unfold KX; omega)

/-- One pass of the loop body from `0x480`. -/
theorem iter (c : Ctx) (hc : Hyp c) {k H d h : Nat} {e6 : Int} {e7 : Nat} (s : State) {Q : State → Prop}
    (hi : RInv c k H d h e6 e7 s) (ha : RAr c k H d h e6 e7) (hk64 : k % 64 = 0)
    (KR : ∀ h' e6' e7' s', RInv c k H (d + 1) h' e6' e7' s' → RAr c k H (d + 1) h' e6' e7' →
      Reach c.cpu c.p s' Q)
    (KX : ∀ s', XInv c k s' → Reach c.cpu c.p s' Q) : Reach c.cpu c.p s Q := by
  obtain ⟨hH, hkn, he7, hd0, hd4, hB, hh⟩ := ha
  have hP := TB.hP hc
  have hcpu := TB.hcpu hc
  have C := hi.core
  have F0 := C.fix
  have hB1 : 1 ≤ Bod e6 e7 := by unfold Bod; split <;> omega
  have hp16 : (k - 16 * H + 16 * h) % 16 = 0 := by omega
  refine reachMainV1 hP s _ F0.run F0.cl (by rw [hi.pc]; rfl) (TB.al hc F0.sp) ?_
  intro hrun1 hpc1 hcl1 hsp1 _
  have e1 : (runI iMainV1 s).regs.regs = s.regs.regs := funext (v1_x s)
  have M1 : Mid c k (k - 16 * H + 16 * h) (runI iMainV1 s) :=
    ⟨core_keep C hrun1 hcl1 hsp1 (fun i _ => v1_x s i) (fun i hi => v1_v s i (by omega)) (v1_m s),
      by rw [v1_x]; exact hi.x3, by rw [e1]; exact hi.acc⟩
  have x67 : ∀ i, (runI iMainV1 s).regs.regs i = s.regs.regs i := v1_x s
  generalize hs1 : runI iMainV1 s = s1 at M1 hpc1 x67
  refine blkA c hc _ M1 (by omega) (by omega) hp16 hpc1 ?_
  intro t2 M2 hpc2 hv2 hk2
  have F2 := M2.core.fix
  refine reachMainV2 hP t2 _ F2.run F2.cl (by rw [hpc2, BitVec.add_assoc]; rfl) (TB.al hc F2.sp) ?_
  intro hrun3 hpc3 hcl3 hsp3 _
  have hrnd := mainRound s t2 C.v26 (by rw [hv2, hs1])
  have x3k : ∀ i, (runI iMainV2 t2).regs.regs i = t2.regs.regs i := v2_x t2
  have v3k : ∀ i : BitVec 5, 21 ≤ i.toNat → (runI iMainV2 t2).vregs.regs i = t2.vregs.regs i := v2_v t2
  have m3 : (runI iMainV2 t2).mem = t2.mem := v2_m t2
  generalize hs3 : runI iMainV2 t2 = s3 at hrnd x3k v3k m3 hrun3 hpc3 hcl3 hsp3
  refine reachMainX6 hP s3 _ hrun3 hcl3 hpc3 (TB.al hc (by rw [hsp3]; exact F2.sp)) ?_
  intro hrun4 hpc4 hcl4 hsp4 _
  have x4k : ∀ i, i ≠ 6#5 → (runI iMainX6 s3).regs.regs i = t2.regs.regs i := fun i hi => by
    rw [MainX6Seg.x_keep _ _ (by simp [hi]), x3k]
  have v4k : ∀ i, (runI iMainX6 s3).vregs.regs i = s3.vregs.regs i :=
    fun i => MainX6Seg.v_keep _ _ (by simp)
  have m4 : (runI iMainX6 s3).mem = t2.mem := by rw [MainX6Seg.out_mem, m3]
  have x6s : s3.regs.regs 6#5 = BitVec.ofInt 64 e6 := by
    rw [x3k, hk2 _ (by unfold KP; decide) (by decide), x67]; exact hi.x6
  have x7s : t2.regs.regs 7#5 = BitVec.ofNat 64 e7 := by
    rw [hk2 _ (by unfold KP; decide) (by decide), x67]; exact hi.x7
  have o6 := MainX6Seg.out_x6 s3
  have ofl := MainX6Seg.out_flags s3
  generalize hs4 : runI iMainX6 s3 = s4 at x4k v4k m4 o6 ofl hrun4 hpc4 hcl4 hsp4
  have core4 : Core c k s4 :=
    core_keep M2.core hrun4 hcl4 (by rw [hsp4, hsp3]) (fun i hi => x4k i (KX_ne hi _ (by decide)))
      (fun i hi => by rw [v4k, v3k _ (by omega)]) m4
  have vl4 : vlist s4 = Nat.iterate vdbl (d + 1) (cols0 c k) := by
    rw [vlist_congr v4k, hrnd.1, hi.vl, Function.iterate_succ_apply']
  have hr4 : hrow s4 = Nat.iterate dblH (d + 1) (rows0 c k) := by
    rw [hrow_congr v4k, hrnd.2, hi.hr, Function.iterate_succ_apply']
  have acc4 : TB.AccOk c (c.ct.take (k - 16 * H + 16 * h + 16)) s4.regs.regs :=
    accOk_eq M2.acc fun i hi => x4k i (by rcases hi with hi | hi; exact KX_ne hi _ (by decide); intro e; subst e; simp at hi)
  have x34 : s4.regs.regs 3#5 = c.g.io.out + BitVec.ofNat 64 (k - 16 * H + 16 * h + 16) := by
    rw [x4k _ (by decide)]; exact M2.x3
  have x74 : s4.regs.regs 7#5 = BitVec.ofNat 64 e7 := by rw [x4k _ (by decide), x7s]
  refine reach_bcond hrun4 (by rw [hpc4]; exact fBrGE hP hcl4) ?_
  have hcond : ConditionHolds .GE s4.pstate = decide (1 ≤ e6) := by
    rw [ofl, x6s, cond_ge, one_toInt, toInt_ofInt_small _ (by omega) (by omega)]
  rw [hcond]
  by_cases he : 1 ≤ e6
  · -- back to the loop head
    rw [if_pos (by simpa using he)]
    refine KR (h + 1) (e6 - 1) e7 _ ⟨core_keep core4 hrun4 hcl4 rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl, ?_,
      ?_, ?_, x74, (vlist_pc s4 _).trans vl4, (hrow_pc s4 _).trans hr4, ?_⟩ ⟨hH, hkn, he7, by omega, by omega, ?_, ?_⟩
    · show s4.pc + _ = _
      rw [hpc4, BitVec.add_assoc]; rfl
    · show s4.regs.regs 3#5 = _
      rw [x34, show k - 16 * H + 16 * h + 16 = k - 16 * H + 16 * (h + 1) by omega]
    · show s4.regs.regs 6#5 = _
      rw [o6, x6s, ofInt_sub1]
    · show TB.AccOk c _ s4.regs.regs
      rw [show k - 16 * H + 16 * (h + 1) = k - 16 * H + 16 * h + 16 by omega]; exact acc4
    · have : Bod (e6 - 1) e7 + 1 = Bod e6 e7 := by unfold Bod; split <;> split <;> omega
      omega
    · have : Bod (e6 - 1) e7 + 1 = Bod e6 e7 := by unfold Bod; split <;> split <;> omega
      omega
  -- fall through: one more block, `subs x7`, `b.gt`
  rw [if_neg (by simpa using he)]
  have hB' : Bod e6 e7 = e7 := by unfold Bod; split <;> omega
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = { s4 with pc := s4.pc + 4#64 } := ⟨_, rfl⟩
  rw [← hs5]
  have M5 : Mid c k (k - 16 * H + 16 * h + 16) s5 := by
    subst hs5; exact ⟨core_keep core4 hrun4 hcl4 rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl, x34, acc4⟩
  have v5 : ∀ i, s5.vregs.regs i = s4.vregs.regs i := fun i => by subst hs5; rfl
  have x75 : s5.regs.regs 7#5 = BitVec.ofNat 64 e7 := by subst hs5; exact x74
  have x65 : s5.regs.regs 6#5 = BitVec.ofInt 64 (e6 - 1) := by subst hs5; show s4.regs.regs 6#5 = _; rw [o6, x6s, ofInt_sub1]
  refine blkB c hc _ M5 (by omega) (by omega) (by omega)
    (by subst hs5; show s4.pc + 4#64 = _; rw [hpc4, BitVec.add_assoc]; rfl) ?_
  intro t6 M6 hpc6 hv6 hk6
  have F6 := M6.core.fix
  refine reachMainX7 hP t6 _ F6.run F6.cl (by rw [hpc6, BitVec.add_assoc]; rfl) (TB.al hc F6.sp) ?_
  intro hrun7 hpc7 hcl7 hsp7 _
  have x7k : ∀ i, i ≠ 7#5 → (runI iMainX7 t6).regs.regs i = t6.regs.regs i := fun i hi => by
    rw [MainX7Seg.x_keep _ _ (by simp [hi])]
  have v7k : ∀ i, (runI iMainX7 t6).vregs.regs i = t6.vregs.regs i := fun i => MainX7Seg.v_keep _ _ (by simp)
  have x7t6 : t6.regs.regs 7#5 = BitVec.ofNat 64 e7 := by
    rw [hk6 _ (by unfold KP; decide) (by decide), x75]
  have x6t6 : t6.regs.regs 6#5 = BitVec.ofInt 64 (e6 - 1) := by
    rw [hk6 _ (by unfold KP; decide) (by decide), x65]
  have m7 := MainX7Seg.out_mem t6
  have o7 := MainX7Seg.out_x7 t6
  have ofl7 := MainX7Seg.out_flags t6
  generalize hs7 : runI iMainX7 t6 = s7 at x7k v7k m7 o7 ofl7 hrun7 hpc7 hcl7 hsp7
  have core7 : Core c k s7 :=
    core_keep M6.core hrun7 hcl7 hsp7 (fun i hi => x7k i (KX_ne hi _ (by decide)))
      (fun i _ => v7k i) m7
  have vv7 : ∀ i, s7.vregs.regs i = s4.vregs.regs i := fun i => by rw [v7k, hv6, v5]
  have acc7 : TB.AccOk c (c.ct.take (k - 16 * H + 16 * h + 16 + 16)) s7.regs.regs :=
    accOk_eq M6.acc fun i hi => x7k i (by rcases hi with hi | hi; exact KX_ne hi _ (by decide); intro e; subst e; simp at hi)
  have he7' : e7 < 2 ^ 34 := by omega
  refine reach_bcond hrun7 (by rw [hpc7]; exact fBrGT hP hcl7) ?_
  have hcond7 : ConditionHolds .GT s7.pstate = decide (2 ≤ e7) := by
    rw [ofl7, x7t6, cond_gt, one_toInt, toInt_small _ (by simp; omega)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_decide]; omega
  rw [hcond7]
  have hb2 : Bod (e6 - 1) (e7 - 1) = e7 - 1 := by unfold Bod; split <;> omega
  by_cases hg : 2 ≤ e7
  · rw [if_pos (by simp; omega)]
    refine KR (h + 2) (e6 - 1) (e7 - 1) _ ⟨core_keep core7 hrun7 hcl7 rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨hH, hkn, by omega, by omega, by omega, by omega, by omega⟩
    · show s7.pc + _ = _
      rw [hpc7, BitVec.add_assoc]; rfl
    · show s7.regs.regs 3#5 = _
      rw [x7k _ (by decide), M6.x3, show k - 16 * H + 16 * h + 16 + 16 = k - 16 * H + 16 * (h + 2) by omega]
    · show s7.regs.regs 6#5 = _
      rw [x7k _ (by decide), x6t6]
    · show s7.regs.regs 7#5 = _
      rw [o7, x7t6]
      rcases ofNat_sub1 e7 with h1 | h1
      · exact h1
      · omega
    · exact (vlist_pc s7 _).trans (by rw [vlist_congr vv7, vl4])
    · exact (hrow_pc s7 _).trans (by rw [hrow_congr vv7, hr4])
    · show TB.AccOk c _ s7.regs.regs
      rw [show k - 16 * H + 16 * (h + 2) = k - 16 * H + 16 * h + 16 + 16 by omega]; exact acc7
  · rw [if_neg (by simp; omega)]
    refine KX _ ⟨core_keep core7 hrun7 hcl7 rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show s7.pc + 4#64 = _
      rw [hpc7, BitVec.add_assoc]; rfl
    · show s7.regs.regs 3#5 = _
      rw [x7k _ (by decide), M6.x3, show k - 16 * H + 16 * h + 16 + 16 = k by omega]
    · exact (vlist_pc s7 _).trans (by rw [vlist_congr vv7, vl4, show d + 1 = 10 by omega])
    · exact (hrow_pc s7 _).trans (by rw [hrow_congr vv7, hr4, show d + 1 = 10 by omega])
    · show TB.AccOk c _ s7.regs.regs
      have e : k - 16 * H + 16 * h + 16 + 16 = k := by omega
      rw [e] at acc7; exact acc7

/-- The rounds loop: from the head `0x480` to the exit `0x7c8`. -/
theorem loop (c : Ctx) (hc : Hyp c) {k H : Nat} (hk64 : k % 64 = 0) {Q : State → Prop}
    (KX : ∀ s', XInv c k s' → Reach c.cpu c.p s' Q) :
    ∀ n d h e6 e7 s, Bod e6 e7 ≤ n → RInv c k H d h e6 e7 s → RAr c k H d h e6 e7 → Reach c.cpu c.p s Q := by
  intro n
  induction n with
  | zero =>
    intro d h e6 e7 s hn _ ha
    have : 1 ≤ Bod e6 e7 := by obtain ⟨-, -, he7, -⟩ := ha; unfold Bod; split <;> omega
    omega
  | succ n ih =>
    intro d h e6 e7 s hn hi ha
    exact iter c hc s hi ha hk64 (fun h' e6' e7' s' hi' ha' => ih _ _ _ _ s' (by
      obtain ⟨-, -, -, -, -, hB, -⟩ := ha
      obtain ⟨-, -, -, -, -, hB', -⟩ := ha'
      omega) hi' ha') KX

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainOk
/-! # The main loop of the seal kernel (`0x434–0x948`)

One pass from `MainInv c k first`: the set-up (`MainSetupOk.setup`) to the rounds loop head, the
rounds loop (`MainLoop.loop`, ten double rounds with the pass's Poly1305 blocks), the end of the pass
(`MainEnd.pass_end`: feed-forward, `b.le` to the 64-byte loop, or five writes and back to `0x434` with
`MainInv c (k + 320) false`). Strong induction on `c.n - k`. -/

set_option autoImplicit false

namespace AeadNoLeaksK9S

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace ML

theorem main_ok (c : Ctx) (hc : Hyp c) (ht : KTail c) : KMain c := by
  have main : ∀ d k first s, c.n - k ≤ d → MainInv c k first s → Reach c.cpu c.p s c.Q := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k first s hd hi
      have hk64 := hi.k64
      have hkl := hi.k_lt
      have hkg := hi.k_ge
      have hk256 : 256 ≤ k := by cases first <;> simp at hkg <;> omega
      refine _root_.AeadNoLeaksBoringssl.kseal_ML_setup c hc s hi fun s' hr => ?_
      refine loop c hc hk64 (fun sx hx => _root_.AeadNoLeaksBoringssl.kseal_ML_pass_end c hc ht hk64 hkl hk256
        (fun hlt s'' hi'' => ih (c.n - (k + 320)) (by omega) (k + 320) false s'' le_rfl hi'') sx hx)
        10 0 0 _ _ s' ?_ hr ?_
      · cases first <;> simp [Bod]
      · cases first <;> simp at hkg <;> simp [RAr, Bod] <;> omega
  intro k first s hi
  exact main _ k first s le_rfl hi

end ML

theorem main_ok (c : Ctx) (hc : Hyp c) (ht : KTail c) : KMain c := ML.main_ok c hc ht

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.T64Ok
/-! # The 16-byte loop of the seal kernel (`0xba4–0xc48`)

`ldp x3, x4, [x5, #48]; cmp x2, #16; b.lt 0xc4c` (segment `T64a` and the branch), then one block:
`ld1 {v20}, [x1], #16; eor v20, v20, v0`, `poly_add` (`T64b`), `poly_mul`, `st1 {v20}, [x0], #16;
sub x2, x2, #16`, the rows shift `v0 ← v5 ← v10 ← v15` (`T64c`), `b 0xba4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace T64

theorem sBr1 : Slice 15212 [0x5400050b#32] := by unfold Slice; decide +kernel
theorem sBr2 : Slice 15368 [0x17ffffd7#32] := by unfold Slice; decide +kernel
theorem sPM : Slice 15244 polyMulWords := by unfold Slice polyMulWords; decide +kernel

theorem fBr1 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 15212) = some (.bCond .LT 0x00000000000000a0#64) :=
  fetch1 hP sBr1 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem fBr2 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 15368) = some (.b 0xffffffffffffff5c#64) :=
  fetch1 hP sBr2 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem notin19 (k : BitVec 5) (l : List (BitVec 5)) (hl : ∀ x ∈ l, x.toNat < 19) (hk : 19 ≤ k.toNat) :
    k ∉ l := fun h => by have := hl k h; omega

/-- `Poly` carries over when `x8–x10`, `x16`, `x17` and `v27` are kept. -/
theorem poly_keep {c : Ctx} {msg : List (BitVec 8)} {s s' : State} (h : Poly c msg s)
    (e8 : s'.regs.regs 8#5 = s.regs.regs 8#5) (e9 : s'.regs.regs 9#5 = s.regs.regs 9#5)
    (e10 : s'.regs.regs 10#5 = s.regs.regs 10#5) (e16 : s'.regs.regs 16#5 = s.regs.regs 16#5)
    (e17 : s'.regs.regs 17#5 = s.regs.regs 17#5) (e27 : s'.vregs.regs 27#5 = s.vregs.regs 27#5) :
    Poly c msg s' := by
  refine ⟨?_, by rw [e16]; exact h.k16, by rw [e17]; exact h.k17, by rw [e27]; exact h.v27,
    by rw [e10]; exact h.a10, ?_⟩
  · unfold keyR; rw [e16, e17]; exact h.key
  · unfold accR; rw [e8, e9, e10]; exact h.acc

theorem lt16_cond (n : Nat) (hn : n < 2 ^ 38) :
    ConditionHolds .LT (AddWithCarry64 (BitVec.ofNat 64 n) (~~~((0x010#12).zeroExtend 64)) true).2 =
      decide (n < 16) := by
  rw [cond_lt, toInt_small _ (by simp; omega), toInt_small _ (by decide)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp

/-- One pass from `0xba4`. -/
theorem step (c : Ctx) (hc : Hyp c) (h16 : KT16 c) (k : Nat) (s : State) (hi : T64Inv c k s)
    (ih : 16 ≤ c.n - k → ∀ s', T64Inv c (k + 16) s' → Reach c.cpu c.p s' c.Q) :
    Reach c.cpu c.p s c.Q := by
  have hP := TB.hP hc
  have hcpu := TB.hcpu hc
  have hnl := TB.n_lt hc
  have hF := hi.fix
  have hk := hi.k_le
  refine reachT64a hP s _ hF.run hF.cl (by rw [hi.pc]; rfl) (TB.al hc hF.sp) ?_ ?_
  · simp only [baseVal]; rw [hF.x5]
    exact TB.rd_of (TB.data_readable hi.mem) 48 16 (by rw [TB.dataBytes_length hc])
  intro hrunA hpcA hclA hspA _
  have kA : ∀ i, i ∉ ([3#5, 4#5] : List (BitVec 5)) → (runI iT64a s).regs.regs i = s.regs.regs i :=
    fun i hi => T64aSeg.x_keep s i hi
  have vA : ∀ i, (runI iT64a s).vregs.regs i = s.vregs.regs i := fun i => T64aSeg.v_keep s i (by simp)
  have mA : (runI iT64a s).mem = s.mem := T64aSeg.out_mem s
  refine reach_bcond hrunA (by rw [hpcA]; exact fBr1 hP hclA) ?_
  have hcond : ConditionHolds .LT (runI iT64a s).pstate = decide (c.n - k < 16) := by
    rw [T64aSeg.out_flags, hi.x2, lt16_cond _ (by omega)]
  rw [hcond]
  by_cases hlt : c.n - k < 16
  · -- to the last partial block
    rw [decide_eq_true hlt, if_pos rfl]
    refine h16 k _ ⟨⟨hrunA, hclA, by rw [← hF.sp]; exact hspA, by rw [kA _ (by decide)]; exact hF.x5,
      by rw [kA _ (by decide)]; exact hF.x15, fun j h1 h2 => ?_, by rw [vA]; exact hF.v31⟩,
      ?_, hi.k16, hk, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kA _ (notin19 _ _ (by decide) h1)]; exact hF.cs j h1 h2
    · show (runI iT64a s).pc + 0x00000000000000a0#64 = _
      rw [hpcA, BitVec.add_assoc]; rfl
    · rw [kA _ (by decide)]; exact hi.x0
    · rw [kA _ (by decide)]; exact hi.x1
    · rw [kA _ (by decide)]; exact hi.x2
    · show (runI iT64a s).regs.regs 3#5 = _
      rw [T64aSeg.out_x3, hF.x5]; exact TB.data_x3 hc hi.mem
    · show (runI iT64a s).regs.regs 4#5 = _
      rw [T64aSeg.out_x4, hF.x5]; exact TB.data_x4 hc hi.mem
    · intro hkn
      show vbytes ((runI iT64a s).vregs.regs 0#5) = _
      rw [vA]
      have := hi.rows hkn 0 (by omega)
      simpa using this
    · exact poly_keep hi.poly (kA _ (by decide)) (kA _ (by decide)) (kA _ (by decide))
        (kA _ (by decide)) (kA _ (by decide)) (vA _)
    · show (runI iT64a s).mem ⊨ _; rw [mA]; exact hi.mem
  -- one 16-byte block
  rw [decide_eq_false hlt]
  simp only [Bool.false_eq_true, if_false]
  have hge : 16 ≤ c.n - k := by omega
  have hk16 : k + 16 ≤ c.n := by omega
  have hkn : k < c.n := by omega
  have hm8 : k % 64 ≤ 32 := by have := hi.lt; have := hi.k16; omega
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = { runI iT64a s with pc := (runI iT64a s).pc + 4#64 } := ⟨_, rfl⟩
  rw [← hs2]
  have r2 : ∀ i, s2.regs.regs i = (runI iT64a s).regs.regs i := fun i => by rw [hs2]
  have v2 : ∀ i, s2.vregs.regs i = s.vregs.regs i := fun i => by rw [hs2]; exact vA i
  have m2 : s2.mem = s.mem := by rw [hs2]; exact mA
  have sp2 : s2.sp = s.sp := by rw [hs2]; exact hspA
  have x1 : s2.regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k := by
    rw [r2, kA _ (by decide)]; exact hi.x1
  refine reachT64b hP s2 _ (by rw [hs2]; exact hrunA) (by rw [m2]; exact hF.cl)
    (by rw [hs2]; show (runI iT64a s).pc + 4#64 = _; rw [hpcA, BitVec.add_assoc]; rfl)
    (TB.al hc (by rw [sp2]; exact hF.sp)) ?_ ?_
  · simp only [baseVal]; rw [x1, m2]; exact TB.rd_inp hc hk hi.mem 16 hk16
  intro hrunB hpcB hclB hspB _
  -- the block
  generalize hw : s.mem.read128 (c.g.io.inp + BitVec.ofNat 64 k) ^^^ s.vregs.regs 0#5 = w
  have hwv : vbytes w = (c.ct.drop k).take 16 := by
    rw [← hw, vbytes_xor]
    have e1 := TB.read_inp hc hk hi.mem 0 (by omega)
    simp only [BitVec.add_zero, Nat.add_zero] at e1
    have e2 := hi.rows hkn 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at e2
    rw [e1, e2, TB.ct_chunk c k hi.k16 hk16]
  have b20 : (runI iT64b s2).vregs.regs 20#5 = w := by
    rw [T64bSeg.out_v20, x1, m2, v2, hw]
  have e8 : (runI iT64b s2).regs.regs 8#5 = adcV (s.regs.regs 8#5) (umovL 64 0 w) false := by
    rw [T64bSeg.out_x8, x1, m2, v2, hw, r2, kA _ (by decide)]
  have e9 : (runI iT64b s2).regs.regs 9#5 = adcV (s.regs.regs 9#5) (umovL 64 1 w)
      (adcC (s.regs.regs 8#5) (umovL 64 0 w) false) := by
    rw [T64bSeg.out_x9, x1, m2, v2, hw, r2, r2, kA 9#5 (by decide), kA 8#5 (by decide)]
  have e10 : (runI iT64b s2).regs.regs 10#5 = adcV (s.regs.regs 10#5) (s.regs.regs 15#5)
      (adcC (s.regs.regs 9#5) (umovL 64 1 w) (adcC (s.regs.regs 8#5) (umovL 64 0 w) false)) := by
    rw [T64bSeg.out_x10, x1, m2, v2, hw, r2, r2, r2, r2, kA 10#5 (by decide), kA 15#5 (by decide),
      kA 9#5 (by decide), kA 8#5 (by decide)]
  have kB : ∀ i, i ∉ ([1#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) → i ∉ ([3#5, 4#5] : List (BitVec 5)) →
      (runI iT64b s2).regs.regs i = s.regs.regs i := fun i h1 h2 => by
    rw [T64bSeg.x_keep s2 i h1, r2, kA i h2]
  have x1B : (runI iT64b s2).regs.regs 1#5 = c.g.io.inp + BitVec.ofNat 64 k + 16#64 := by
    rw [T64bSeg.out_x1, x1]
  have vB : ∀ i, i ∉ ([20#5] : List (BitVec 5)) → (runI iT64b s2).vregs.regs i = s.vregs.regs i :=
    fun i h => by rw [T64bSeg.v_keep s2 i h, v2]
  have mB : (runI iT64b s2).mem = s.mem := by rw [T64bSeg.out_mem, m2]
  have spB : (runI iT64b s2).sp = c.sp1 := by rw [hspB, sp2]; exact hF.sp
  -- poly_mul
  have hpm := reach_polyMul (cpu := c.cpu) (p := c.p) (s0 := runI iT64b s2)
    (pc := (runI iT64b s2).pc) (sp := (runI iT64b s2).sp) (m := (runI iT64b s2).mem)
    (v := (runI iT64b s2).vregs.regs) hrunB
    (by rw [hpcB]; exact TB.pm_fetch hP sPM (by decide) (by decide) (by decide +kernel) hclB)
    (runI iT64b s2).regs.regs (runI iT64b s2).pstate
    (Q := fun s' => ∃ r' ps', s' = mkS (runI iT64b s2) ((runI iT64b s2).pc + 104#64) r'
      (runI iT64b s2).sp ps' (runI iT64b s2).mem (runI iT64b s2).vregs.regs ∧
      PolyMulOut (runI iT64b s2).regs.regs r') (fun r' ps' ho => ⟨r', ps', rfl, ho⟩)
  rw [mkS_self] at hpm
  refine Reach.trans hpm ?_
  rintro _ ⟨r', ps', rfl, ho⟩
  obtain ⟨a10', acc', o16, o17⟩ := TB.poly_blk c (msg := c.ct.take k) (blk := (c.ct.drop k).take 16)
    (by rw [List.length_take, TB.ct_length, Nat.min_eq_left hk]; exact hi.k16)
    (by rw [List.length_take, List.length_drop, TB.ct_length]; omega)
    hi.poly.acc hi.poly.key hi.poly.k16 hi.poly.k17 hi.poly.a10 hF.x15 e8 e9 e10
    (kB _ (by decide) (by decide)) (kB _ (by decide) (by decide))
    (by rw [TB.umov_val, ← TB.leBytesToNum_vbytes, hwv]) ho
  have kP : ∀ i, (i.toNat < 8 ∨ 14 < i.toNat) → r' i = (runI iT64b s2).regs.regs i :=
    fun i h => ho.2.2.2 i h
  generalize hsP : mkS (runI iT64b s2) ((runI iT64b s2).pc + 104#64) r' (runI iT64b s2).sp ps'
    (runI iT64b s2).mem (runI iT64b s2).vregs.regs = sP
  have rP : sP.regs.regs = r' := by rw [← hsP]; rfl
  have vP : sP.vregs.regs = (runI iT64b s2).vregs.regs := by rw [← hsP]; rfl
  have mP : sP.mem = s.mem := by rw [← hsP, ← mB]; rfl
  have x0P : sP.regs.regs 0#5 = c.g.io.out + BitVec.ofNat 64 k := by
    rw [rP, kP _ (by decide), kB _ (by decide) (by decide)]; exact hi.x0
  have hst := TB.store16 hc hk16 hi.mem w hwv
  refine reachT64c hP sP _ (by rw [← hsP]; exact hrunB) (by rw [mP]; exact hF.cl)
    (by rw [← hsP]; show (runI iT64b s2).pc + 104#64 = _; rw [hpcB, BitVec.add_assoc]; rfl)
    (TB.al hc (by rw [← hsP]; exact spB)) ?_ ?_
  · simp only [baseVal]; rw [x0P, mP]; exact TB.wr_of_canWrite hst.1
  intro hrunC hpcC hclC hspC _
  refine reach_b hrunC (by rw [hpcC]; exact fBr2 hP hclC) ?_
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = { runI iT64c sP with pc := (runI iT64c sP).pc + 0xffffffffffffff5c#64 } :=
    ⟨_, rfl⟩
  rw [← hs3]
  have r3 : ∀ i, s3.regs.regs i = (runI iT64c sP).regs.regs i := fun i => by rw [hs3]
  have v3 : ∀ i, s3.vregs.regs i = (runI iT64c sP).vregs.regs i := fun i => by rw [hs3]
  have keepX : ∀ i : BitVec 5, i ∉ ([0#5, 2#5] : List (BitVec 5)) → (i.toNat < 8 ∨ 14 < i.toNat) →
      i ∉ ([1#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) → i ∉ ([3#5, 4#5] : List (BitVec 5)) →
      s3.regs.regs i = s.regs.regs i := by
    intro i h1 h2 h3 h4
    rw [r3, T64cSeg.x_keep sP i h1, rP, kP i h2, kB i h3 h4]
  have keepV : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5] : List (BitVec 5)) → i ∉ ([20#5] : List (BitVec 5)) →
      s3.vregs.regs i = s.vregs.regs i := by
    intro i h1 h2
    rw [v3, T64cSeg.v_keep sP i h1, vP, vB i h2]
  have kr10 : s3.regs.regs 10#5 = r' 10#5 := by rw [r3, T64cSeg.x_keep sP _ (by decide), rP]
  have kr9 : s3.regs.regs 9#5 = r' 9#5 := by rw [r3, T64cSeg.x_keep sP _ (by decide), rP]
  have kr8 : s3.regs.regs 8#5 = r' 8#5 := by rw [r3, T64cSeg.x_keep sP _ (by decide), rP]
  have kr16 : s3.regs.regs 16#5 = s.regs.regs 16#5 := by
    rw [r3, T64cSeg.x_keep sP _ (by decide), rP, o16]
  have kr17 : s3.regs.regs 17#5 = s.regs.regs 17#5 := by
    rw [r3, T64cSeg.x_keep sP _ (by decide), rP, o17]
  apply ih hge
  refine ⟨⟨by rw [hs3]; exact hrunC, by rw [hs3]; exact hclC,
      by rw [hs3]; show (runI iT64c sP).sp = _; rw [hspC, ← hsP]; exact spB,
      by rw [keepX _ (by decide) (by decide) (by decide) (by decide)]; exact hF.x5,
      by rw [keepX _ (by decide) (by decide) (by decide) (by decide)]; exact hF.x15,
      fun j h1 h2 => ?_, by rw [keepV _ (by decide) (by decide)]; exact hF.v31⟩,
    ?_, by have := hi.k16; omega, by omega, by have := hi.lt; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keepX _ (notin19 _ _ (by decide) h1) (by omega) (notin19 _ _ (by decide) h1)
      (notin19 _ _ (by decide) h1)]
    exact hF.cs j h1 h2
  · rw [hs3]; show (runI iT64c sP).pc + 0xffffffffffffff5c#64 = _
    rw [hpcC, BitVec.add_assoc]; rfl
  · rw [r3, T64cSeg.out_x0, x0P, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  · rw [r3, T64cSeg.x_keep sP _ (by decide), rP, kP _ (by decide), x1B,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  · rw [r3, T64cSeg.out_x2, rP, kP _ (by decide), kB _ (by decide) (by decide), hi.x2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.reducePow]
    rw [show ((0x010#12 : BitVec 12).zeroExtend 64).toNat = 16 by decide]
    omega
  · intro _ r hr
    have hd1 : (k + 16) / 64 = k / 64 := by omega
    have hd2 : (k + 16) % 64 = k % 64 + 16 := by omega
    rw [hd1, hd2]
    rw [hd2] at hr
    have hr3 : r < 3 := by omega
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · have := hi.rows hkn 1 (by omega)
      show vbytes (s3.vregs.regs 0#5) = _
      rw [v3, T64cSeg.out_v0, vP, vB _ (by decide)]
      rw [show k % 64 + 16 + 16 * 0 = k % 64 + 16 * 1 by omega]
      exact this
    · have := hi.rows hkn 2 (by omega)
      show vbytes (s3.vregs.regs 5#5) = _
      rw [v3, T64cSeg.out_v5, vP, vB _ (by decide)]
      rw [show k % 64 + 16 + 16 * 1 = k % 64 + 16 * 2 by omega]
      exact this
    · have := hi.rows hkn 3 (by omega)
      show vbytes (s3.vregs.regs 10#5) = _
      rw [v3, T64cSeg.out_v10, vP, vB _ (by decide)]
      rw [show k % 64 + 16 + 16 * 2 = k % 64 + 16 * 3 by omega]
      exact this
  · refine ⟨?_, by rw [kr16]; exact hi.poly.k16, by rw [kr17]; exact hi.poly.k17,
      by rw [keepV _ (by decide) (by decide)]; exact hi.poly.v27, by rw [kr10]; exact a10', ?_⟩
    · unfold keyR; rw [kr16, kr17]; exact hi.poly.key
    · have e : accR s3.regs.regs = accR r' := by unfold accR; rw [kr8, kr9, kr10]
      rw [e, acc', ← List.take_add]
  · rw [hs3]; show (runI iT64c sP).mem ⊨ _
    rw [T64cSeg.out_mem, x0P, mP, vP, b20]
    exact hst.2

/-- The 16-byte loop. -/
theorem t64_ok (c : Ctx) (hc : Hyp c) (h16 : KT16 c) : KT64 c := by
  have main : ∀ d k s, c.n - k ≤ d → T64Inv c k s → Reach c.cpu c.p s c.Q := by
    intro d
    induction d with
    | zero => intro k s hd hi; exact step c hc h16 k s hi (fun h => absurd h (by omega))
    | succ d ih =>
      intro k s hd hi
      exact step c hc h16 k s hi (fun h s' hi' => ih (k + 16) s' (by omega) hi')
  intro k s hi
  exact main _ k s le_rfl hi

end T64

theorem t64_ok (c : Ctx) (hc : Hyp c) (h16 : KT16 c) : KT64 c := T64.t64_ok c hc h16

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Glue
/-! # `chacha20_poly1305_seal` meets `kernelSealSpec` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem lookup_seal : lookup "chacha20_poly1305_seal" bsslAeadText.symbols = some 0x2fc0 := by
  unfold bsslAeadText; decide +kernel

/-- `codeOk_of` for the trace-keeping form: `Reach` already says that the trace is unchanged. -/
theorem codeOk_of_keeps {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOk entry (fun cpu env => (spec cpu env).keepsTrace) := by
  refine codeOk_of fun cpu env ex x R s0 he hw => ?_
  obtain ⟨sf, hst, htr, hd⟩ := h cpu env ex x R s0 he hw
  refine ⟨sf, hst, htr, hd.1, hd.2.1, ?_⟩
  refine Satisfies.of_eq (P := ⌜sf.trace = s0.trace⌝ ∗ ((spec cpu env).post x s0 sf ∗ Lent env.pl ∗ R))
    ((sat_pure_sep).2 ⟨htr, hd.2.2⟩) ?_
  simp only [Spec.keepsTrace, sepConj_assoc]

theorem seal_main :
    internalOk "chacha20_poly1305_seal"
      (fun _ _ => (kernelSealSpec (fr "chacha20_poly1305_seal")).keepsTrace) := by
  have hfr : fr "chacha20_poly1305_seal" = 80 := rfl
  rw [hfr]
  refine internalOk_of 0x2fc0 lookup_seal (by decide +kernel) ?_
  refine codeOk_of_keeps fun cpu env ex g R s0 hE hw => ?_
  let c : Ctx := ⟨cpu, env, ex, g, R, s0⟩
  have hc : Hyp c := ⟨hE, hw⟩
  have kf := fin_ok c hc
  have kh := hx_ok c hc kf
  have k16 := _root_.AeadNoLeaksBoringssl.kseal_t16_ok c hc kh
  have k64 := t64_ok c hc k16
  have kt := _root_.AeadNoLeaksBoringssl.kseal_tail_ok c hc k64
  have km := main_ok c hc kt
  exact _root_.AeadNoLeaksBoringssl.kseal_entry_ok c hc (_root_.AeadNoLeaksBoringssl.kseal_init5_ok c hc kt km) (_root_.AeadNoLeaksBoringssl.kseal_s128_ok c hc kt)

end AeadNoLeaksK9S
end

section

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (kernelSealSpec)

theorem solution :
    internalOk "chacha20_poly1305_seal"
      (fun _ _ => (kernelSealSpec (fr "chacha20_poly1305_seal")).keepsTrace) := by
  exact AeadNoLeaksK9S.seal_main

end
