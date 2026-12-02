-- Prove2me | solution 1 for AesGcmDebianAll.Bs.Main.big_ok_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:50.543802+00:00
-- url     : https://prove2.me/submissions/40331e86-0263-4f49-9c16-141595b6f140

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr
import Definitions.hex_78.hex_c0.Def_BsD000
import Definitions.hex_3f.hex_94.Def_BsD001
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_03.hex_67.Thm_AesGcmDebianAll_Bs_KC_body_bs
import Theorems.hex_89.hex_d9.Thm_AesGcmDebianAll_Bs_Main_big_loop_bs

section
-- module Solutions.AesGcmDebianAllBsC.Fw.SepCore
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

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
-- module Solutions.AesGcmDebianAllBsC.Fw.Pieces
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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
-- module Solutions.AesGcmDebianAllBsC.Fw.Region
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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
-- module Solutions.AesGcmDebianAllBsC.Fw.Mem64
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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
-- module Solutions.AesGcmDebianAllBsC.Fw.Mem
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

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

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.MkS
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Int
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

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

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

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

end exec

/-! ## Flags of `cmp` -/

theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega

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

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Exec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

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
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

/-- Rewrite the current state (`mkS …`) into an equal one. -/
theorem Reach.congr {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop} (h : s' = s)
    (hr : Reach cpu p s' Q) : Reach cpu p s Q := h ▸ hr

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

/-- One step, keeping track of the loaded code. -/
theorem Reach.mkC {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) :=
    Step.exec hrun hf
  exact Reach.exec hrun hf hg (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- A store to writable memory keeps the code loaded. -/
theorem codeLoaded_of {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hc : ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a) : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hc _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Program
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

theorem text_weak : opensslDebianAesGcmAllText.weakRefs = [] := by unfold opensslDebianAesGcmAllText; rfl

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
    (opensslDebianAesGcmAllLib.text.patched pl).length = 79792 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmAllLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmAllLib.Placeable pl := h.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    opensslDebianAesGcmAllText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat + 79792 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) : 79792 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmAllText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmAllText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 79792) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmAllLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 79792 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmAllLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmAllLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmAllText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmAllText.relocAt? off = none) :
    opensslDebianAesGcmAllText.patchedWord pl off = opensslDebianAesGcmAllText.wordAt off := by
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
    (hi : i < W.length) : opensslDebianAesGcmAllText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmAllText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Reloc
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll

/-! ## Decoding by masks -/

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_adr_class (w : BitVec 32) (hK : w &&& 0x1f000000#32 = 0x10000000#32) :
    decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide), hK]
  simp

theorem decode_addimm_class (w : BitVec 32) (hK : w &&& 0x1f800000#32 = 0x11000000#32) :
    decode w = some (
      let op := AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)
      .addSubImm (RegWidth.ofBool (w.getLsbD 31)) op
        (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide), hK]
  simp

/-! ## Page arithmetic -/

theorem hi_bits32 (D : BitVec 64) (h1 : -(2^32:Int) ≤ D.toInt) (h2 : D.toInt < 2^32) :
    ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits20 (D : BitVec 64) (h1 : -(2^20:Int) ≤ D.toInt) (h2 : D.toInt < 2^20) :
    ∀ i, 20 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 20 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem pageOf_eq (x : BitVec 64) : pageOf x = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pageOf, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem pageOf_toNat (x : BitVec 64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  rw [pageOf_eq]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem lo_bits (a b : BitVec 64) : ∀ i, i < 12 → (pageOf a - pageOf b).getLsbD i = false := by
  intro i hi
  have h : (pageOf a - pageOf b).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub, pageOf_toNat, pageOf_toNat]
    have := a.isLt; have := b.isLt; omega
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize (pageOf a - pageOf b).toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

theorem page_add_lo (T : BitVec 64) : pageOf T + (T.extractLsb' 0 12).setWidth 64 = T := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, pageOf_toNat]
  simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  have := T.isLt; omega

/-! ## The patched words decode -/

theorem decode_adrp {W : BitVec 32} (hW : W &&& 0x9f000000#32 = 0x90000000#32) {Pl Tg : BitVec 64}
    (hr : AdrpInRange Pl Tg) :
    decode (adrpWord W Pl Tg) =
      some (.adr true (Reg.fromZRBits (W.extractLsb' 0 5)) (pageOf Tg - pageOf Pl)) := by
  unfold adrpWord
  have hlo := lo_bits Tg Pl
  have hhi := hi_bits32 _ hr.1 hr.2
  generalize pageOf Tg - pageOf Pl = D at hlo hhi
  have hb := fun i => (show (W.getLsbD i && (0x9f000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : adrpWordOff W D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b31 : (adrpWordOff W D).getLsbD 31 = true := by
    have := hb 31
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp_all
  have rd : (adrpWordOff W D).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have off : ((adrpWordOff W D).extractLsb' 5 19 ++
      (adrpWordOff W D).extractLsb' 29 2).signExtend 64 <<< 12 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getMsbD]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_pos rfl, off]

theorem decode_adrRelaxed (A : BitVec 32) {Pl Tg : BitVec 64} (hr : AdrInRange Pl Tg) :
    decode (adrWord (adrTemplate A) Pl Tg) =
      some (.adr false (Reg.fromZRBits (A.extractLsb' 0 5)) (Tg - Pl)) := by
  have hhi := hi_bits20 _ hr.1 hr.2
  unfold adrWord
  generalize Tg - Pl = D at hhi
  have hm : adrWordOff (adrTemplate A) D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have b31 : (adrWordOff (adrTemplate A) D).getLsbD 31 = false := by
    simp [adrWordOff, adrTemplate]
  have rd : (adrWordOff (adrTemplate A) D).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have hoff : ((adrWordOff (adrTemplate A) D).extractLsb' 5 19 ++
      (adrWordOff (adrTemplate A) D).extractLsb' 29 2).signExtend 64 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | rfl | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_neg (by decide), hoff]

theorem decode_addLo12 {W : BitVec 32} (hW : W &&& 0xffc00000#32 = 0x91000000#32) (Tg : BitVec 64) :
    decode (lo12Word 0 W Tg) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (W.extractLsb' 0 5))
        (Reg.fromSPBits (W.extractLsb' 5 5)) (Tg.extractLsb' 0 12) false) := by
  have hb := fun i => (show (W.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : lo12Word 0 W Tg &&& 0x1f800000#32 = 0x11000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b : ∀ i, 22 ≤ i → i < 32 → (lo12Word 0 W Tg).getLsbD i =
      (0x91000000#32 : BitVec 32).getLsbD i := by
    intro i h1 h2
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have imm : (lo12Word 0 W Tg).extractLsb' 10 12 = Tg.extractLsb' 0 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  have r0 : (lo12Word 0 W Tg).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 0 W Tg).extractLsb' 5 5 = W.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [decode_addimm_class _ hm, b 31 (by omega) (by omega), b 30 (by omega) (by omega),
    b 29 (by omega) (by omega), b 22 (by omega) (by omega), imm, r0, r5]
  rfl

theorem decode_nopWord : decode nopWord = some .nop := by decide

/-! ## Relocation entries of the block -/

theorem reloc_mem {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r ∈ T.relocs :=
  List.mem_of_find?_eq_some h

theorem reloc_off {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r.off = off := by
  have := List.find?_some h
  simpa using this

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 79792 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmAllPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

theorem fromZR_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromZRBits n = .gpr n := by
  simp [Reg.fromZRBits, hn]

theorem fromSP_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromSPBits n = .gpr n := by
  simp [Reg.fromSPBits, hn]

theorem upd_upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (x y : α) :
    upd (upd r i x) i y = upd r i y := by
  funext j; simp only [upd]; split <;> rfl

theorem pageOf_pc (x : BitVec 64) : x &&& 0xfffffffffffff000#64 = pageOf x := rfl

theorem ex_adr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (page : Bool)
    (d : BitVec 5) (hd : d ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr page (.gpr d) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if page then pageOf pc else pc) + off)) sp ps m v := by
  cases page <;> simp [execInstWithSvc, hd, pageOf_pc]

theorem and_1f (w : BitVec 32) : w &&& 0x1f#32 = (w.extractLsb' 0 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem shr5_and_1f (w : BitVec 32) :
    (w >>> 5) &&& 0x1f#32 = (w.extractLsb' 5 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem setWidth5_inj {a b : BitVec 5} (h : a.setWidth 32 = b.setWidth 32) : a = b := by
  have := congrArg (BitVec.setWidth 5) h
  simpa using this

theorem adrp_regs {w1 w2 : BitVec 32} {n : BitVec 5} (e12 : w1 &&& 0x1f#32 = w2 &&& 0x1f#32)
    (e51 : (w2 >>> 5) &&& 0x1f#32 = w1 &&& 0x1f#32) (ne31 : ¬ w1 &&& 0x1f#32 = 0x1f#32)
    (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧ w2.extractLsb' 0 5 = n ∧ w2.extractLsb' 5 5 = n := by
  rw [and_1f, and_1f] at e12
  rw [shr5_and_1f, and_1f] at e51
  rw [and_1f, hrd] at ne31
  refine ⟨fun e => ne31 (by rw [e]; rfl), ?_, ?_⟩
  · rw [← hrd]; exact (setWidth5_inj e12).symm
  · rw [← hrd]; exact setWidth5_inj e51

/-- `adrp xN, sym; add xN, xN, :lo12:sym` (adjacent, relaxed by the linker or not) puts
`sym + addend` into `xN`. -/
theorem adrp_add {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hg' := hg
  unfold CodeBlock.relaxableAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, ea⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0x91000000#32 := by simpa [isAddImm64Word] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, _⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, ea]
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h1]
      split
      · rename_i q1 q2 e1 e2
        cases e2
        simp [k1]
      · simp
    · simp [h4]
  have hnr2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
  have hrx : T.relaxedAt pl off = pl.relax off := by
    unfold CodeBlock.relaxedAt; rw [hg]; rfl
  have g1 : r1.kind.isGotOrTlsIe = false := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = false := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [hrx, hprev, g1, hnu, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
    rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else lo12Word 0 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [hnr2, e4, d4, hrx, g2, hnu, ht2, tt, hw2, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, if_false]
    rw [k2]; rfl
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  cases hx : pl.relax off
  · simp only [hx, Bool.false_eq_true, if_false] at f1 f2
    rw [ht1, k1] at hr1
    rw [decode_adrp cA hr1, hrd, fromZR_ne hn] at f1
    rw [decode_addLo12 cB, rd2, rn2, fromSP_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_add_imm _ _ hn hn, upd_upd, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · simp only [hx, if_true] at f1 f2
    have hr2 : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      have := (textPlaceable hP).relaxed_ok off r2 (by rw [← hrx] at hx; exact hx) h2
      rwa [tt] at this
    rw [decode_nopWord] at f1
    rw [decode_adrRelaxed _ hr2, rd2, fromZR_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel]
    exact h

/-! ## GOT accesses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Vec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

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

theorem ex_ldrq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canRead (r n + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, hc]

theorem ex_strq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n + off) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write128 (r n + off) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc]

theorem ex_stpd_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stpSimd .D64 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (sp + off) ((v a).truncate 64)).write64 (sp + off + 8#64) ((v b).truncate 64))
        v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hal, h1, h2]

end exec

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Port.Bytes
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Ops
/-! # `_bsaes_encrypt8_alt`: the vector instructions compute `VOp.run`

`lift V` is the register file `V : Nat → BitVec 128` as the machine's `BitVec 5 → BitVec 128`.
`tr i` translates a decoded vector instruction of the bit-sliced code into a `VOp`; `ex_tr` says
the instruction's execution is `VOp.run` on the lifted register file, with `pc + 4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Lane computations -/


/-! ## Execution of each shape -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movi (immb : BitVec 3) (n d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 0#4 immb 0x1c#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (rep8 (immb ++ n))) := by
  simp [execInstWithSvc, rep8]

end exec


end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Seg
/-! # `_bsaes_encrypt8_alt`: the segments as `Reach` steps -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## The scalar and load instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps m
        (AesGcmAllFw.upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, h1]

end exec

theorem Rd.at {m : Memory} {b : BitVec 64} {n : Nat} (h : Rd m b n) (k len : Nat) (hk : k + len ≤ n) :
    m.canRead (b + BitVec.ofNat 64 k) len = true := h k len hk

theorem Rd.at0 {m : Memory} {b : BitVec 64} {n : Nat} (h : Rd m b n) (len : Nat) (hk : len ≤ n) :
    m.canRead b len = true := by
  have := h 0 len (by omega); simpa using this

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Loop
/-! # `_bsaes_encrypt8_alt`: the round loop -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Arithmetic and flags -/

theorem sub1 (a : Nat) (h1 : 1 ≤ a) (h2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a - 1#64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : a - 1 < 2 ^ 64)]
  omega

/-! ## Environments -/

/-! ## The model's states at the loop's exit test -/

/-! ## The loop -/

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCOps
/-! # `_bsaes_key_convert`: step lemmas for the instruction shapes `_bsaes_encrypt8_alt` lacks

`REV32 Vd.16B` (`rv32`), `CMTST Vd.16B` (`vcmtst`), `STR Qt, [Xn], #off` and `CBNZ Xt`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## `REV32` -/

set_option maxHeartbeats 4000000 in
theorem rev32_raw (x : BitVec 128) :
    (List.foldl (fun b a => b ||| (BitVec.extractLsb' 96 32 x >>> (a * 8) &&& 255#32) <<< ((3 - a) * 8))
        (0#32) (List.range' 0 4) ++
      List.foldl (fun b a => b ||| (BitVec.extractLsb' 64 32 x >>> (a * 8) &&& 255#32) <<< ((3 - a) * 8))
        (0#32) (List.range' 0 4) ++
      List.foldl (fun b a => b ||| (BitVec.extractLsb' 32 32 x >>> (a * 8) &&& 255#32) <<< ((3 - a) * 8))
        (0#32) (List.range' 0 4) ++
      List.foldl (fun b a => b ||| (BitVec.extractLsb' 0 32 x >>> (a * 8) &&& 255#32) <<< ((3 - a) * 8))
        (0#32) (List.range' 0 4)) = rv32 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rv32, vOfBytes, List.range', List.foldl, List.range, List.range.loop, List.map, List.foldr]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]

/-! ## `CMTST` -/

/-! ## Execution -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_rev32 (n d : BitVec 5) :
    execInstWithSvc svc (.simdTwoRegMisc true true 0#2 0#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (rv32 (v n))) := by
  simp [execInstWithSvc]
  rw [rev32_raw]

theorem ex_strq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc]

theorem ex_cbnz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

end exec

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCCode
/-! # `_bsaes_key_convert`: the code (text offset 0x125a0 = 75168, 39 words) and its relocations

The function is `libcrypto-lib-bsaes-armv8.o` offsets 0xca0-0xd38; that object's text sits at
0x11900 of the library's text block, so the entry is `pl.base + 75168`. Instruction `k` is at
`A pl k`. Words 0-1 (`adrp x11; add x11`, `.rodata+0x70`) and 36-37 (`.rodata+0x60`) are
relocated against `_bsaes_consts`, the bit-sliced code's `.rodata` (`bsRo pl`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem words_length : words.length = 39 := by unfold words; rfl

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

theorem nrel1 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F + 8 ∨ F + 144 ≤ r.off)) = true := by decide +kernel

theorem nrel2 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F + 152 ∨ F + 156 ≤ r.off)) = true := by decide +kernel

theorem A4 {pl : Placement} (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

/-- Branch targets. -/
theorem br {pl : Placement} (k k' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (F + 4 * k) + off = BitVec.ofNat 64 (F + 4 * k')) :
    A pl k + off = A pl k' := by
  unfold A; rw [BitVec.add_assoc, h]

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat)
    (hk : (2 ≤ k ∧ k ≤ 35) ∨ k = 38) (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (A pl k) = some ins := by
  have hlen := words_length
  have hk' : k < words.length := by omega
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  have hr : opensslDebianAesGcmAllText.relocAt? (F + 4 * k) = none := by
    rcases hk with hk | hk
    · exact relocAt_none_of_range (len := 136) (F := F + 8) (by simpa [Nat.add_assoc] using nrel1)
        (by omega) (by omega)
    · exact relocAt_none_of_range (len := 4) (F := F + 152) (by simpa [Nat.add_assoc] using nrel2)
        (by omega) (by omega)
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F; omega, by unfold F; omega⟩ hr hd

theorem go (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : (2 ≤ k ∧ k ≤ 35) ∨ k = 38)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (ins : Instr)
    (hd : words[k]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (A pl k) r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (A pl k) r sp ps m v) Q :=
  Reach.step hrun (ft hE hC k hk ins hd) he h hg

end

/-! ## The `adrp`/`add` pairs against `_bsaes_consts` -/

theorem roBytes_length : roBytes.length = 192 := by
  unfold roBytes opensslDebianAesGcmAllPlacedData10; rfl

theorem relocA : T.relocAt? F = some { off := F, kind := .adrpHi21, sym := bsym, addend := 112 } := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relocAt?; decide +kernel
theorem relocB : T.relocAt? (F + 4) = some { off := F + 4, kind := .addLo12, sym := bsym, addend := 112 } := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relocAt?; decide +kernel
theorem relocC : T.relocAt? (F + 144) = some { off := F + 144, kind := .adrpHi21, sym := bsym, addend := 96 } := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relocAt?; decide +kernel
theorem relocD : T.relocAt? (F + 144 + 4) = some { off := F + 148, kind := .addLo12, sym := bsym, addend := 96 } := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relocAt?; decide +kernel

theorem wordA : T.wordAt F = 0x9000000b#32 := wordAt_of_slice sl 0 (by unfold words; decide)
theorem wordB : T.wordAt (F + 4) = 0x9100016b#32 := wordAt_of_slice sl 1 (by unfold words; decide)
theorem wordC : T.wordAt (F + 144) = 0x9000000b#32 := wordAt_of_slice sl 36 (by unfold words; decide)
theorem wordD : T.wordAt (F + 144 + 4) = 0x9100016b#32 := wordAt_of_slice sl 37 (by unfold words; decide)

theorem relaxA : T.relaxableAt F = true := by
  unfold CodeBlock.relaxableAt
  rw [relocA, relocB, wordA, wordB]
  decide

theorem relaxC : T.relaxableAt (F + 144) = true := by
  unfold CodeBlock.relaxableAt
  rw [relocC, relocD, wordC, wordD]
  decide

theorem bsym_none : lookup bsym opensslDebianAesGcmAllText.symbols = none := by
  unfold opensslDebianAesGcmAllText; decide +kernel

theorem targetA (pl : Placement) :
    T.target pl { off := F, kind := .adrpHi21, sym := bsym, addend := 112 } = bsRo pl + 112#64 := by
  unfold T
  simp [CodeBlock.target, CodeBlock.resolve, bsym_none, addSignedAddr, bsRo]

theorem targetC (pl : Placement) :
    T.target pl { off := F + 144, kind := .adrpHi21, sym := bsym, addend := 96 } = bsRo pl + 96#64 := by
  unfold T
  simp [CodeBlock.target, CodeBlock.resolve, bsym_none, addSignedAddr, bsRo]

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- Words 0-1: `x11 := bsRo + 0x70`. -/
theorem adrA (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (h : Reach cpu (P pl ex) (mkS s0 (A pl 2) (AesGcmAllFw.upd r 11#5 (bsRo pl + 112#64)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 0) r sp ps m v) Q := by
  have e0 : A pl 0 = pl.base + BitVec.ofNat 64 F := rfl
  rw [e0]
  refine adrp_add (placeable hE) relocA relocB relaxA wordA wordB (n := 11#5) (by decide) hrun hC ?_
  rw [targetA]
  exact h

/-- Words 36-37: `x11 := bsRo + 0x60`. -/
theorem adrC (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (h : Reach cpu (P pl ex) (mkS s0 (A pl 38) (AesGcmAllFw.upd r 11#5 (bsRo pl + 96#64)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 36) r sp ps m v) Q := by
  have e0 : A pl 36 = pl.base + BitVec.ofNat 64 (F + 144) := rfl
  rw [e0]
  refine adrp_add (placeable hE) relocC relocD relaxC wordC wordD (n := 11#5) (by decide) hrun hC ?_
  rw [targetC]
  exact h

end

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Plain.PBase
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw Sp80038D Fips197

/-! ## Stores -/

theorem w128_cells (m : Memory) (a b : BitVec 64) (v : BitVec 128)
    (h : ∀ j, j < 16 → b ≠ a + BitVec.ofNat 64 j) : (m.write128 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  have h8 : b ≠ a + 8#64 := h 8 (by omega)
  have h9 : b ≠ a + 9#64 := h 9 (by omega)
  have h10 : b ≠ a + 10#64 := h 10 (by omega)
  have h11 : b ≠ a + 11#64 := h 11 (by omega)
  have h12 : b ≠ a + 12#64 := h 12 (by omega)
  have h13 : b ≠ a + 13#64 := h 13 (by omega)
  have h14 : b ≠ a + 14#64 := h 14 (by omega)
  have h15 : b ≠ a + 15#64 := h 15 (by omega)
  simp only [Memory.write128, Memory.write64, Memory.write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

theorem wb_cells (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (∀ j, j < 16 * n → b ≠ a + BitVec.ofNat 64 j) →
      (writeBlocks m a f n).cells b = m.cells b
  | 0, _ => rfl
  | n + 1, h => by
    show (Memory.write128 _ _ _).cells b = _
    rw [w128_cells, wb_cells m a b f n (fun j hj => h j (by omega))]
    intro j hj
    rw [add_add_ofNat]; exact h _ (by omega)

/-! ## Reads -/

theorem ext_bytes16 (v w : BitVec 128)
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCMem
/-! # `_bsaes_key_convert`: memory facts and the read-only constants

* the stores of the function are `AesGcmPlain.writeBlocks` of consecutive 16-byte blocks;
* permissions, `lazyFree` bits and so `canRead`/`canWrite` are unchanged by them (the stored area
  is readable, so it was not `lazyFree`);
* the reads of `_bsaes_consts` (`bsRo pl`) that the function and its caller make. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmPlain (writeBlocks wb_cells ext_bytes16 )

/-! ## Permissions -/

section
variable {m m' : Memory}

theorem allPerm_congr (hp : ∀ a, m'.perm a = m.perm a) (f : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m'.allPerm f a n = m.allPerm f a n
  | 0, _ => rfl
  | n + 1, a => by simp only [Memory.allPerm, hp, allPerm_congr hp f n]

theorem canWrite_congr (hp : ∀ a, m'.perm a = m.perm a) (a : BitVec 64) (n : Nat) :
    m'.canWrite a n = m.canWrite a n := by
  simp only [Memory.canWrite, allPerm_congr hp]

theorem not_rx_of_canWrite {a : BitVec 64} (h : m.canWrite a 1 = true) : m.perm a ≠ some Perm.rx := by
  intro e
  simp only [Memory.canWrite, Memory.allPerm, e, Bool.and_eq_true] at h
  exact absurd h.1 (by decide)

end

/-! ## Blocks of stores -/

theorem wb_one (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    writeBlocks m a f 1 = m.write128 a (f 0) := by
  show Memory.write128 m (a + BitVec.ofNat 64 (16 * 0)) (f 0) = _
  simp

/-- Cells outside the stored blocks are unchanged. -/
theorem wb_out (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) (n : Nat)
    (h : n * 16 ≤ (b - a).toNat) : (writeBlocks m a f n).cells b = m.cells b := by
  refine wb_cells m a b f n fun j hj e => ?_
  subst e
  have : (a + BitVec.ofNat 64 j - a).toNat = j % 2 ^ 64 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp
  rw [this] at h
  have : j < 2 ^ 64 ∨ 2 ^ 64 ≤ j := by omega
  rcases this with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · have := Nat.mod_lt j (show 2 ^ 64 > 0 by omega)
    omega

/-! ## `_bsaes_consts` -/

theorem ro_read {m : Memory} {pl : Placement} (hRo : Readable m (bsRo pl) roBytes) (off : Nat)
    (hoff : off + 16 ≤ 192) (c : BitVec 128)
    (hc : ∀ j, j < 16 → c.extractLsb' (8 * j) 8 = roBytes.getD (off + j) 0#8) :
    m.read128 (bsRo pl + BitVec.ofNat 64 off) = c :=
  ext_bytes16 _ _ fun j hj => by
    rw [read128_of hRo off (by rw [roBytes_length]; omega) j hj, hc j hj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [roBytes_length]; omega)]
    rfl

section
variable {m : Memory} {pl : Placement} (hRo : Readable m (bsRo pl) roBytes)
include hRo

/-- `.rodata + 0x70` is `M0`. -/
theorem ro_M0 : m.read128 (bsRo pl + 112#64) = cM0 :=
  ro_read hRo 112 (by omega) cM0 (by unfold cM0 vOfBytes roBytes opensslDebianAesGcmAllPlacedData10; decide +kernel)

theorem ro_M0_rd : m.canRead (bsRo pl + 112#64) 16 = true :=
  canRead_slice hRo 112 16 (by rw [roBytes_length]; omega)

end

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCLoop
/-! # `_bsaes_key_convert`: the loop and the tail

The output area at `x17` is filled with 16-byte blocks: block `0` is `rv32 (C 0)`, block
`1 + 8 (i - 1) + j` is `kplane (C i) j` (`blk C`). After `k` passes of the loop the memory is
`writeBlocks m0 x17 (blk C) (1 + 8 k)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmPlain (writeBlocks wb_cells ext_bytes16 )

theorem blk_zero (C : Nat → BitVec 128) : blk C 0 = rv32 (C 0) := rfl

theorem blk_pl (C : Nat → BitVec 128) (k j : Nat) (hj : j < 8) :
    blk C (1 + 8 * k + j) = kplane (C (k + 1)) j := by
  unfold blk
  rw [if_neg (by omega), show (1 + 8 * k + j - 1) / 8 = k by omega,
    show (1 + 8 * k + j - 1) % 8 = j by omega]

theorem upd_vk {v : BitVec 5 → BitVec 128} {j d : BitVec 5} (x : BitVec 128) (hj : vk j = true)
    (hd : vk d = false) : AesGcmAllFw.upd v d x j = v j :=
  upd_ne _ _ (fun e => by subst e; rw [hj] at hd; cases hd)

theorem upd_gk {r : BitVec 5 → BitVec 64} {j d : BitVec 5} (x : BitVec 64) (hj : gk j = true)
    (hd : gk d = false) : AesGcmAllFw.upd r d x j = r j :=
  upd_ne _ _ (fun e => by subst e; rw [hj] at hd; cases hd)

/-! ## The memory during the run -/

section mem
variable {m0 : Memory} {x9 x17 : BitVec 64} {nr : Nat} {C : Nat → BitVec 128}

theorem MI.code (h : MI m0 x9 x17 nr C) {p : Program} (hC : p.CodeLoaded m0) (n : Nat)
    (hn : n ≤ 1 + 8 * (nr - 1)) (f : Nat → BitVec 128) : p.CodeLoaded (writeBlocks m0 x17 f n) := by
  refine codeLoaded_of hC fun a ha => wb_out m0 x17 a f n ?_
  by_contra hlt
  have hw := h.w17 (a - x17).toNat 1 (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hw
  exact not_rx_of_canWrite hw ha

end mem

theorem sub1' (c : Nat) (h : c + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (c + 1) - (1#12).zeroExtend 64 = BitVec.ofNat 64 c := by
  rw [show (1#12).zeroExtend 64 = (1#64 : BitVec 64) from rfl, E8.sub1 (c + 1) (by omega) h]
  rfl

/-! ## The loop -/

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- The tail: `rev32 v15`, `x11 := .rodata + 0x60`, `ret`. -/
theorem tail (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas E8.fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop}
    (h : Reach cpu (P pl ex) (mkS s0 (r 30#5) (AesGcmAllFw.upd r 11#5 (kcX11 pl)) sp ps m
      (AesGcmAllFw.upd v 15#5 (rv32 (v 15#5)))) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 35) r sp ps m v) Q := by
  refine go hE hrun hC (k := 35) (by omega) _ (by decide +kernel) (ex_rev32 15#5 15#5) ?_
  rw [A4]
  refine adrC hE hrun hC ?_
  refine go hE hrun hC (k := 38) (by omega) _ (by decide +kernel) ex_ret ?_
  simp only [upd_apply]
  exact h

/-- From the loop head after `k` passes (`c + 1` left), the function returns. -/
theorem loop (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas E8.fbits cpu) {m0 : Memory} {x9 x17 : BitVec 64} {nr : Nat}
    {C : Nat → BitVec 128} (hM : MI m0 x9 x17 nr C) (hC0 : (P pl ex).CodeLoaded m0)
    {sp : BitVec 64} {r0 : BitVec 5 → BitVec 64} {V0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hfin : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128),
      r 9#5 = x9 + BitVec.ofNat 64 (16 * (nr + 1)) → r 10#5 = 0#64 → r 11#5 = kcX11 pl →
      r 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * (nr - 1))) →
      (∀ j, gk j = true → r j = r0 j) →
      v 15#5 = rv32 (C nr) → v 7#5 = rep8 0x63#8 → (∀ j, vk j = true → v j = V0 j) →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) r sp ps (writeBlocks m0 x17 (blk C) (1 + 8 * (nr - 1))) v) Q) :
    ∀ (c k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128),
      k + c + 1 = nr - 1 →
      r 9#5 = x9 + BitVec.ofNat 64 (16 * (k + 2)) → r 10#5 = BitVec.ofNat 64 (c + 1) →
      r 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * k)) →
      (∀ j, gk j = true → r j = r0 j) → VI V0 v (C (k + 1)) →
      Reach cpu (P pl ex) (mkS s0 (A pl 20) r sp ps (writeBlocks m0 x17 (blk C) (1 + 8 * k)) v) Q := by
  have hb := hM.bound
  intro c
  induction c with
  | zero =>
    intro k r ps v hk h9 h10 h17 hr hv
    refine body_bs hE hrun hcpu hM hC0 0 k r ps v hk h9 h10 h17 hr hv (fun r' v' g9 g10 g17 gr gv => ?_)
    have hC : (P pl ex).CodeLoaded (writeBlocks m0 x17 (blk C) (1 + 8 * (k + 1))) :=
      hM.code hC0 _ (by omega) _
    refine go hE hrun hC (k := 34) (by omega) _ (by decide +kernel) (ex_cbnz 10#5 (by decide) 0xffffffffffffffc8#64) ?_
    rw [g10, if_pos rfl, A4]
    refine tail hE hrun hcpu hC ?_
    have e1 : k + 1 + 2 = nr + 1 := by omega
    have e2 : 1 + 8 * (k + 1) = 1 + 8 * (nr - 1) := by omega
    have e3 : k + 1 + 1 = nr := by omega
    rw [e1] at g9
    rw [e2] at g17 ⊢
    rw [e3] at gv
    rw [gr 30#5 (by decide)]
    refine hfin _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact g9
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [g10]
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact g17
    · intro j hj
      simp (disch := decide) only [upd_gk _ hj]
      exact gr j hj
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [gv.v15]
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact gv.v7
    · intro j hj
      simp (disch := decide) only [upd_vk _ hj]
      exact gv.keep j hj
  | succ c ih =>
    intro k r ps v hk h9 h10 h17 hr hv
    refine body_bs hE hrun hcpu hM hC0 (c + 1) k r ps v hk h9 h10 h17 hr hv
      (fun r' v' g9 g10 g17 gr gv => ?_)
    have hC : (P pl ex).CodeLoaded (writeBlocks m0 x17 (blk C) (1 + 8 * (k + 1))) :=
      hM.code hC0 _ (by omega) _
    refine go hE hrun hC (k := 34) (by omega) _ (by decide +kernel) (ex_cbnz 10#5 (by decide) 0xffffffffffffffc8#64) ?_
    have hne : BitVec.ofNat 64 (c + 1) ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega)] at this
      simp at this
    rw [g10, if_neg hne, br 34 20 _ (by decide)]
    exact ih (k + 1) r' ps v' (by omega) g9 g10 g17 gr gv

end

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCRo
/-! # `_bsaes_consts` is among the library's read-only data: `roData pl` gives `Readable` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem sepAll_snoc (x : SepProp) : ∀ (l : List SepProp), l ≠ [] → sepAll (l ++ [x]) = x ∗ sepAll l
  | [], h => absurd rfl h
  | [a], _ => by show a ∗ x = x ∗ a; ac_rfl
  | a :: b :: t, _ => by
    have ih := sepAll_snoc x (b :: t) (by simp)
    show a ∗ sepAll (b :: t ++ [x]) = x ∗ (a ∗ sepAll (b :: t))
    rw [ih]; ac_rfl

theorem roData_bs (pl : Placement) : ∃ R : SepProp, roData pl = (bsRo pl ↦ᵣ roBytes) ∗ R := by
  have h : opensslDebianAesGcmAllLib.data = opensslDebianAesGcmAllData := by
    unfold opensslDebianAesGcmAllLib; rfl
  have hd : opensslDebianAesGcmAllData = opensslDebianAesGcmAllData.take 10 ++
      [opensslDebianAesGcmAllData[10]] := by decide +kernel
  have hro : opensslDebianAesGcmAllData[10].readOnly = true := by decide +kernel
  have hne : (opensslDebianAesGcmAllData.take 10).filter (·.readOnly) ≠ [] := by decide +kernel
  refine ⟨sepAll (((opensslDebianAesGcmAllData.take 10).filter (·.readOnly)).map fun d =>
    pl.ρ d.sym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl d), ?_⟩
  unfold roData
  rw [h]
  conv_lhs => rw [hd]
  simp only [List.filter_append, List.filter_cons, hro, if_true, List.filter_nil, List.map_append,
    List.map_cons, List.map_nil]
  rw [sepAll_snoc _ _ (by simpa using hne)]
  rfl

/-- The constants of the bit-sliced code are readable wherever the library's read-only data is. -/
theorem readable_bsRo {pl : Placement} {m : Memory} {F : SepProp} (h : m ⊨ roData pl ∗ F) :
    Readable m (bsRo pl) roBytes := by
  obtain ⟨R, hR⟩ := roData_bs pl
  rw [hR, show ((bsRo pl ↦ᵣ roBytes) ∗ R) ∗ F = (bsRo pl ↦ᵣ roBytes) ∗ (R ∗ F) by ac_rfl] at h
  exact readable_of_ro h

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCRun
/-! # `_bsaes_key_convert` converts the key schedule

`kc_reach`: from the entry of `_bsaes_key_convert` (text offset 0x125a0 = 75168 of the library's
text block, i.e. offset 0xca0 of `libcrypto-lib-bsaes-armv8.o`), with `x10 = nr ≥ 2`, `x9`
pointing to the `16 (nr + 1)` readable bytes of a C key schedule (round keys `C i` at `x9 + 16 i`),
`x17` pointing to `16 + 128 (nr - 1)` readable and writable bytes disjoint from the key schedule
and from `_bsaes_consts` (the bit-sliced code's `.rodata`, `bsRo pl`, present as `roBytes`), the
function returns (`ret` to `x30`) with
* the area at `x17` holding `rv32 (C 0)` and then, for rounds `i = 1 … nr - 1`, the eight planes
  `kplane (C i) j`; memory outside the area unchanged, permissions unchanged, code loaded;
* `x9` advanced by `16 (nr + 1)`, `x10 = 0`, `x11 = kcX11 pl` (`.rodata + 0x60`; see `kc_sr`,
  `kc_srm0`, `kc_m0sr` for the constants around it), `x17` advanced by `16 + 128 (nr - 1)`, the
  other general registers and `sp` unchanged;
* `v15 = rv32 (C nr)`, `v7 = rep8 0x63`, `v2`-`v6` and `v8`-`v14` unchanged; flags arbitrary. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmPlain (writeBlocks wb_cells ext_bytes16 )

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- Instructions 0-19: from the entry to the loop head. -/
theorem entry (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas E8.fbits cpu) {m0 : Memory} {x9 x17 : BitVec 64} {nr : Nat}
    {C : Nat → BitVec 128} (hM : MI m0 x9 x17 nr C) (hC0 : (P pl ex).CodeLoaded m0)
    (hRo : Readable m0 (bsRo pl) roBytes)
    {sp : BitVec 64} {ps : PState} {r0 : BitVec 5 → BitVec 64} {V0 : BitVec 5 → BitVec 128}
    {Q : State → Prop} (h9 : r0 9#5 = x9) (h10 : r0 10#5 = BitVec.ofNat 64 nr) (h17 : r0 17#5 = x17)
    (hfin : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128),
      r 9#5 = x9 + BitVec.ofNat 64 (16 * (nr + 1)) → r 10#5 = 0#64 → r 11#5 = kcX11 pl →
      r 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * (nr - 1))) →
      (∀ j, gk j = true → r j = r0 j) →
      v 15#5 = rv32 (C nr) → v 7#5 = rep8 0x63#8 → (∀ j, vk j = true → v j = V0 j) →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) r sp ps (writeBlocks m0 x17 (blk C) (1 + 8 * (nr - 1))) v) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 0) r0 sp ps m0 V0) Q := by
  have hb := hM.bound
  have h2 := hM.two
  have hw0 : m0.canWrite x17 16 = true := by have := hM.w17 0 16 (by omega); simpa using this
  have hk0 : m0.read128 x9 = C 0 := by have := hM.key 0 (by omega); simpa using this
  refine adrA hE hrun hC0 ?_
  refine go hE hrun hC0 (k := 2) (by omega) _ (by decide +kernel)
    (E8.ex_ldrq_post 0#5 9#5 (by decide) 16#64
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [h9]; exact hM.r9.at0 16 (by omega))) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 3) (by omega) _ (by decide +kernel)
    (ex_ldrq_off 1#5 11#5 (by decide) 0#64
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [BitVec.add_zero]; exact ro_M0_rd hRo)) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 4) (by omega) _ (by decide +kernel)
    (E8.ex_ldrq_post 15#5 9#5 (by decide) 16#64
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [h9]; exact hM.r9.at 16 16 (by omega))) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 5) (by omega) _ (by decide +kernel) (E8.ex_movi 3#3 3#5 7#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 6) (by omega) _ (by decide +kernel) (E8.ex_movi 0#3 1#5 16#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 7) (by omega) _ (by decide +kernel) (E8.ex_movi 0#3 2#5 17#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 8) (by omega) _ (by decide +kernel) (E8.ex_movi 0#3 4#5 18#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 9) (by omega) _ (by decide +kernel) (E8.ex_movi 0#3 8#5 19#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 10) (by omega) _ (by decide +kernel) (E8.ex_movi 0#3 16#5 20#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 11) (by omega) _ (by decide +kernel) (E8.ex_movi 1#3 0#5 21#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 12) (by omega) _ (by decide +kernel) (E8.ex_movi 2#3 0#5 22#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 13) (by omega) _ (by decide +kernel) (E8.ex_movi 4#3 0#5 23#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 14) (by omega) _ (by decide +kernel) (ex_rev32 0#5 0#5) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 15) (by omega) _ (by decide +kernel)
    (ex_sub_imm 10#5 10#5 (by decide) (by decide) 1#12) ?_
  rw [A4]
  refine go hE hrun hC0 (k := 16) (by omega) _ (by decide +kernel)
    (ex_strq_post 0#5 17#5 (by decide) 16#64
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [h17]; exact hw0)) ?_
  rw [A4]
  have hC1 : (P pl ex).CodeLoaded (writeBlocks m0 x17 (blk C) (1 + 8 * 0)) :=
    hM.code hC0 _ (by omega) _
  have em : m0.write128 x17 (rv32 (C 0)) = writeBlocks m0 x17 (blk C) (1 + 8 * 0) := by
    rw [show 1 + 8 * 0 = 1 from rfl, wb_one]; rfl
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  rw [h9, h17, hk0, em]
  refine go hE hrun hC1 (k := 17) (by omega) _ (by decide +kernel) ex_nop ?_
  rw [A4]
  refine go hE hrun hC1 (k := 18) (by omega) _ (by decide +kernel) ex_nop ?_
  rw [A4]
  refine go hE hrun hC1 (k := 19) (by omega) _ (by decide +kernel) ex_nop ?_
  rw [A4]
  refine loop hE hrun hcpu hM hC0 hfin (nr - 2) 0 _ _ _ (by omega) ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [BitVec.add_assoc]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [h10, show nr = nr - 2 + 1 + 1 by omega, sub1' _ (by omega)]
    congr 1
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; try rfl
  · intro j hj
    simp (disch := decide) only [upd_gk _ hj]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [BitVec.add_zero]; exact ro_M0 hRo
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    exact hM.key 1 (by omega)
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rfl
  · intro j hj
    simp (disch := decide) only [upd_vk _ hj]

end

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

/-! ## `vOfBytes`, `rv32`, `vcmtst`, `leBytes` -/

theorem getLsbD_vOfBytes (l : List (BitVec 8)) (q s : Nat) (hs : s < 8) (hq : 8 * q + s < 128) :
    (vOfBytes l).getLsbD (8 * q + s) = (l.getD q 0).getLsbD s := by
  induction l generalizing q with
  | nil => simp [vOfBytes]
  | cons b l ih =>
    simp only [vOfBytes, List.foldr_cons] at ih ⊢
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases q with
    | zero => simp [hs, show s < 128 by omega]
    | succ q =>
      have h1 : 8 * (q + 1) + s - 8 = 8 * q + s := by omega
      rw [h1, ih q (by omega)]
      simp [show ¬ 8 * (q + 1) + s < 8 by omega, hq,
        BitVec.getLsbD_of_ge b (8 * (q + 1) + s) (by omega)]

/-! ## Byte lists -/

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainMem
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: reads from the key area and from `_bsaes_consts` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

/-! ## Lists of uniform blocks -/

theorem fmL_length {α : Type} (L : Nat) (f : Nat → List α) (n : Nat)
    (hf : ∀ i < n, (f i).length = L) : ((List.range n).flatMap f).length = L * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => hf i (by omega))]
    simp [hf n (by omega)]; rw [Nat.mul_succ]

theorem bytesOf_length (v : BitVec 128) : (bytesOf v).length = 16 := by simp [leBytes]

theorem planes_length (nr : Nat) (C : Nat → BitVec 128) : (planes nr C).length = 128 * (nr - 1) := by
  unfold planes
  rw [fmL_length 128 _ _ fun i _ => by rw [fmL_length 16 _ _ fun j _ => bytesOf_length _]]

/-- A `read128` inside readable bytes, as the vector whose bytes they are. -/
theorem read_vec {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (w : BitVec 128)
    (hw : ∀ t, t < 16 → bs[off + t]? = (bytesOf w)[t]?) :
    m.read128 (a + BitVec.ofNat 64 off) = w := by
  refine AesGcmPort.eq_of_bytes fun t ht => ?_
  have ht' : t < 16 := by omega
  unfold AesGcmPort.byte
  rw [read128_of h off hn t ht']
  have := hw t ht'
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [bytesOf_length]; omega)]
    at this
  rw [Option.some.inj this]
  simp [leBytes]

theorem rd_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : E8.Rd m (a + BitVec.ofNat 64 off) n := by
  intro k len hk
  rw [add_add_ofNat]
  exact canRead_slice h _ _ (by omega)

/-! ## `_bsaes_consts` -/

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE2
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: `_bsaes_key_convert` in separation logic

`kc_reach_pf`: the proved `KC.kc_reach` (as `KC.kc_reach_wb`, with the final memory the
`writeBlocks` of the run) restated with the key area owned at `x17`, the key schedule at `x9` and
the library's read-only data framed beside it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmPlain (writeBlocks)

/-- `kc_reach`, with the final memory exhibited: the `writeBlocks` of the converted blocks. -/
theorem kc_reach_wb {cpu : Arm64.V2.Cpu} (hcpu : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hC : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 75168)
    {nr : Nat} (hnr2 : 2 ≤ nr) (hnr : nr < 2 ^ 32) (hx10 : s.regs.regs 10#5 = BitVec.ofNat 64 nr)
    {C : Nat → BitVec 128}
    (hR9 : E8.Rd s.mem (s.regs.regs 9#5) (16 * (nr + 1)))
    (hK : ∀ i, i ≤ nr → s.mem.read128 (s.regs.regs 9#5 + BitVec.ofNat 64 (16 * i)) = C i)
    (hR17 : E8.Rd s.mem (s.regs.regs 17#5) (16 + 128 * (nr - 1)))
    (hW17 : Wr s.mem (s.regs.regs 17#5) (16 + 128 * (nr - 1)))
    (hD9 : ∀ i, i < 16 * (nr + 1) → ∀ t, t < 16 + 128 * (nr - 1) →
      s.regs.regs 9#5 + BitVec.ofNat 64 i ≠ s.regs.regs 17#5 + BitVec.ofNat 64 t)
    (hRo : Readable s.mem (bsRo pl) roBytes)
    (h : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (V : BitVec 5 → BitVec 128),
      r 11#5 = kcX11 pl → r 17#5 = s.regs.regs 17#5 + BitVec.ofNat 64 (16 + 128 * (nr - 1)) →
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 17#5 → r j = s.regs.regs j) →
      V 15#5 = rv32 (C nr) → V 7#5 = rep8 0x63#8 →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 14 → V j = s.vregs.regs j) →
      (P pl ex).CodeLoaded (writeBlocks s.mem (s.regs.regs 17#5) (blk C) (1 + 8 * (nr - 1))) →
      Reach cpu (P pl ex) (mkS s (s.regs.regs 30#5) r s.sp ps
        (writeBlocks s.mem (s.regs.regs 17#5) (blk C) (1 + 8 * (nr - 1))) V) Q) :
    Reach cpu (P pl ex) s Q := by
  have hcpu' : CpuHas E8.fbits cpu := hcpu
  have eL : 16 * (1 + 8 * (nr - 1)) = 16 + 128 * (nr - 1) := by omega
  have hM : MI s.mem (s.regs.regs 9#5) (s.regs.regs 17#5) nr C :=
    ⟨hnr, hnr2, hR9, hK, eL ▸ hR17, eL ▸ hW17, eL ▸ hD9⟩
  have e : mkS s (A pl 0) s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := by
    rw [show A pl 0 = s.pc from hpc.symm]; rfl
  refine Reach.congr e ?_
  refine entry hE hrun hcpu' hM hC hRo rfl hx10 rfl ?_
  intro r ps v _ _ g11 g17 gr gv15 gv7 gvk
  refine h r ps v g11 (by rw [g17, eL]) ?_ gv15 gv7 ?_ (hM.code hC _ le_rfl _)
  · intro j a b c d
    exact gr j (by simp [gk, a, b, c, d])
  · intro j h1 h2
    exact gvk j (by simp only [vk]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)

end AesGcmDebianAll.Bs.KC

namespace AesGcmDebianAll.Bs.Main.E2

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian
open AesGcmPlain (writeBlocks)

variable {cpu : V2.Cpu}

/-! ## Heaps -/

theorem bytesIn_some {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap}
    (hh : (bytesIn ro a bs).holds h) (j : Nat) (hj : j < bs.length) :
    (h.phys (a + BitVec.ofNat 64 j)).isSome = true := by
  unfold bytesIn at hh
  cases ro
  · simp [bytes_phys hh j hj]
  · simp [bytesRO_phys hh j hj]

theorem union_some_left {h1 h2 : Heap} {x : BitVec 64} (h : (h1.phys x).isSome = true) :
    ((h1.union h2).phys x).isSome = true := by
  simp only [Heap.union]
  rcases e : h1.phys x with _ | c
  · simp [e] at h
  · simp

/-- Owned bytes are apart from any bytes a separate assertion holds. -/
theorem ne_of_sep {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {P F : SepProp}
    (hm : m ⊨ (a ↦ₛ bs) ∗ P ∗ F) {b : BitVec 64} {n : Nat}
    (hP : ∀ h : Heap, P.holds h → ∀ i, i < n → (h.phys (b + BitVec.ofNat 64 i)).isSome = true) :
    ∀ i, i < n → ∀ t, t < bs.length → b + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 t := by
  intro i hi t ht e
  obtain ⟨h, hh, -⟩ := hm
  obtain ⟨h1, h2, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨k1, k2, -, rfl, hk1, -⟩ := SepProp.holds_sepConj_iff.mp hq
  have c1 := bytes_phys hp t ht
  have c2 := union_some_left (h2 := k2) (hP k1 hk1 i hi)
  rw [e] at c2
  rcases hd.1 (a + BitVec.ofNat 64 t) with z | z | ⟨b', z1, -⟩
  · rw [c1] at z; cases z
  · rw [z] at c2; cases c2
  · rw [c1] at z1; cases z1

/-! ## Blocks of stores in separation logic -/

theorem blocks_succ (f : Nat → BitVec 128) (n : Nat) :
    blocks f (n + 1) = blocks f n ++ bytesOf (f n) := by
  simp [blocks, List.range_succ, List.flatMap_append]

theorem blocks_length (f : Nat → BitVec 128) : ∀ n, (blocks f n).length = 16 * n
  | 0 => rfl
  | n + 1 => by rw [blocks_succ, List.length_append, blocks_length f n, bytesOf_length]; omega

theorem sat_wb {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (f : Nat → BitVec 128) :
    ∀ n, 16 * n ≤ bs.length →
      writeBlocks m a f n ⊨ (a ↦ₛ (blocks f n ++ bs.drop (16 * n))) ∗ F
  | 0, _ => by show m ⊨ _; simpa [blocks] using hs
  | n + 1, hn => by
    have ih := sat_wb hs f n (by omega)
    have hl : (blocks f n ++ bs.drop (16 * n)).length = bs.length := by
      rw [List.length_append, blocks_length, List.length_drop]; omega
    have := (sat_write128 ih (16 * n) (by omega) (f n)).2
    show (writeBlocks m a f n).write128 (a + BitVec.ofNat 64 (16 * n)) (f n) ⊨ _
    have e : splice (blocks f n ++ bs.drop (16 * n)) (16 * n) (leBytes 16 (f n)) =
        blocks f (n + 1) ++ bs.drop (16 * (n + 1)) := by
      unfold splice
      have l1 : (blocks f n).length = 16 * n := blocks_length f n
      rw [List.take_left' l1, blocks_succ, leBytes_length, List.drop_append, l1,
        List.drop_of_length_le (show (blocks f n).length ≤ 16 * n + 16 by omega), List.nil_append,
        List.drop_drop, show 16 * n + (16 * n + 16 - 16 * n) = 16 * (n + 1) by omega]
    rw [e] at this
    exact this

theorem blocks_add (f : Nat → BitVec 128) (n : Nat) : ∀ k,
    blocks f (n + k) = blocks f n ++ (List.range k).flatMap fun j => bytesOf (f (n + j))
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, blocks_succ, blocks_add f n k, List.range_succ, List.flatMap_append]
    simp [List.append_assoc]

theorem blocks_kc (C : Nat → BitVec 128) : ∀ k,
    blocks (KC.blk C) (1 + 8 * k) = bytesOf (rv32 (C 0)) ++
      (List.range k).flatMap fun i => (List.range 8).flatMap fun j => bytesOf (kplane (C (i + 1)) j)
  | 0 => by simp [blocks, KC.blk_zero]
  | k + 1 => by
    rw [show 1 + 8 * (k + 1) = 1 + 8 * k + 8 by omega, blocks_add, blocks_kc C k, List.range_succ (n := k),
      List.flatMap_append, List.append_assoc]
    congr 2
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.flatMap_congr fun j hj => ?_
    rw [KC.blk_pl C k j (List.mem_range.mp hj)]

theorem blocks_kcImage (nr : Nat) (C : Nat → BitVec 128) :
    blocks (KC.blk C) (1 + 8 * (nr - 1)) = kcImage nr C := by
  rw [blocks_kc]; rfl

/-! ## Reads -/

theorem bytesOf_vOfBytes_get (l : List (BitVec 8)) (hl : l.length = 16) (t : Nat) (ht : t < 16) :
    (bytesOf (vOfBytes l))[t]? = l[t]? := by
  rw [List.getElem?_eq_getElem (by rw [bytesOf_length]; exact ht), List.getElem?_eq_getElem (by omega)]
  congr 1
  rw [leBytes_getElem]
  apply BitVec.eq_of_getLsbD_eq
  intro s hs
  rw [BitVec.getLsbD_extractLsb']
  simp only [hs, decide_true, Bool.true_and]
  rw [getLsbD_vOfBytes l t s hs (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem read_ksC {m : Memory} {a : BitVec 64} {kb : List (BitVec 8)} (h : Readable m a kb) (i : Nat)
    (hi : 16 * i + 16 ≤ kb.length) : m.read128 (a + BitVec.ofNat 64 (16 * i)) = ksC kb i := by
  refine read_vec h (16 * i) hi _ fun t ht => ?_
  rw [ksC, bytesOf_vOfBytes_get _ (by simp; omega) t ht]
  simp [ht]

/-! ## `_bsaes_key_convert` -/

/-- `_bsaes_key_convert` in separation logic. -/
theorem kc_reach_pf (hcpu : CpuHas Bits cpu) {pl : Placement}
    {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hC : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 KCoff)
    {nr : Nat} (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (hx10 : s.regs.regs 10#5 = BitVec.ofNat 64 nr)
    {ro : Bool} {kb old : List (BitVec 8)} {G : SepProp} (hkb : 16 * (nr + 1) ≤ kb.length)
    (hold : 16 + 128 * (nr - 1) ≤ old.length)
    (hm : s.mem ⊨ (s.regs.regs 17#5 ↦ₛ old) ∗ bytesIn ro (s.regs.regs 9#5) kb ∗ roData pl ∗ G)
    (h : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128),
      r 11#5 = cst pl + 96#64 →
      r 17#5 = s.regs.regs 17#5 + BitVec.ofNat 64 (16 + 128 * (nr - 1)) →
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 17#5 → r j = s.regs.regs j) →
      v 7#5 = rep8 0x63#8 → v 15#5 = rv32 (ksC kb nr) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 15 → v j = s.vregs.regs j) →
      (m ⊨ (s.regs.regs 17#5 ↦ₛ (kcImage nr (ksC kb) ++ old.drop (16 + 128 * (nr - 1)))) ∗
        bytesIn ro (s.regs.regs 9#5) kb ∗ roData pl ∗ G) →
      (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS s (s.regs.regs 30#5) r s.sp ps m v) Q) :
    Reach cpu (P pl ex) s Q := by
  have hRk : Readable s.mem (s.regs.regs 9#5) kb :=
    readable_of_bytesIn (F := (s.regs.regs 17#5 ↦ₛ old) ∗ roData pl ∗ G)
      (Satisfies.of_eq hm (by ac_rfl))
  have hRo : Readable s.mem (KC.bsRo pl) KC.roBytes :=
    KC.readable_bsRo (F := (s.regs.regs 17#5 ↦ₛ old) ∗ bytesIn ro (s.regs.regs 9#5) kb ∗ G)
      (Satisfies.of_eq hm (by ac_rfl))
  have hRw : Readable s.mem (s.regs.regs 17#5) old := readable_of_rw hm
  have hm' : s.mem ⊨ (s.regs.regs 17#5 ↦ₛ old) ∗ roData pl ∗ (bytesIn ro (s.regs.regs 9#5) kb ∗ G) :=
    Satisfies.of_eq hm (by ac_rfl)
  refine KC.kc_reach_wb hcpu hE hrun hC hpc (nr := nr) (by omega) (by omega) hx10 (C := ksC kb)
    (by simpa using rd_of hRk 0 (16 * (nr + 1)) (by omega))
    (fun i hi => read_ksC hRk i (by omega))
    (by simpa using rd_of hRw 0 (16 + 128 * (nr - 1)) (by omega))
    ?_ ?_ hRo ?_
  · intro k len hk
    refine canWrite_of fun i hi => ?_
    rw [add_add_ofNat]
    exact (sat_bytes_read hm (k + i) (by omega)).2.1
  · intro i hi t ht
    exact ne_of_sep hm (fun h hh i hi => bytesIn_some hh i (by omega)) i hi t (by omega)
  intro r ps V g11 g17 gr gv15 gv7 gvk hC'
  have hw := sat_wb hm (KC.blk (ksC kb)) (1 + 8 * (nr - 1)) (by omega)
  rw [blocks_kcImage, show 16 * (1 + 8 * (nr - 1)) = 16 + 128 * (nr - 1) by omega] at hw
  exact h r ps _ V g11 g17 gr gv7 gv15 (fun j a b => gvk j a (by omega)) hw hC'

end AesGcmDebianAll.Bs.Main.E2
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainCode
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the code (text offset 76192, 151 words) and fetches

Generated from the library's placed code (`opensslDebianAesGcmAllPlacedCode`). Word `k` is at
`Af pl (4 * k)`; word 133 (`0x12b4`) is the `bl AES_encrypt` with its `CALL26` relocation, the
only relocation of the function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem words_length : words.length = 151 := by unfold words; rfl

theorem sl : Slice F0 words := by
  unfold Slice words F0
  decide +kernel

theorem nrel1 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F0 ∨ F0 + 532 ≤ r.off)) = true := by decide +kernel

theorem nrel2 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F0 + 536 ∨ F0 + 604 ≤ r.off)) = true := by decide +kernel

theorem Af4 (pl : Placement) (k : Nat) : Af pl k + 4#64 = Af pl (k + 4) := by
  unfold Af; rw [pc4]; rfl

section
variable {pl : Placement} {ex : String → Option (State → State)}

/-- Fetch of word `k ≠ 133` of the function. -/
theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat)
    (hk : k < 151) (hk' : k ≠ 133) (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (Af pl (4 * k)) = some ins := by
  have hlen := words_length
  have hk2 : k < words.length := by omega
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk2
  rw [hw] at hd
  have hr : opensslDebianAesGcmAllText.relocAt? (F0 + 4 * k) = none := by
    by_cases h : k < 133
    · exact relocAt_none_of_range (len := 532) nrel1 (by omega) (by omega)
    · exact relocAt_none_of_range (F := F0 + 536) (len := 68) (by simpa using nrel2) (by omega)
        (by omega)
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F0; omega, by unfold F0; omega⟩ hr hd

end

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE3
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: step lemmas for the 8-block entry, setup and loop head

`ADD Vd.4S`, `MOVI Vd.4S, #1`, `MOV sp, Xn`, `SUB Xd, Xn, Xm, LSL #k`, `LDR Wt, [Xn, #off]`,
`LDR/STR Qt, [sp, #off]`, and the lane arithmetic of the counters (`addTop`, `lane`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main.E

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_add4s (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 m' 0x10#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (add4s (v n) (v m'))) := by
  simp [execInstWithSvc, add4s]

theorem ex_movi4s1 :
    execInstWithSvc svc (.simdImmShift true false 0#4 0#3 0#5 1#5 8#5) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (AesGcmAllFw.upd v 8#5 0x00000001000000010000000100000001#128) := by
  simp [execInstWithSvc]

theorem ex_mov_sp (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubImm .W64 .ADD .sp (.gpr n) 0#12 false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (r n) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hn]

theorem ex_sub_lsl (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r d (r n - shift64 (r k) .LSL amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_sub, hd, hn, hk]

/-- `LDR Wt, [Xn, #off]`. -/
theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

/-- `STR Qt, [sp, #off]`. -/
theorem ex_strq_sp (t : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hc : m.canWrite (sp + off) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write128 (sp + off) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hal, hc]

/-- `LDR Qt, [sp, #off]`. -/
theorem ex_ldrq_sp (t : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hc : m.canRead (sp + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v t (m.read128 (sp + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hal, hc]

end exec

/-! ## Lanes -/

theorem add4s_eq (a b : BitVec 128) : add4s a b =
    (a.extractLsb' 96 32 + b.extractLsb' 96 32) ++ (a.extractLsb' 64 32 + b.extractLsb' 64 32) ++
      (a.extractLsb' 32 32 + b.extractLsb' 32 32) ++ (a.extractLsb' 0 32 + b.extractLsb' 0 32) := by
  have r : add4s a b = 0#128 |||
      ((((a >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (0 * 32)) |||
      ((((a >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (1 * 32)) |||
      ((((a >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (2 * 32)) |||
      ((((a >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) := by
    simp [add4s, zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      List.range']
  have lane : ∀ (x : BitVec 128) (s : Nat),
      ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
    intro x s
    rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]
  have add : ∀ x y : BitVec 32,
      (x.setWidth 128 + y.setWidth 128) &&& 4294967295#128 = (x + y).setWidth 128 := by
    intro x y
    rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (2 ^ 32 - 1) % 2 ^ 128 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have := x.isLt; have := y.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  rw [r]
  simp only [show (1#128 <<< 32) - 1#128 = 4294967295#128 by decide, Nat.zero_mul, Nat.one_mul,
    Nat.reduceMul, lane, add]
  generalize a.extractLsb' 0 32 + b.extractLsb' 0 32 = w0
  generalize a.extractLsb' 32 32 + b.extractLsb' 32 32 = w1
  generalize a.extractLsb' 64 32 + b.extractLsb' 64 32 = w2
  generalize a.extractLsb' 96 32 + b.extractLsb' 96 32 = w3
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_zero]
  by_cases h1 : i < 32
  · simp [h1, show i < 64 by omega, show i < 96 by omega, hi']
  by_cases h2 : i < 64
  · simp [h1, h2, hi', show i - 32 < 32 by omega, show i - 32 < 128 by omega, show ¬ 96 ≤ i by omega,
      show ¬ 64 ≤ i by omega, BitVec.getLsbD_of_ge w0 i (by omega)]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, hi', show ¬ i - 32 < 32 by omega, show i - 32 - 32 < 32 by omega,
      show i - 32 - 32 = i - 64 by omega, show ¬ 96 ≤ i by omega, show ¬ 32 ≤ i - 64 by omega,
      show i - 32 < 128 by omega, show i - 64 < 128 by omega,
      BitVec.getLsbD_of_ge w1 (i-32) (by omega), BitVec.getLsbD_of_ge w0 i (by omega)]
  · simp [h1, h2, h3, hi', show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega,
      show i - 32 - 32 - 32 = i - 96 by omega, show i - 32 < 128 by omega, show i - 64 < 128 by omega,
      show i - 96 < 128 by omega, BitVec.getLsbD_of_ge w1 (i-32) (by omega),
      BitVec.getLsbD_of_ge w0 i (by omega), BitVec.getLsbD_of_ge w2 (i-64) (by omega)]

theorem lane_app (j : Nat) (hj : j < 2 ^ 32) : lane j = BitVec.ofNat 32 j ++ 0#96 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  simp only [lane, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.or_zero, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega), Nat.zero_mod, Nat.or_zero]

theorem app_hi (x : BitVec 32) : (x ++ 0#96).extractLsb' 96 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem app_lo (x : BitVec 32) (s : Nat) (hs : s + 32 ≤ 96) : (x ++ 0#96).extractLsb' s 32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show s + i < 96 by omega]

theorem ext96 (v : BitVec 128) :
    v.extractLsb' 64 32 ++ v.extractLsb' 32 32 ++ v.extractLsb' 0 32 = v.extractLsb' 0 96 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 32
  · simp [h1, hi]
  by_cases h2 : i - 32 < 32
  · simp [h1, h2, hi, show i < 96 by omega, show 32 + (i - 32) = i by omega]
  · simp [h1, h2, hi, show i - 32 - 32 < 32 by omega, show 64 + (i - 32 - 32) = i by omega]

theorem add4s_lane (v : BitVec 128) (j : Nat) (hj : j < 2 ^ 32) : add4s v (lane j) = addTop v j := by
  rw [add4s_eq, lane_app j hj, app_hi, app_lo _ 64 (by omega), app_lo _ 32 (by omega),
    app_lo _ 0 (by omega)]
  simp only [BitVec.add_zero]
  unfold addTop
  generalize v.extractLsb' 96 32 + BitVec.ofNat 32 j = w
  rw [← ext96 v]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h1 : i < 32
  · simp [h1, show i < 96 by omega]
  by_cases h2 : i - 32 < 32
  · simp [h1, h2, show i < 96 by omega]
  by_cases h3 : i - 32 - 32 < 32
  · simp [h1, h2, h3, show i < 96 by omega]
  · simp [h1, h2, h3, show ¬ i < 96 by omega, show i - 32 - 32 - 32 = i - 96 by omega]

theorem addTop_zero (v : BitVec 128) : addTop v 0 = v := by
  unfold addTop
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 96
  · simp [h]
  · simp [h, show i - 96 < 32 by omega, show 96 + (i - 96) = i by omega]

theorem add4s_11 : add4s (lane 1) (lane 1) = lane 2 := by
  rw [add4s_lane _ 1 (by norm_num)]; unfold addTop lane; decide +kernel
theorem add4s_12 : add4s (lane 1) (lane 2) = lane 3 := by
  rw [add4s_lane _ 2 (by norm_num)]; unfold addTop lane; decide +kernel
theorem add4s_22 : add4s (lane 2) (lane 2) = lane 4 := by
  rw [add4s_lane _ 2 (by norm_num)]; unfold addTop lane; decide +kernel

end AesGcmDebianAll.Bs.Main.E
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE4
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block loop head (`0x1120`-`0x1154`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

namespace E

theorem nr_cases (c : Run) : c.nr = 10 ∨ c.nr = 12 ∨ c.nr = 14 := by
  have := c.hkey.1; unfold KeyLenOk at this; unfold Run.nr rounds; omega

theorem T_al (c : Run) : c.T &&& 0b1111#64 = 0#64 := by
  have := nr_cases c
  exact al16_sub c.s0.sp (frB c.nr) (by unfold frB; omega) (by unfold frB; omega) c.hal

end E

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE5
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block setup (`0x10e0`-`0x111c`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

namespace E

theorem kcImage_length (nr : Nat) (C : Nat → BitVec 128) :
    (kcImage nr C).length = 16 + 128 * (nr - 1) := by
  simp only [kcImage, List.length_append, bytesOf_length, planes_length]

/-- The ninth-to-last store: the last key after the planes. -/
theorem splice_last (A B : List (BitVec 8)) (w : BitVec 128) (hB : B.length = 16) :
    splice (A ++ B) A.length (bytesOf w) = A ++ bytesOf w := by
  unfold splice
  rw [List.take_left' rfl, bytesOf_length, List.drop_append,
    List.drop_of_length_le (show A.length ≤ A.length + 16 by omega), List.nil_append,
    List.drop_of_length_le (by omega), List.append_nil]

theorem splice_first (B : List (BitVec 8)) (u w : BitVec 128) :
    splice (bytesOf u ++ B) 0 (bytesOf w) = bytesOf w ++ B := by
  unfold splice
  rw [bytesOf_length, List.take_zero, List.nil_append, Nat.zero_add,
    List.drop_left' (bytesOf_length u)]

theorem read_vOfBytes {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (hl : bs.length = 16) : m.canRead (a + 0#64) 16 = true ∧ m.read128 (a + 0#64) = vOfBytes bs := by
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 from rfl]
  refine ⟨canRead_slice h 0 16 (by omega), read_vec h 0 (by omega) _ fun t ht => ?_⟩
  rw [E2.bytesOf_vOfBytes_get _ hl t ht]
  simp

theorem read_first {m : Memory} {a : BitVec 64} {u : BitVec 128} {B : List (BitVec 8)}
    (h : Readable m a (bytesOf u ++ B)) : m.canRead (a + 0#64) 16 = true ∧ m.read128 (a + 0#64) = u := by
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 from rfl]
  have hl : (bytesOf u ++ B).length = 16 + B.length := by simp [bytesOf_length]
  refine ⟨canRead_slice h 0 16 (by omega), read_vec h 0 (by omega) _ fun t ht => ?_⟩
  rw [List.getElem?_append_left (by rw [bytesOf_length]; omega)]
  simp

theorem rep8_zero : rep8 (0#3 ++ 0#5) = 0#128 := by decide +kernel

theorem lane1_lit : (79228162514264337593543950336#128 : BitVec 128) = lane 1 := by
  unfold lane; decide +kernel

end E

/-- The 8-block setup. -/
theorem big_setup_pf (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {old : List (BitVec 8)} (hC : (P c.pl c.ex).CodeLoaded m)
    (h8 : 8 ≤ c.n)
    (hr : r 0#5 = c.I ∧ r 1#5 = c.O ∧ r 2#5 = BitVec.ofNat 64 c.n ∧ r 3#5 = c.K ∧ r 4#5 = c.IV) (h11 : r 11#5 = cst c.pl + 96#64)
    (h14 : r 14#5 = c.s0.sp - 80#64) (h15 : r 15#5 = BitVec.ofNat 64 c.nr)
    (h17 : r 17#5 = c.T + BitVec.ofNat 64 (16 + 128 * (c.nr - 1)))
    (hhigh : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i)
    (hv7 : v 7#5 = rep8 0x63#8) (hv15 : v 15#5 = rv32 (c.C c.nr))
    (hold : old.length = frB c.nr - 80)
    (hm : c.Mem m 0 ((c.T ↦ₛ (kcImage c.nr c.C ++ old.drop (16 + 128 * (c.nr - 1)))) ∗
      ((c.s0.sp - 80#64) ↦ₛ bsave c.s0)))
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      BigInv c 0 r' v' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r' c.T ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 64) r c.T ps m v) Q := by
  have hN := E.nr_cases c
  have hal := E.T_al c
  obtain ⟨e0, e1, e2, e3, e4⟩ := hr
  set L := 16 + 128 * (c.nr - 1) with hL
  have hm0 : m ⊨ (c.T ↦ₛ (kcImage c.nr c.C ++ old.drop L)) ∗ (((c.s0.sp - 80#64) ↦ₛ bsave c.s0) ∗
      (c.O ↦ₛ c.y 0) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗
      c.R) := by
    unfold Run.Mem at hm; exact Satisfies.of_eq hm (by ac_rfl)
  have hKl := E.kcImage_length c.nr c.C
  have hdl : (old.drop L).length = 16 := by rw [List.length_drop, hold]; unfold frB; omega
  -- the store of the last key
  set w7 : BitVec 128 := rep8 0x63#8 ^^^ rv32 (c.C c.nr) with hw7
  have W1 := sat_write128 hm0 (kcImage c.nr c.C).length (by rw [List.length_append]; omega) w7
  rw [E.splice_last _ _ _ hdl, hKl] at W1
  obtain ⟨cw1, hm1⟩ := W1
  have hIV : Readable (m.write128 (c.T + BitVec.ofNat 64 L) w7) c.IV c.ivb :=
    readable_of_bytesIn (ro := c.roV) (F := (c.T ↦ₛ (kcImage c.nr c.C ++ bytesOf w7)) ∗
      ((c.s0.sp - 80#64) ↦ₛ bsave c.s0) ∗ (c.O ↦ₛ c.y 0) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗
      roData c.pl ∗ c.R) (Satisfies.of_eq hm1 (by ac_rfl))
  obtain ⟨rIV, vIV⟩ := E.read_vOfBytes hIV c.hivl
  have hT1 : Readable (m.write128 (c.T + BitVec.ofNat 64 L) w7) c.T
      (bytesOf (rv32 (c.C 0)) ++ (planes c.nr c.C ++ bytesOf w7)) := by
    have := readable_of_rw hm1
    unfold kcImage at this; rwa [List.append_assoc] at this
  obtain ⟨rT, vT⟩ := E.read_first hT1
  have hm1' : m.write128 (c.T + BitVec.ofNat 64 L) w7 ⊨
      (c.T ↦ₛ (bytesOf (rv32 (c.C 0)) ++ (planes c.nr c.C ++ bytesOf w7))) ∗
        (((c.s0.sp - 80#64) ↦ₛ bsave c.s0) ∗ (c.O ↦ₛ c.y 0) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗
          bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R) := by
    have := hm1; unfold kcImage at this; rwa [List.append_assoc] at this
  have W2 := sat_write128 hm1' 0 (by simp [bytesOf_length]) (rv32 (rv32 (c.C 0)))
  rw [E.splice_first] at W2
  obtain ⟨cw2, hm2⟩ := W2
  -- the instructions
  refine Reach.mk hrun (ft hE hC 16 (by decide) (by decide)
    (.simdThreeSame true true 0#2 15#5 3#5 7#5 7#5) (by decide +kernel)) ?_
  rw [ex_veor, Af4]
  refine Reach.mkC hrun hC (ft hE hC 17 (by decide) (by decide)
    (.strSimd .Q128 7#5 (.Offset (.gpr 17#5) 0#64)) (by decide +kernel)) fun hC1 => ?_
  have ea : r 17#5 + 0#64 = c.T + BitVec.ofNat 64 L := by rw [h17, BitVec.add_zero]
  have ev7 : AesGcmAllFw.upd v 7#5 (v 7#5 ^^^ v 15#5) 7#5 = w7 := by
    simp only [upd_same, hv7, hv15, hw7]
  rw [ex_strq_off 7#5 17#5 (by decide) 0#64 (by rw [ea]; exact cw1), ea, ev7] at hC1 ⊢
  rw [Af4]
  refine Reach.mk hrun (ft hE hC1 18 (by decide) (by decide)
    (.ldrSimd .Q128 0#5 (.Offset (.gpr 4#5) 0#64)) (by decide +kernel)) ?_
  rw [ex_ldrq_off 0#5 4#5 (by decide) 0#64 (by rw [e4]; exact rIV), e4, vIV, Af4]
  refine Reach.mk hrun (ft hE hC1 19 (by decide) (by decide)
    (.addSubImm .W64 .ADD (.gpr 13#5) (.gpr 11#5) 32#12 false) (by decide +kernel)) ?_
  rw [ex_add_imm 13#5 11#5 (by decide) (by decide), Af4]
  refine Reach.mk hrun (ft hE hC1 20 (by decide) (by decide)
    (.ldrSimd .Q128 4#5 (.Offset .sp 0#64)) (by decide +kernel)) ?_
  rw [E.ex_ldrq_sp 4#5 0#64 hal rT, vT, Af4]
  refine Reach.mk hrun (ft hE hC1 21 (by decide) (by decide)
    (.simdImmShift true false 0#4 0#3 0#5 1#5 8#5) (by decide +kernel)) ?_
  rw [E.ex_movi4s1, Af4]
  refine Reach.mk hrun (ft hE hC1 22 (by decide) (by decide)
    (.simdImmShift true false 0#4 0#3 0x1c#5 0#5 9#5) (by decide +kernel)) ?_
  rw [E8.ex_movi, E.rep8_zero, Af4]
  refine Reach.mk hrun (ft hE hC1 23 (by decide) (by decide)
    (.simdTwoRegMisc true true 0#2 0#5 0#5 15#5) (by decide +kernel)) ?_
  rw [KC.ex_rev32, Af4]
  refine Reach.mk hrun (ft hE hC1 24 (by decide) (by decide)
    (.simdTwoRegMisc true true 0#2 0#5 0#5 0#5) (by decide +kernel)) ?_
  rw [KC.ex_rev32, Af4]
  refine Reach.mk hrun (ft hE hC1 25 (by decide) (by decide)
    (.simdExt true 8#5 4#4 9#5 11#5) (by decide +kernel)) ?_
  rw [ex_ext, Af4]
  refine Reach.mk hrun (ft hE hC1 26 (by decide) (by decide)
    (.simdTwoRegMisc true true 0#2 0#5 4#5 4#5) (by decide +kernel)) ?_
  rw [KC.ex_rev32, Af4]
  refine Reach.mk hrun (ft hE hC1 27 (by decide) (by decide)
    (.simdThreeSame true false 2#2 11#5 16#5 11#5 12#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mkC hrun hC1 (ft hE hC1 28 (by decide) (by decide)
    (.strSimd .Q128 4#5 (.Offset .sp 0#64)) (by decide +kernel)) fun hC2 => ?_
  rw [E.ex_strq_sp 4#5 0#64 hal cw2] at hC2 ⊢
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hC2 ⊢
  rw [Af4]
  refine Reach.mk hrun (ft hE hC2 29 (by decide) (by decide)
    (.simdThreeSame true false 2#2 12#5 16#5 11#5 13#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC2 30 (by decide) (by decide)
    (.simdThreeSame true false 2#2 12#5 16#5 12#5 14#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC2 31 (by decide) (by decide) (.b 4#64) (by decide +kernel)) ?_
  rw [ex_b, Af4]
  refine h _ _ _ _ ⟨by have := c.hn1; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hC2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [e0]
    · simp [e1]
    · simp [e2]
    · simp [h11]; bv_omega
    · simp [h14]
    · simp [h15]
    · intro i a b
      have n13 : i ≠ 13#5 := fun e => by subst e; simp at a
      simp only [upd_apply, n13, ↓reduceIte]; exact hhigh i a b
  · simp [Run.ctrv, E.addTop_zero]
  · simp [E.lane1_lit]
  · simp [E.lane1_lit, E.add4s_11]
  · simp [E.lane1_lit, E.add4s_11, E.add4s_12]
  · simp [E.lane1_lit, E.add4s_11, E.add4s_22]
  · simp [Run.ctrv, E.addTop_zero]
  · unfold Run.Mem bigStack kimgC
    rw [List.append_assoc]
    exact Satisfies.of_eq hm2 (by ac_rfl)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE6
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block entry (`0x10a0`-`0x10dc`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

namespace E

theorem wseq_sat {a : BitVec 64} {F : SepProp} : ∀ (ws : List (BitVec 64)) (m : Memory) (i : Nat)
    (pre bs : List (BitVec 8)), (m ⊨ (a ↦ₛ (pre ++ bs)) ∗ F) → pre.length = 8 * i →
    bs.length = 8 * ws.length → wseq m a i ws ⊨ (a ↦ₛ (pre ++ ws.flatMap unpack64)) ∗ F
  | [], m, _, pre, bs, hs, _, hb => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hb)
    subst this; simpa [wseq] using hs
  | w :: ws, m, i, pre, bs, hs, hp, hb => by
    have W := (sat_write64' hs (8 * i) (by simp only [List.length_append, hp, hb, List.length_cons]; omega) w).2
    have e : splice (pre ++ bs) (8 * i) (unpack64 w) = (pre ++ unpack64 w) ++ bs.drop 8 := by
      unfold splice
      rw [← hp, List.take_left' rfl, unpack64_length, List.drop_append,
        List.drop_of_length_le (show pre.length ≤ pre.length + 8 by omega), List.nil_append,
        show pre.length + 8 - pre.length = 8 by omega]
    rw [e] at W
    have := wseq_sat ws _ (i + 1) (pre ++ unpack64 w) (bs.drop 8) W
      (by simp [hp, unpack64_length]; omega) (by simp at hb; simp [hb]; omega)
    simpa [wseq, List.append_assoc] using this

theorem perm_write64 (m : Memory) (a b : BitVec 64) (w : BitVec 64) :
    (m.write64 a w).perm b = m.perm b := by
  simp only [Memory.write64, Memory.perm_write8']

theorem read32_rounds {m : Memory} {K : BitVec 64} {ks : List (BitVec 8)} (h : Readable m K ks)
    (hl : ks.length = 244) {nr : Nat} (hd : ks.drop 240 = leBytes 4 (BitVec.ofNat 32 nr)) :
    m.canRead (K + 0xf0#64) 4 = true ∧ m.read32 (K + 0xf0#64) = BitVec.ofNat 32 nr := by
  rw [show (0xf0#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl]
  refine ⟨canRead_slice h 240 4 (by omega), ?_⟩
  refine AesGcmPort.eq_of_bytes fun t ht => ?_
  have ht' : t < 4 := by omega
  unfold AesGcmPort.byte
  rw [read32_of h 240 (by omega) t ht']
  have e : ks[240 + t]'(by omega) = (ks.drop 240)[t]'(by simp; omega) := by simp
  rw [e]
  simp only [hd, leBytes, List.getElem_map, List.getElem_range]

theorem stack_split (c : Run) {m : Memory} {F : SepProp} (hm : m ⊨ memRegion c.T (frB c.nr) ∗ F) :
    ∃ old rest : List (BitVec 8), old.length = frB c.nr - 80 ∧ rest.length = 80 ∧
      m ⊨ (c.T ↦ₛ old) ∗ ((c.s0.sp - 80#64) ↦ₛ rest) ∗ F := by
  have hN := nr_cases c
  have h1 := sat_sep_mono hm (memRegion_entails_bytes c.T (frB c.nr) (by unfold frB; omega))
  rw [sepExists_sepConj, sat_sepExists] at h1
  obtain ⟨bs, h2⟩ := h1
  rw [sepConj_assoc, sat_pure_sep] at h2
  obtain ⟨hl, h3⟩ := h2
  rw [pointsToBytes_split c.T bs (frB c.nr - 80) (by omega)] at h3
  have ea : c.T + BitVec.ofNat 64 (frB c.nr - 80) = c.s0.sp - 80#64 := by
    unfold Run.T frB
    rcases hN with h | h | h <;> rw [h] <;> bv_omega
  rw [ea] at h3
  exact ⟨bs.take (frB c.nr - 80), bs.drop (frB c.nr - 80), by simp; omega, by simp; unfold frB at hl ⊢; omega,
    Satisfies.of_eq h3 (by ac_rfl)⟩

theorem wseq10 (m : Memory) (A : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 64) :
    wseq m A 0 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] =
    (((((((((m.write64 A w0).write64 (A + 8#64) w1).write64 (A + 16#64) w2).write64
      (A + 16#64 + 8#64) w3).write64 (A + 32#64) w4).write64 (A + 32#64 + 8#64) w5).write64
      (A + 48#64) w6).write64 (A + 48#64 + 8#64) w7).write64 (A + 64#64) w8).write64
      (A + 64#64 + 8#64) w9 := by
  have e : ∀ k : Nat, A + BitVec.ofNat 64 k + 8#64 = A + BitVec.ofNat 64 (k + 8) := fun k =>
    add_add_ofNat A k 8
  have e0 : A + BitVec.ofNat 64 (8 * 0) = A := by simp
  simp only [wseq, Nat.reduceMul, Nat.reduceAdd, e0, e 16, e 32, e 48, e 64]

theorem cc_lt (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, c_eq]
  by_cases h : y.toNat ≤ x.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

end E

/-- The 8-block entry. -/
theorem big_entry_pf (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex)
    (hpc : c.s0.pc = Af c.pl 0) (hC : (P c.pl c.ex).CodeLoaded c.s0.mem) (h8 : 8 ≤ c.n)
    (hr : c.s0.regs.regs 0#5 = c.I ∧ c.s0.regs.regs 1#5 = c.O ∧
      c.s0.regs.regs 2#5 = BitVec.ofNat 64 c.n ∧ c.s0.regs.regs 3#5 = c.K ∧
      c.s0.regs.regs 4#5 = c.IV)
    (hm : c.Mem c.s0.mem 0 (memRegion c.T (frB c.nr)))
    {Q : State → Prop}
    (h : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (old : List (BitVec 8)),
      (r 0#5 = c.I ∧ r 1#5 = c.O ∧ r 2#5 = BitVec.ofNat 64 c.n ∧ r 3#5 = c.K ∧ r 4#5 = c.IV) →
      r 9#5 = c.K → r 10#5 = BitVec.ofNat 64 c.nr →
      r 14#5 = c.s0.sp - 80#64 → r 15#5 = BitVec.ofNat 64 c.nr → r 17#5 = c.T →
      r 30#5 = Af c.pl 64 →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i) →
      old.length = frB c.nr - 80 →
      c.Mem m 0 ((c.T ↦ₛ old) ∗ ((c.s0.sp - 80#64) ↦ₛ bsave c.s0)) →
      (P c.pl c.ex).CodeLoaded m →
      Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 KCoff) r c.T ps m
        c.s0.vregs.regs) Q) :
    Reach cpu (P c.pl c.ex) c.s0 Q := by
  have hN := E.nr_cases c
  have hrun := c.hrun
  obtain ⟨e0, e1, e2, e3, e4⟩ := hr
  have es : mkS c.s0 (Af c.pl 0) c.s0.regs.regs c.s0.sp c.s0.pstate c.s0.mem c.s0.vregs.regs =
      c.s0 := by rw [← hpc]; rfl
  refine Reach.congr es ?_
  -- the memory
  have hmF : c.s0.mem ⊨ memRegion c.T (frB c.nr) ∗ ((c.O ↦ₛ c.y 0) ∗ c.J ∗
      bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R) := by
    unfold Run.Mem at hm; exact Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨old, rest, hol, hrl, hs⟩ := E.stack_split c hmF
  set A := c.s0.sp - 80#64 with hA
  have hs' : c.s0.mem ⊨ (A ↦ₛ ([] ++ rest)) ∗ ((c.T ↦ₛ old) ∗ (c.O ↦ₛ c.y 0) ∗ c.J ∗
      bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R) :=
    Satisfies.of_eq hs (by rw [List.nil_append]; ac_rfl)
  have cw : ∀ j, j + 8 ≤ 80 → c.s0.mem.canWrite (A + BitVec.ofNat 64 j) 8 = true := by
    intro j hj
    refine canWrite_of fun i hi => ?_
    rw [add_add_ofNat]
    exact (sat_bytes_read hs' (j + i) (by simp [hrl]; omega)).2.1
  have halA : A &&& 0b1111#64 = 0#64 := al16_sub c.s0.sp 80 rfl (by decide) c.hal
  have eA : c.s0.sp + 0xffffffffffffffb0#64 = A := by rw [hA]; bv_omega
  have e8 : ∀ k : Nat, A + BitVec.ofNat 64 k + 8#64 = A + BitVec.ofNat 64 (k + 8) := fun k =>
    add_add_ofNat A k 8
  -- the instructions
  refine Reach.mk hrun (ft hE hC 0 (by decide) (by decide) (.hint 0x22#7) (by decide +kernel)) ?_
  rw [ex_hint, Af4]
  refine Reach.mk hrun (ft hE hC 1 (by decide) (by decide)
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 8#12 false) (by decide +kernel)) ?_
  rw [ex_cmp_imm 2#5 (by decide), Af4]
  refine Reach.mk hrun (ft hE hC 2 (by decide) (by decide) (.bCond .CC 0x1d0#64)
    (by decide +kernel)) ?_
  have hn := c.hn
  rw [ex_bcond, if_neg (by
    rw [E.cc_lt, e2]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega), Af4]
  refine Reach.mkC hrun hC (ft hE hC 3 (by decide) (by decide)
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64))
    (by decide +kernel)) fun hC3 => ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ c.hal (by rw [eA]; simpa using cw 0 (by omega))
    (by rw [eA, show A + 8#64 = A + BitVec.ofNat 64 8 from rfl]; exact cw 8 (by omega)), eA]
    at hC3 ⊢
  rw [Af4]
  refine Reach.mkC hrun hC3 (ft hE hC3 4 (by decide) (by decide)
    (.stpSimd .D64 8#5 9#5 (.Offset .sp 16#64)) (by decide +kernel)) fun hC4 => ?_
  rw [ex_stpd_sp 8#5 9#5 16#64 halA (by refine (KC.canWrite_congr (m := c.s0.mem) (fun x => ?_) _ _).trans (cw 16 (by omega)); simp only [E.perm_write64])
    (by rw [e8 16]; refine (KC.canWrite_congr (m := c.s0.mem) (fun x => ?_) _ _).trans (cw (16 + 8) (by omega)); simp only [E.perm_write64])] at hC4 ⊢
  rw [Af4]
  refine Reach.mkC hrun hC4 (ft hE hC4 5 (by decide) (by decide)
    (.stpSimd .D64 10#5 11#5 (.Offset .sp 32#64)) (by decide +kernel)) fun hC5 => ?_
  rw [ex_stpd_sp 10#5 11#5 32#64 halA (by refine (KC.canWrite_congr (m := c.s0.mem) (fun x => ?_) _ _).trans (cw 32 (by omega)); simp only [E.perm_write64])
    (by rw [e8 32]; refine (KC.canWrite_congr (m := c.s0.mem) (fun x => ?_) _ _).trans (cw (32 + 8) (by omega)); simp only [E.perm_write64])] at hC5 ⊢
  rw [Af4]
  refine Reach.mkC hrun hC5 (ft hE hC5 6 (by decide) (by decide)
    (.stpSimd .D64 12#5 13#5 (.Offset .sp 48#64)) (by decide +kernel)) fun hC6 => ?_
  rw [ex_stpd_sp 12#5 13#5 48#64 halA (by refine (KC.canWrite_congr (m := c.s0.mem) (fun x => ?_) _ _).trans (cw 48 (by omega)); simp only [E.perm_write64])
    (by rw [e8 48]; refine (KC.canWrite_congr (m := c.s0.mem) (fun x => ?_) _ _).trans (cw (48 + 8) (by omega)); simp only [E.perm_write64])] at hC6 ⊢
  rw [Af4]
  refine Reach.mkC hrun hC6 (ft hE hC6 7 (by decide) (by decide)
    (.stpSimd .D64 14#5 15#5 (.Offset .sp 64#64)) (by decide +kernel)) fun hC7 => ?_
  rw [ex_stpd_sp 14#5 15#5 64#64 halA (by refine (KC.canWrite_congr (m := c.s0.mem) (fun x => ?_) _ _).trans (cw 64 (by omega)); simp only [E.perm_write64])
    (by rw [e8 64]; refine (KC.canWrite_congr (m := c.s0.mem) (fun x => ?_) _ _).trans (cw (64 + 8) (by omega)); simp only [E.perm_write64])] at hC7 ⊢
  rw [Af4]
  rw [← E.wseq10] at hC7 ⊢
  have hW := E.wseq_sat [c.s0.regs.regs 29#5, c.s0.regs.regs 30#5,
    (c.s0.vregs.regs 8#5).truncate 64, (c.s0.vregs.regs 9#5).truncate 64,
    (c.s0.vregs.regs 10#5).truncate 64, (c.s0.vregs.regs 11#5).truncate 64,
    (c.s0.vregs.regs 12#5).truncate 64, (c.s0.vregs.regs 13#5).truncate 64,
    (c.s0.vregs.regs 14#5).truncate 64, (c.s0.vregs.regs 15#5).truncate 64]
    c.s0.mem 0 [] rest hs' rfl (by simp [hrl])
  have eb : [] ++ List.flatMap unpack64 [c.s0.regs.regs 29#5, c.s0.regs.regs 30#5,
    (c.s0.vregs.regs 8#5).truncate 64, (c.s0.vregs.regs 9#5).truncate 64,
    (c.s0.vregs.regs 10#5).truncate 64, (c.s0.vregs.regs 11#5).truncate 64,
    (c.s0.vregs.regs 12#5).truncate 64, (c.s0.vregs.regs 13#5).truncate 64,
    (c.s0.vregs.regs 14#5).truncate 64, (c.s0.vregs.regs 15#5).truncate 64] = bsave c.s0 := by
    simp [bsave, List.range_succ]
  rw [eb] at hW
  have hRk : Readable (E.wseq c.s0.mem A 0 _) c.K c.ks :=
    readable_of_bytesIn (ro := c.roK) (F := (A ↦ₛ bsave c.s0) ∗ (c.T ↦ₛ old) ∗ (c.O ↦ₛ c.y 0) ∗ c.J ∗
      bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R) (Satisfies.of_eq hW (by ac_rfl))
  obtain ⟨rK1, rK2⟩ := E.read32_rounds hRk c.hkey.2.1 (nr := c.nr) c.hkey.2.2.2
  refine Reach.mk hrun (ft hE hC7 8 (by decide) (by decide)
    (.ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 3#5) 0xf0#64)) (by decide +kernel)) ?_
  rw [E.ex_ldrw 15#5 3#5 (by decide) (by decide) 0xf0#64 (by rw [e3]; exact rK1), e3, rK2, Af4]
  refine Reach.mk hrun (ft hE hC7 9 (by decide) (by decide)
    (.addSubImm .W64 .ADD (.gpr 14#5) .sp 0#12 false) (by decide +kernel)) ?_
  rw [ex_add_gpr_sp 14#5 (by decide), Af4]
  refine Reach.mk hrun (ft hE hC7 10 (by decide) (by decide)
    (.addSubImm .W64 .ADD (.gpr 17#5) .sp 96#12 false) (by decide +kernel)) ?_
  rw [ex_add_gpr_sp 17#5 (by decide), Af4]
  refine Reach.mk hrun (ft hE hC7 11 (by decide) (by decide)
    (.addSubShift .W64 .SUB (.gpr 17#5) (.gpr 17#5) (.gpr 15#5) .LSL 7) (by decide +kernel)) ?_
  rw [E.ex_sub_lsl 17#5 17#5 15#5 (by decide) (by decide) (by decide), Af4]
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  have eT : A + (96#12).zeroExtend 64 - shift64 ((BitVec.ofNat 32 c.nr).zeroExtend 64) .LSL 7 =
      c.T := by
    unfold Run.T frB; rw [hA]
    rcases hN with h | h | h <;> rw [h] <;> simp [shift64] <;> bv_omega
  rw [eT]
  refine Reach.mk hrun (ft hE hC7 12 (by decide) (by decide)
    (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 3#5) .LSL 0) (by decide +kernel)) ?_
  rw [ex_mov 9#5 3#5 (by decide) (by decide), Af4]
  refine Reach.mk hrun (ft hE hC7 13 (by decide) (by decide)
    (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 15#5) .LSL 0) (by decide +kernel)) ?_
  rw [ex_mov 10#5 15#5 (by decide) (by decide), Af4]
  refine Reach.mk hrun (ft hE hC7 14 (by decide) (by decide)
    (.addSubImm .W64 .ADD .sp (.gpr 17#5) 0#12 false) (by decide +kernel)) ?_
  rw [E.ex_mov_sp 17#5 (by decide), Af4]
  refine Reach.mk hrun (ft hE hC7 15 (by decide) (by decide)
    (.bl 0xfffffffffffffbc4#64) (by decide +kernel)) ?_
  rw [ex_bl, Af4]
  have epc : Af c.pl 60 + 0xfffffffffffffbc4#64 = c.pl.base + BitVec.ofNat 64 KCoff := by
    unfold Af; rw [BitVec.add_assoc]; rfl
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  rw [epc]
  have ez : (BitVec.ofNat 32 c.nr).zeroExtend 64 = BitVec.ofNat 64 c.nr := by
    rcases hN with h | h | h <;> rw [h] <;> rfl
  refine h _ _ _ old ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hol ?_ hC7
  · simp [e0]
  · simp [e1]
  · simp [e2]
  · simp [e3]
  · simp [e4]
  · simp [e3]
  · simp [ez]
  · simp
  · simp [ez]
  · simp
  · simp
  · intro i a b
    have n9 : i ≠ 9#5 := fun e => by subst e; simp at a
    have n10 : i ≠ 10#5 := fun e => by subst e; simp at a
    have n14 : i ≠ 14#5 := fun e => by subst e; simp at a
    have n15 : i ≠ 15#5 := fun e => by subst e; simp at a
    have n17 : i ≠ 17#5 := fun e => by subst e; simp at a
    have n30 : i ≠ 30#5 := fun e => by subst e; simp at b
    simp [n9, n10, n14, n15, n17, n30]
  · unfold Run.Mem
    exact Satisfies.of_eq hW (by ac_rfl)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainBP
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the Blueprint

The contract `publicOk_ossl_bsaes_ctr32_encrypt_blocks` (as `ctr32_ok`) assembled from the
machine segments (stubs), `_bsaes_key_convert` (`kc_reach_stub`, stand-in for `KC.kc_reach`),
the proved `_bsaes_encrypt8_alt` (`E8.e8_reach`) and its model's correctness (`e8run_correct`),
and the proved contract of `AES_encrypt` (`publicOk_AES_encrypt`) through `call_internal`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-! ## Stubs -/

/-- (machine, proved in `MainE6`; `0x10a0`-`0x10dc`, blocks ≥ 8): `bti`, `cmp`, `b.lo` not taken, the 80-byte
save area, `x14 = sp`, `x17 = T`, `sp := T`, then `bl _bsaes_key_convert`. -/
theorem big_entry (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex)
    (hpc : c.s0.pc = Af c.pl 0) (hC : (P c.pl c.ex).CodeLoaded c.s0.mem) (h8 : 8 ≤ c.n)
    (hr : EntryRegs c c.s0.regs.regs) (hm : c.Mem c.s0.mem 0 (memRegion c.T (frB c.nr)))
    {Q : State → Prop}
    (h : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (old : List (BitVec 8)),
      EntryRegs c r → r 9#5 = c.K → r 10#5 = BitVec.ofNat 64 c.nr →
      r 14#5 = c.s0.sp - 80#64 → r 15#5 = BitVec.ofNat 64 c.nr → r 17#5 = c.T →
      r 30#5 = Af c.pl 64 →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i) →
      old.length = frB c.nr - 80 →
      c.Mem m 0 ((c.T ↦ₛ old) ∗ ((c.s0.sp - 80#64) ↦ₛ bsave c.s0)) →
      (P c.pl c.ex).CodeLoaded m →
      Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 KCoff) r c.T ps m
        c.s0.vregs.regs) Q) :
    Reach cpu (P c.pl c.ex) c.s0 Q :=
  big_entry_pf hcpu c hE hpc hC h8 hr hm h

/-- (`_bsaes_key_convert`, proved in `MainE2` from `KC.kc_reach`'s run): from its entry with
`x10 = nr`, the key schedule at `x9` (`ksC kb i` = round key `i` as `ldr q` loads it) and the
read-only data framed beside the bytes `old` owned at `x17`, it returns to `x30` having written `kcImage nr (ksC kb)` at `x17`, with
`x11 = _bsaes_consts + 0x60`, `x17` advanced past the image, `v7 = 0x63…`,
`v15 = rev32 (round key nr)`, `v8`-`v14` and the general registers other than
`x9, x10, x11, x17` unchanged, `sp` unchanged. -/
theorem kc_reach_stub (hcpu : CpuHas Bits cpu) {pl : Placement}
    {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hC : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 KCoff)
    {nr : Nat} (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (hx10 : s.regs.regs 10#5 = BitVec.ofNat 64 nr)
    {ro : Bool} {kb old : List (BitVec 8)} {G : SepProp} (hkb : 16 * (nr + 1) ≤ kb.length)
    (hold : 16 + 128 * (nr - 1) ≤ old.length)
    (hm : s.mem ⊨ (s.regs.regs 17#5 ↦ₛ old) ∗ bytesIn ro (s.regs.regs 9#5) kb ∗ roData pl ∗ G)
    (h : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128),
      r 11#5 = cst pl + 96#64 →
      r 17#5 = s.regs.regs 17#5 + BitVec.ofNat 64 (16 + 128 * (nr - 1)) →
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 17#5 → r j = s.regs.regs j) →
      v 7#5 = rep8 0x63#8 → v 15#5 = rv32 (ksC kb nr) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 15 → v j = s.vregs.regs j) →
      (m ⊨ (s.regs.regs 17#5 ↦ₛ (kcImage nr (ksC kb) ++ old.drop (16 + 128 * (nr - 1)))) ∗
        bytesIn ro (s.regs.regs 9#5) kb ∗ roData pl ∗ G) →
      (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS s (s.regs.regs 30#5) r s.sp ps m v) Q) :
    Reach cpu (P pl ex) s Q :=
  E2.kc_reach_pf hcpu hE hrun hC hpc hnr hx10 hkb hold hm h

/-- (machine, proved in `MainE5`; `0x10e0`-`0x111c`): the last key `⊕ 0x63` stored after the planes, the
counter `rev32`'d into `v0` and `v15`, the lane constants `v11`-`v14`, the round-0 key at `[sp]`
`rev32`'d, `x13 = _bsaes_consts + 0x80`; then the loop head with nothing written. -/
theorem big_setup (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {old : List (BitVec 8)} (hC : (P c.pl c.ex).CodeLoaded m)
    (h8 : 8 ≤ c.n) (hr : EntryRegs c r) (h11 : r 11#5 = cst c.pl + 96#64)
    (h14 : r 14#5 = c.s0.sp - 80#64) (h15 : r 15#5 = BitVec.ofNat 64 c.nr)
    (h17 : r 17#5 = c.T + BitVec.ofNat 64 (16 + 128 * (c.nr - 1)))
    (hhigh : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i)
    (hv7 : v 7#5 = rep8 0x63#8) (hv15 : v 15#5 = rv32 (c.C c.nr))
    (hold : old.length = frB c.nr - 80)
    (hm : c.Mem m 0 ((c.T ↦ₛ (kcImage c.nr c.C ++ old.drop (16 + 128 * (c.nr - 1)))) ∗
      ((c.s0.sp - 80#64) ↦ₛ bsave c.s0)))
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      BigInv c 0 r' v' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r' c.T ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 64) r c.T ps m v) Q :=
  big_setup_pf hcpu c hE hrun hC h8 hr h11 h14 h15 h17 hhigh hv7 hv15 hold hm h

/-! ## Assembly -/

theorem nr_cases (c : Run) : c.nr = 10 ∨ c.nr = 12 ∨ c.nr = 14 := by
  have := c.hkey.1; unfold KeyLenOk at this; unfold Run.nr rounds; omega

/-- Blocks ≥ 8. -/
theorem big_ok_bs_oai (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex)
    (hpc : c.s0.pc = Af c.pl 0) (hC : (P c.pl c.ex).CodeLoaded c.s0.mem) (h8 : 8 ≤ c.n)
    (hr : EntryRegs c c.s0.regs.regs) (hm : c.Mem c.s0.mem 0 (memRegion c.T (frB c.nr)))
    {Q : State → Prop} (hQ : Fin c Q) : Reach cpu (P c.pl c.ex) c.s0 Q := by
  have hN := nr_cases c
  have hrun := c.hrun
  refine big_entry hcpu c hE hpc hC h8 hr hm fun r ps m old hr' h9 h10 h14 h15 h17 h30 hhigh hold
    hm' hC' => ?_
  have hm2 : m ⊨ (c.T ↦ₛ old) ∗ bytesIn c.roK c.K c.ks ∗ roData c.pl ∗
      (((c.s0.sp - 80#64) ↦ₛ bsave c.s0) ∗ (c.O ↦ₛ c.y 0) ∗ c.J ∗ bytesIn c.roV c.IV c.ivb ∗
        c.R) := Satisfies.of_eq hm' (by ac_rfl)
  have hks := c.hkey.2.1
  have e9 : (mkS c.s0 (c.pl.base + BitVec.ofNat 64 KCoff) r c.T ps m c.s0.vregs.regs).regs.regs 9#5
      = c.K := by simp [mkS, h9]
  have e17 : (mkS c.s0 (c.pl.base + BitVec.ofNat 64 KCoff) r c.T ps m c.s0.vregs.regs).regs.regs 17#5
      = c.T := by simp [mkS, h17]
  have e30 : (mkS c.s0 (c.pl.base + BitVec.ofNat 64 KCoff) r c.T ps m c.s0.vregs.regs).regs.regs 30#5
      = Af c.pl 64 := by simp [mkS, h30]
  refine kc_reach_stub hcpu hE (s := mkS c.s0 (c.pl.base + BitVec.ofNat 64 KCoff) r c.T ps m
      c.s0.vregs.regs) hrun hC' rfl hN h10 (ro := c.roK) (kb := c.ks) (old := old)
    (G := ((c.s0.sp - 80#64) ↦ₛ bsave c.s0) ∗ (c.O ↦ₛ c.y 0) ∗ c.J ∗ bytesIn c.roV c.IV c.ivb ∗ c.R)
    (by omega) (by unfold frB at hold; omega) (by rw [e17, e9]; exact hm2) ?_
  intro r1 ps1 m1 v1 h11 h17' hrest hv7 hv15 _ hm1 hC1
  rw [e9] at hm1
  have er : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 17#5 → r1 j = r j := by
    intro j a b d e; rw [hrest j a b d e]; rfl
  rw [e30, e17] at *
  refine big_setup hcpu c hE (sb := mkS c.s0 (c.pl.base + BitVec.ofNat 64 KCoff) r c.T ps m
      c.s0.vregs.regs) hrun hC1 h8 ?_ h11 ?_ ?_ h17' ?_ hv7 hv15 hold
    (Satisfies.of_eq hm1 (by unfold Run.C; ac_rfl)) ?_
  · obtain ⟨a0, a1, a2, a3, a4⟩ := hr'
    exact ⟨by rw [er _ (by decide) (by decide) (by decide) (by decide)]; exact a0,
      by rw [er _ (by decide) (by decide) (by decide) (by decide)]; exact a1,
      by rw [er _ (by decide) (by decide) (by decide) (by decide)]; exact a2,
      by rw [er _ (by decide) (by decide) (by decide) (by decide)]; exact a3,
      by rw [er _ (by decide) (by decide) (by decide) (by decide)]; exact a4⟩
  · rw [er _ (by decide) (by decide) (by decide) (by decide)]; exact h14
  · rw [er _ (by decide) (by decide) (by decide) (by decide)]; exact h15
  · intro i a b
    have n9 : i ≠ 9#5 := fun e => by subst e; simp at a
    have n10 : i ≠ 10#5 := fun e => by subst e; simp at a
    have n11 : i ≠ 11#5 := fun e => by subst e; simp at a
    have n17 : i ≠ 17#5 := fun e => by subst e; simp at a
    rw [er i n9 n10 n11 n17]; exact hhigh i a b
  intro r' ps' m' v' hI hC'
  exact big_loop_bs hcpu c hE hQ _ 0 _ r' ps' m' v' rfl hrun hC' hI

end AesGcmDebianAll.Bs.Main
end

theorem solution : type_of% @AesGcmDebianAll.Bs.Main.big_ok_bs_oai := @AesGcmDebianAll.Bs.Main.big_ok_bs_oai
