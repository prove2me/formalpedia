-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:03.633617+00:00
-- url     : https://prove2.me/submissions/1e0366c2-3683-4286-8495-9c3c0bf53a03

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
import Definitions.hex_97.hex_06.Def_BsD002
import Theorems.hex_84.hex_c2.Thm_AesGcmDebianAll_publicOk_AES_encrypt
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Theorems.hex_4d.hex_08.Thm_AesGcmDebianAll_Bs_Main_big_ok_bs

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

theorem Entails.trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  SepProp.entails_iff.mpr fun h hp => SepProp.entails_iff.mp h2 h (SepProp.entails_iff.mp h1 h hp)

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

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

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

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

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

theorem ex_stp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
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

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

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

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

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

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, hq⟩

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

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

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmAllText.symbols = some off) :
    opensslDebianAesGcmAllLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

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

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

/-! ## Page arithmetic -/

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

/-! ## The patched words decode -/

theorem decode_branchWord (W : BitVec 32) (hW : W &&& 0x7c000000#32 = 0x14000000#32)
    {Pl Tg : BitVec 64} (hr : BranchInRange Pl Tg) :
    decode (branchWord W Pl Tg) =
      some (if W.getLsbD 31 then .bl (Tg - Pl) else .b (Tg - Pl)) := by
  have hhi := hi_bits27 _ hr.2.1 hr.2.2
  have hal := hr.1
  unfold branchWord
  have hlo : ∀ i, i < 2 → (Tg - Pl).getLsbD i = false := by
    intro i hi
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    generalize (Tg - Pl).toNat = n at hal ⊢
    interval_cases i <;> simp <;> omega
  generalize Tg - Pl = D at hhi hlo
  have hb := fun i => (show (W.getLsbD i && (0x7c000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  generalize hX : (W &&& 0xfc000000#32) ||| (((D >>> 2).setWidth 32) &&& 0x03ffffff#32) = X
  have hm : X &&& 0x7c000000#32 = 0x14000000#32 := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp_all
  have b31 : X.getLsbD 31 = W.getLsbD 31 := by subst hX; simp
  have off : ((X.extractLsb' 0 26).signExtend 64) <<< 2 = D := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact (hlo _ (by omega)).symm | exact hlo _ (by omega) | rfl |
        exact hhi _ (by omega) (by omega) | exact (hhi _ (by omega) (by omega)).symm
  rw [decode_branch _ hm, b31, off]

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

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26 ∨ r.kind = .jump26)
    (hb : T.b2bNext? r = none) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x7c000000#32 = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (if w.getLsbD 31 then .bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))
        else .b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht : T.relocTarget pl off r = T.target pl r := by
    unfold CodeBlock.relocTarget; rw [hb]; split <;> simp_all
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have hrel : ∀ o, T.relocAt? o = some r → T.relaxedAt pl o = false := by
    intro o ho
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [ho]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      rcases hk with hk | hk <;> simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        rcases hk with hk | hk <;> simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hpw : T.patchedWord pl off =
      branchWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [hrel off h, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hrg : BranchInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    rw [ht] at hr
    rcases hk with hk | hk <;> rw [hk] at hr <;> exact hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_branchWord w hW hrg]

/-- `bl sym` (`call26`): `off` the relocated word, `r` its relocation. -/
theorem fetch_bl {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hw (by decide)]; rfl

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Call
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll VerifiedLibraries.Musl

/-! ## Judgments -/

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ roData pl ∗ R) :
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

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  have g : ∀ j : BitVec 5, j ≠ 31#5 → sf.readReg64 (.gpr j) =
      (mkS s0 pc r sp ps m v).readReg64 (.gpr j) → sf.regs.regs j = r j := by
    intro j hj e
    rw [readGpr_eq sf j hj, mkS_readGpr, if_neg hj] at e
    exact e
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  · exact g _ (by decide) a19
  · exact g _ (by decide) a20
  · exact g _ (by decide) a21
  · exact g _ (by decide) a22
  · exact g _ (by decide) a23
  · exact g _ (by decide) a24
  · exact g _ (by decide) a25
  · exact g _ (by decide) a26
  · exact g _ (by decide) a27
  · exact g _ (by decide) a28
  · exact g 29#5 (by decide) a29

theorem ret_of_outcome {p : Program} {α : Type} {spec : Spec α} {x : α} {F : SepProp}
    {sb : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hout : SubroutineOutcome spec x F (mkS sb pc r sp ps m v) sf)
    (hCL : p.CodeLoaded sf.mem) :
    Ret p r sp v sf ∧ (sf.mem ⊨ spec.post x (mkS sb pc r sp ps m v) sf ∗ F) := by
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  refine ⟨⟨hrunf, ?_, hspf, kept_of_cs hcs, ?_, hCL⟩, hpost⟩
  · rw [hpcf]
    show (mkS sb pc r sp ps m v).readReg64 (.gpr 30#5) = r 30#5
    rw [mkS_readGpr, if_neg (by decide)]
  · intro k h1 h2
    have hv := hcs.2.2.2.2.2.2.2.2.2.2.2
    simp only [calleeSavedVRegs, VRegFile.calleeSaved, Prod.mk.injEq] at hv
    obtain ⟨a8, a9, a10, a11, a12, a13, a14, a15⟩ := hv
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    interval_cases j
    · exact a8
    · exact a9
    · exact a10
    · exact a11
    · exact a12
    · exact a13
    · exact a14
    · exact a15

/-- At the entry `tgt` of a function with contract `spec`, with the return address in `r 30` and
caller frame `F`: the callee runs and returns. `hpres` says the callee's run keeps the code loaded
(known for a run of base instructions, v1's `Arm64Facts.steps_codeLoaded_v2`; not proved here for the
v2 extension's instructions). -/
theorem call_entry {α : Type} {cpu : V2.Cpu} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : V2.subroutine_ok V2.isa cpu p tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu p (mkS sb tgt r sp ps m v) sf → p.CodeLoaded sf.mem)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  unfold V2.subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold V2.reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (hpres sf hsteps)
  exact hcont sf h1 h2

/-- A call to a function of the library through its `internalOk` judgment, at its entry: the
callee's precondition (with `UserSpace.within`) and the read-only data objects, with caller frame
`F`. -/
theorem call_internal {α : Type} {cpu : V2.Cpu} {name : String} {spec : V2.Cpu → Placement → Spec α}
    (x : α)
    (hI : internalOk name spec) {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off : Nat} (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hpan : ∀ x s s', (spec cpu pl).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu pl).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu pl).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.base + BitVec.ofNat 64 off)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ UserSpace.within ((spec cpu pl).pre x (mkS sb tgt r sp ps m v) ∗ roData pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu pl).post x (mkS sb tgt r sp ps m v) sf ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI.2 cpu pl ex hE
  rw [fnAddr_of hsym, ← htgt] at hOk
  refine call_entry (UserSpace.Spec.within (withData pl (spec cpu pl))) x hOk hpan hexit hoom F hrun
    hal hCL hpres hpre fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, sepConj_assoc]))

/-! ## Hooks -/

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

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ldrq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canRead (r n + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, hc]

theorem ex_stpq_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 16 = true) (h2 : m.canWrite (sp + off + 16#64) 16 = true) :
    execInstWithSvc svc (.stpSimd .Q128 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write128 (sp + off) (v a)).write128 (sp + off + 16#64) (v b)) v := by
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

/-- `blockOfBytes` puts the last byte lowest. -/
theorem foldl_block_byte : ∀ (l : List (BitVec 8)) (j : Nat), j < 16 →
    byte (l.foldl (fun acc b => (acc <<< 8) ||| b.setWidth 128) 0) j = l.reverse.getD j 0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro j hj; simp [byte]
  | append_singleton l b ih =>
    intro j hj
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append]
    generalize List.foldl _ _ l = acc at ih
    rcases j with _ | j
    · simp only [List.reverse_singleton, List.singleton_append, List.getD_cons_zero]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show i < 128 by omega]
    · simp only [List.reverse_singleton, List.singleton_append, List.getD_cons_succ]
      rw [← ih j (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [byte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]
      have h1 : 8 * (j + 1) + i < 128 := by omega
      have h2 : ¬ 8 * (j + 1) + i < 8 := by omega
      have h3 : b.getLsbD (8 * (j + 1) + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hi, h1, h2, h3, show 8 * (j + 1) + i - 8 = 8 * j + i by omega, show 8 * j + i < 128 by omega]

theorem blockOfBytes_byte (bs : List (BitVec 8)) (hl : bs.length = 16) (j : Nat) (hj : j < 16) :
    byte (Sp80038D.blockOfBytes bs) j = bs[15 - j]'(by omega) := by
  rw [Sp80038D.blockOfBytes, foldl_block_byte bs j hj, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by omega)]
  simp only [hl, show 16 - 1 - j = 15 - j by omega]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllBsC.Armv8.Within
/-! # The bound `UserSpace.within` through separating conjunctions and the stack region

A callee's precondition is stated under `UserSpace.within`, which bounds the heap of the
precondition below `2^48`. A caller that owns the buffers inside its own `within` assertion keeps the
bound by splitting it with the conjunction (`within_split`, `within_merge`), and recovers it for a
region it has written to from the region's range (`memRegion_within`). -/

set_option autoImplicit false

namespace AesGcmAllArm

open Arm64

theorem heapOk_empty : UserSpace.HeapOk Heap.empty := by
  intro a h
  rcases h with h | h <;> simp [Heap.empty] at h

theorem heapOk_union {h₁ h₂ : Heap} :
    UserSpace.HeapOk (h₁.union h₂) ↔ UserSpace.HeapOk h₁ ∧ UserSpace.HeapOk h₂ := by
  unfold UserSpace.HeapOk
  constructor
  · intro h
    refine ⟨fun a ha => h a ?_, fun a ha => h a ?_⟩
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
  · rintro ⟨h1, h2⟩ a ha
    rcases ha with ha | ha
    · simp only [Heap.union] at ha
      rcases e : h₁.phys a with _ | b
      · rw [e] at ha; exact h2 a (Or.inl ha)
      · exact h1 a (Or.inl (by simp [e]))
    · simp only [Heap.union, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact h1 a (Or.inr ha)
      · exact h2 a (Or.inr ha)

theorem within_split (P Q : SepProp) :
    UserSpace.within (P ∗ Q) ⊢ UserSpace.within P ∗ UserSpace.within Q := by
  intro h ⟨hh, hok⟩
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨o1, o2⟩ := heapOk_union.mp hok
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

theorem within_mono {P Q : SepProp} (h : P ⊢ Q) : UserSpace.within P ⊢ UserSpace.within Q :=
  fun x hx => ⟨h x hx.1, hx.2⟩


theorem memRegion_range (a : BitVec 64) (n : Nat) :
    UserSpace.within (memRegion a n) ⊢ ⌜0 < n → UserSpace.Range a n⌝ ∗ memRegion a n := by
  intro h ⟨hh, hok⟩
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hh
  have hr : h = regionHeap a n m := hm
  refine SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
    (Heap.union_empty_left h).symm, ⟨rfl, fun hn => ?_⟩, SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩⟩
  refine UserSpace.range_of_owns hok hn fun i hi => ?_
  rw [hr]
  simp only [regionHeap]
  have : InRegion a n (a + BitVec.ofNat 64 i) := by
    unfold InRegion
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi
  simp [this]

theorem memRegion_within (a : BitVec 64) (n : Nat) :
    ⌜UserSpace.Range a n⌝ ∗ memRegion a n ⊢ UserSpace.within (memRegion a n) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨he, hr⟩, hm⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hm
  have e1 : h₁ = Heap.empty := he
  subst e1
  rw [Heap.union_empty_left]
  refine ⟨SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩, ?_⟩
  have hr' : h₂ = regionHeap a n m := hm
  intro x hx
  rcases hx with hx | hx
  · rw [hr'] at hx
    simp only [regionHeap] at hx
    by_cases hin : InRegion a n x
    · unfold UserSpace.Addr
      unfold InRegion at hin
      unfold UserSpace.Range at hr
      have hxa : x = a + (x - a) := by bv_omega
      have := congrArg BitVec.toNat hxa
      rw [BitVec.toNat_add] at this
      have hlt := (x - a).isLt
      have ha := a.isLt
      omega
    · simp [hin] at hx
  · rw [hr'] at hx; simp [regionHeap] at hx

end AesGcmAllArm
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

theorem ex_eor (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 m' 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (v n ^^^ v m')) := by
  simp [execInstWithSvc]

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

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_ldrq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps m
        (AesGcmAllFw.upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, h1]

end exec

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

/-! ## `CMTST` -/

/-! ## Execution -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_strq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc]

end exec

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.CaesMath.KeyMath
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.CaesKey

open AesGcmDebian.Fips197

theorem keyExpansion_eq (key : List (BitVec 8)) :
    keyExpansion key = kfold key (4 * (key.length / 4 + 6) + 4 - key.length / 4) := rfl

theorem kfold_succ (key : List (BitVec 8)) (n : Nat) :
    kfold key (n + 1) = kstep (key.length / 4) (kfold key n) n := by
  simp [kfold, List.range_succ, List.foldl_append]

theorem kw0_length (key : List (BitVec 8)) : (kw0 key).length = key.length / 4 := by simp [kw0]

theorem kfold_length (key : List (BitVec 8)) (n : Nat) :
    (kfold key n).length = key.length / 4 + n := by
  induction n with
  | zero => simp [kfold, kw0_length]
  | succ n ih => rw [kfold_succ]; simp [kstep, ih]; omega

theorem kfold_getD (key : List (BitVec 8)) (i n : Nat) (hk : 0 < key.length / 4)
    (h : i < key.length / 4 + n) :
    (kfold key n).getD i [] = W key i := by
  have stab : ∀ n m, i < key.length / 4 + n → n ≤ m →
      (kfold key m).getD i [] = (kfold key n).getD i [] := by
    intro n m hn hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [kfold_succ, kstep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [kfold_length]; omega), ← List.getD_eq_getElem?_getD, ih]
  unfold W
  by_cases hi : n ≤ i
  · exact (stab n i h hi).symm
  · exact stab i n (by omega) (by omega)

theorem W_init (key : List (BitVec 8)) (i : Nat) (h : i < key.length / 4) :
    W key i = (key.drop (4 * i)).take 4 := by
  rw [← kfold_getD key i 0 (by omega) (by omega)]
  simp [kfold, kw0, h]

theorem W_rec (key : List (BitVec 8)) (i : Nat) (hk : 0 < key.length / 4) (h : key.length / 4 ≤ i) :
    W key i = xorBytes (W key (i - key.length / 4)) (temp (key.length / 4) i (W key (i - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = key.length / 4 + n := ⟨i - key.length / 4, by omega⟩
  rw [← kfold_getD key (key.length / 4 + n) (n + 1) hk (by omega), kfold_succ, kstep,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [kfold_length]),
    kfold_length]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have h1 : key.length / 4 + n - key.length / 4 = n := by omega
  rw [h1, kfold_getD key n n hk (by omega)]
  congr 2
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, kfold_length,
    ← List.getD_eq_getElem?_getD, kfold_getD key _ n hk (by omega)]

theorem keyExpansion_eq_map (key : List (BitVec 8)) (hk : 0 < key.length / 4) :
    keyExpansion key = (List.range (4 * (key.length / 4 + 7 - 1) + 4)).map (W key) ∨
      4 * (key.length / 4 + 6) + 4 < key.length / 4 := by
  by_cases h : key.length / 4 ≤ 4 * (key.length / 4 + 6) + 4
  · left
    apply List.ext_getElem
    · rw [keyExpansion_eq, kfold_length]; simp; omega
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, ← kfold_getD key i
        (4 * (key.length / 4 + 6) + 4 - key.length / 4) hk
        (by rw [keyExpansion_eq, kfold_length] at h1; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← keyExpansion_eq]; exact h1)]
      rfl
  · right; omega

theorem W_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < 4 * (key.length / 4 + 6) + 4) : (W key i).length = 4 := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by
    rcases hk with h | h | h <;> omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < key.length / 4
    · rw [W_init key i h]; simp; omega
    · rw [W_rec key i (by omega) (by omega)]
      have a := ih (i - key.length / 4) (by omega) (by omega)
      have b := ih (i - 1) (by omega) (by omega)
      have t : (temp (key.length / 4) i (W key (i - 1))).length = 4 := by
        unfold temp
        split
        · simp [xorBytes, subWord, rotWord, rcon, b]
        · split
          · simp [subWord, b]
          · exact b
      simp [xorBytes, a, t]

theorem flatten_map_range_length (f : Nat → Word) (n : Nat) (h : ∀ i < n, (f i).length = 4) :
    ((List.range n).map f).flatten.length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]; omega

theorem expandedKey_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    expandedKey key = ((List.range (4 * (key.length / 4 + 6) + 4)).map (W key)).flatten := by
  have hk0 : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold expandedKey
  rcases keyExpansion_eq_map key (by omega) with h | h
  · rw [h, show 4 * (key.length / 4 + 7 - 1) + 4 = 4 * (key.length / 4 + 6) + 4 by omega]
  · omega

theorem expandedKey_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (expandedKey key).length = 16 * (key.length / 4 + 7) := by
  rw [expandedKey_eq key hk, flatten_map_range_length _ _ (fun i hi => W_length key hk i hi)]
  omega

end AesGcmDebianAll.CaesKey
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainDefs
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the data of a run and the loop invariants

The function is `libcrypto-lib-bsaes-armv8.o` offset `0x10a0`, text-block offset
`0x11900 + 0x10a0 = 76192`; `Af pl k` is the address of byte `k` of the function (object offset
`0x10a0 + k`).

* blocks `< 8` (`b.lo 0x1278`): a 96-byte frame and a loop calling `AES_encrypt` on the counter
  block at `sp + 0x50` (`SInv` at `0x12a8`, `SExit` at `0x12dc`);
* blocks `≥ 8`: an 80-byte save area, the bit-sliced key schedule at `T = sp₀ - (128 nr - 16)`
  (`_bsaes_key_convert`), then a loop of `_bsaes_encrypt8_alt` on 8 counters (`BigInv` at `0x1120`,
  `BigMid` at `0x1158` after the call, `BigExit` at `0x124c`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebian.Sp80038D

/-! ## Addresses -/

/-! ## GCTR block by block (as `AesGcmDebian.Ctr` of the `aes_v8` proofs, which cannot be imported
beside the bsaes modules) -/

theorem incN_succ (n : Nat) (X : BitVec 128) : incN (n + 1) X = inc32 (incN n X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact ih (inc32 X)

theorem chunks16_blocks (x : List (BitVec 8)) (n : Nat) (h : x.length = 16 * n) :
    chunks16 x = (List.range n).map fun i => (x.drop (16 * i)).take 16 := by
  unfold chunks16; rw [h, show (16 * n + 15) / 16 = n by omega]

theorem gctr_eq_out (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat)
    (h : x.length = 16 * n) : gctr key icb x = out key icb x n := by
  have : ∀ m, ((List.range m).map fun i => (x.drop (16 * i)).take 16).foldl
      (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
        (acc.1 ++ Fips197.xorBytes Xi (Fips197.encrypt key (bytesOfBlock acc.2)), inc32 acc.2))
      ([], icb) = (out key icb x m, incN m icb) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      rw [incN_succ]
      simp [out, List.range_succ, List.flatMap_append, outBlk]
  unfold gctr
  rw [chunks16_blocks x n h, this n]

theorem out_succ (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat) :
    out key icb x (n + 1) = out key icb x n ++ outBlk key icb x n := by
  simp [out, List.range_succ, List.flatMap_append]

theorem out_length (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat)
    (h : ∀ i < n, (outBlk key icb x i).length = 16) : (out key icb x n).length = 16 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [out_succ, List.length_append, ih (fun i hi => h i (by omega)), h n (by omega)]; omega

/-! ## Values -/

/-! ## The data of a run -/

/-! ## The 8-block path -/

/-! ## The small path (blocks < 8) -/

end AesGcmDebianAll.Bs.Main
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

theorem aes_reloc : opensslDebianAesGcmAllText.relocAt? (F0 + 532) =
    some { off := F0 + 532, kind := .call26, sym := "AES_encrypt" } := by decide +kernel

theorem aes_b2b : opensslDebianAesGcmAllText.b2bNext?
    { off := F0 + 532, kind := .call26, sym := "AES_encrypt" } = none := by decide +kernel

theorem aes_word : opensslDebianAesGcmAllText.wordAt (F0 + 532) = 0x94000000#32 := by
  have := wordAt_of_slice sl 133 (by rw [words_length]; omega)
  rw [this]; rfl

theorem aes_lookup : lookup "AES_encrypt" opensslDebianAesGcmAllText.symbols = some 70080 := by
  unfold opensslDebianAesGcmAllText; decide +kernel

/-- The `bl AES_encrypt` at `0x12b4`. -/
theorem bl_aes {cpu : V2.Cpu} (hE : EnvOk pl ex) {s0 : State} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hrun : s0.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 70080)
      (AesGcmAllFw.upd r 30#5 (Af pl 536)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (Af pl 532) r sp ps m v) Q := by
  have f := fetch_bl (AesGcmAllFw.placeable hE) hCL aes_reloc rfl aes_b2b aes_word
  refine Reach.mk hrun f ?_
  rw [ex_bl, target_symbol rfl rfl aes_lookup]
  unfold Af
  rw [pc4, show pl.base + BitVec.ofNat 64 (F0 + 532) + (pl.base + BitVec.ofNat 64 70080 -
      (pl.base + BitVec.ofNat 64 (F0 + 532))) = pl.base + BitVec.ofNat 64 70080 by
      rw [BitVec.add_comm, BitVec.sub_add_cancel]]
  exact h

end

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainMath
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the math stubs of the Blueprint -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

/-! ## `REV32` -/

/-! ## The model keeps `v11`-`v15` -/

/-! ## The C key schedule -/

/-! ## Counters -/

theorem inc32_split (X : BitVec 128) :
    inc32 X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32) := by
  have low : ((X + 1#128).extractLsb' 0 32) = X.extractLsb' 0 32 + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [← low]
  unfold inc32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : ∀ j, j < 128 → (0xffffffff#128).getLsbD j = decide (j < 32) := by
    intro j hj
    rw [show (0xffffffff#128) = BitVec.ofNat 128 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    simp [hj]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_append, m i hi]
  by_cases h : i < 32
  · simp [h, hi, BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]
  · simp [h, hi, BitVec.getLsbD_extractLsb', show 32 + (i - 32) = i by omega,
      show i - 32 < 96 by omega, -BitVec.getLsbD_eq_getElem]

theorem incN_split (n : Nat) (X : BitVec 128) :
    incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n) := by
  induction n with
  | zero =>
    simp only [incN]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h : i < 32
    · simp [h, BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]
    · simp [h, BitVec.getLsbD_extractLsb', show 32 + (i - 32) = i by omega,
        show i - 32 < 96 by omega, -BitVec.getLsbD_eq_getElem]
  | succ n ih =>
    have hi : ∀ (a : BitVec 96) (b : BitVec 32), (a ++ b : BitVec 128).extractLsb' 32 96 = a ∧
        (a ++ b : BitVec 128).extractLsb' 0 32 = b := by
      intro a b
      constructor
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi, -BitVec.getLsbD_eq_getElem]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi, -BitVec.getLsbD_eq_getElem]
    rw [incN_succ, ih, inc32_split, (hi _ _).1, (hi _ _).2, BitVec.add_assoc,
      ← BitVec.ofNat_add]

theorem bytesOfBlock_blockOfBytes (bs : List (BitVec 8)) (hl : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  apply List.ext_getElem (by simp [bytesOfBlock, hl])
  intro i h1 h2
  have hi : i < 16 := by simpa [bytesOfBlock] using h1
  simp only [bytesOfBlock, List.getElem_map, List.getElem_range]
  have := AesGcmPort.blockOfBytes_byte bs hl (15 - i) (by omega)
  simp only [AesGcmPort.byte] at this
  rw [this]
  congr 1; omega

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS0
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: step lemmas for the epilogues, the small path and the
8-block store (instruction shapes the shared files lack) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `LDR Wt, [Xn, #off]`. -/
theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

/-- `REV Wd, Wn`. -/
theorem ex_rev_w (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (AesGcmAllFw.upd r d (((rev32_64 (((r n).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, hn]

/-- `STR Wt, [sp, #off]`. -/
theorem ex_strw_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (sp + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ht,
    Memory.writeSized, AddrMode.baseReg]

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

/-- `LDR Qt, [Xn]`. -/
theorem ex_ldrq_0 (t n : BitVec 5) (hn : n ≠ 31#5) (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset (.gpr n) 0#64)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v t (m.read128 (r n))) := by
  have := ex_ldrq_off (svc := svc) (s0 := s0) (pc := pc) (r := r) (sp := sp) (ps := ps) (m := m)
    (v := v) t n hn 0#64 (by rw [BitVec.add_zero]; exact hc)
  rw [this, BitVec.add_zero]

end exec

end AesGcmDebianAll.Bs.Main

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

/-! ## Memory helpers -/

/-- A 16-byte store over 16 owned bytes. -/
theorem wr16 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = 16) (w : BitVec 128) :
    m.canWrite a 16 = true ∧ m.write128 a w ⊨ (a ↦ₛ AesGcmDebian.leBytes 16 w) ∗ F := by
  have h := sat_write128 hs 0 (by omega) w
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h
  have e : splice bs 0 (AesGcmDebian.leBytes 16 w) = AesGcmDebian.leBytes 16 w := by
    simp [splice, leBytes_length, hl]
  rw [e] at h
  exact h

/-- A 64-bit load inside owned bytes. -/
theorem rd64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (hl : off + 8 ≤ bs.length) (w : BitVec 64)
    (h : (bs.drop off).take 8 = unpack64 w) :
    m.read64 (a + BitVec.ofNat 64 off) = w ∧ m.canRead (a + BitVec.ofNat 64 off) 8 = true := by
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 8) ∗
        ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 8 (by simp; omega), List.drop_drop, add_add_ofNat]
  rw [e1, h, ← pointsTo64_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ w) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  exact ⟨(sat64_read hs').1, (sat64_read hs').2.1⟩

/-- A region and the owned bytes right after it, as one region. -/
theorem region_snoc {m : Memory} {a : BitVec 64} {n : Nat} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ memRegion a n ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs) ∗ F)
    (hn : n + bs.length < 2 ^ 64) : m ⊨ memRegion a (n + bs.length) ∗ F := by
  have h1 : m ⊨ (memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) bs.length) ∗ F := by
    rw [sepConj_assoc]
    have := sat_sep_mono (Satisfies.of_eq hs (Q := ((a + BitVec.ofNat 64 n) ↦ₛ bs) ∗
      (memRegion a n ∗ F)) (by ac_rfl)) (bytes_entails_memRegion _ bs)
    exact Satisfies.of_eq this (by ac_rfl)
  exact sat_sep_mono h1 (memRegion_merge a _ n bs.length rfl (by omega) (by omega))

/-- The `ret` of an epilogue: the caller's goal from `Fin`. -/
theorem fin_ret {cpu : V2.Cpu} (c : Run) {Q : State → Prop} (hQ : Fin c Q) {sb : State}
    (hrun : sb.status = .Running) {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hf : (P c.pl c.ex).fetchMem m pc = some (.ret (.gpr 30#5)))
    (h30 : r 30#5 = c.s0.regs.regs 30#5) (hsp : sp = c.s0.sp)
    (hm : c.Mem m c.n (memRegion c.T (frB c.nr))) (hk : c.Kept r v) :
    Reach cpu (P c.pl c.ex) (mkS sb pc r sp ps m v) Q := by
  refine Reach.mk hrun hf ?_
  rw [ex_ret, h30, hsp]
  exact Reach.done (hQ sb r ps m v hrun hm hk)

theorem nr_cases' (c : Run) : c.nr = 10 ∨ c.nr = 12 ∨ c.nr = 14 := by
  have := c.hkey.1; unfold KeyLenOk at this; unfold Run.nr rounds; omega

theorem frB_ge (c : Run) : 1264 ≤ frB c.nr ∧ frB c.nr ≤ 1776 := by
  rcases nr_cases' c with h | h | h <;> simp [frB, h]

/-- An address inside the contract frame, from its bottom `T`. -/
theorem T_add (c : Run) (j : Nat) (hj : j ≤ frB c.nr) :
    c.T + BitVec.ofNat 64 (frB c.nr - j) = c.s0.sp - BitVec.ofNat 64 j := by
  have hf := frB_ge c
  unfold Run.T
  apply BitVec.eq_of_toNat_eq
  have hs := c.s0.sp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show frB c.nr - j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show frB c.nr < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  omega

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS1
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the small path's epilogue (`0x12dc`-`0x12f8`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem ssave_slice (s0 : State) (sv : List (BitVec 8)) (h : sv.take 56 = ssave s0) (i : Nat)
    (hi : i < 7) :
    (sv.drop (8 * i)).take 8 = unpack64 ([s0.regs.regs 29#5, s0.regs.regs 30#5, s0.regs.regs 19#5,
      s0.regs.regs 20#5, s0.regs.regs 21#5, s0.regs.regs 22#5, s0.regs.regs 23#5].getD i 0) := by
  have e : (sv.drop (8 * i)).take 8 = ((sv.take 56).drop (8 * i)).take 8 := by
    rw [List.drop_take, List.take_take]; congr 1; omega
  rw [e, h]
  interval_cases i <;> simp [ssave, unpack64]

theorem small_exit_pf (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {sv ob cb : List (BitVec 8)} (hC : (P c.pl c.ex).CodeLoaded m)
    (hX : SExit c r v m sv ob cb) {Q : State → Prop} (hQ : Fin c Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 572) r (c.s0.sp - 96#64) ps m v) Q := by
  have hal : (c.s0.sp - 96#64) &&& 0b1111#64 = 0#64 := al16_sub c.s0.sp 96 rfl (by decide) c.hal
  have hm := hX.mem
  unfold Run.Mem smallStack at hm
  have e64 : c.s0.sp - 96#64 + 64#64 = c.s0.sp - 32#64 := by bv_omega
  have e80 : c.s0.sp - 32#64 + 16#64 = c.s0.sp - 16#64 := by bv_omega
  refine Reach.mk hrun (ft hE hC 143 (by decide) (by decide)
    (.simdImmShift true false 0#4 0#3 0x1c#5 0#5 0#5) (by decide +kernel)) ?_
  rw [E8.ex_movi, Af4]
  refine Reach.mk hrun (ft hE hC 144 (by decide) (by decide)
    (.simdImmShift true false 0#4 0#3 0x1c#5 0#5 1#5) (by decide +kernel)) ?_
  rw [E8.ex_movi, Af4]
  -- the two blocks at `sp + 0x40`
  set Z : BitVec 128 := rep8 (0#3 ++ 0#5) with hZ
  set RS : SepProp := (c.O ↦ₛ c.y c.n) ∗ c.J ∗ ((c.s0.sp - 96#64) ↦ₛ sv) ∗
    memRegion c.T (frB c.nr - 96) ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗
    roData c.pl ∗ c.R with hRS
  have h1 := wr16 (Satisfies.of_eq hm (Q := ((c.s0.sp - 32#64) ↦ₛ ob) ∗ ((c.s0.sp - 16#64) ↦ₛ cb) ∗ RS)
    (by rw [hRS]; ac_rfl)) hX.hob Z
  have h2 := wr16 (Satisfies.of_eq h1.2 (Q := ((c.s0.sp - 16#64) ↦ₛ cb) ∗ ((c.s0.sp - 32#64) ↦ₛ leBytes 16 Z) ∗ RS)
    (by ac_rfl)) hX.hcb Z
  have h0 := (wr16 (Satisfies.of_eq hm (Q := ((c.s0.sp - 16#64) ↦ₛ cb) ∗ ((c.s0.sp - 32#64) ↦ₛ ob) ∗ RS)
    (by rw [hRS]; ac_rfl)) hX.hcb Z).1
  refine Reach.mkC hrun hC (ft hE hC 145 (by decide) (by decide)
    (.stpSimd .Q128 0#5 1#5 (.Offset .sp 0x40#64)) (by decide +kernel)) fun hC1 => ?_
  rw [ex_stpq_sp 0#5 1#5 _ hal (by rw [e64]; exact h1.1) (by rw [e64, e80]; exact h0), Af4]
    at hC1 ⊢
  simp only [mkS_mem] at hC1
  set A : BitVec 64 := c.s0.sp - 96#64 with hA
  have hv0 : AesGcmAllFw.upd (AesGcmAllFw.upd v 0#5 Z) 1#5 Z 0#5 = Z := by simp
  have hv1 : AesGcmAllFw.upd (AesGcmAllFw.upd v 0#5 Z) 1#5 Z 1#5 = Z := by simp
  rw [hv0, hv1, e64, e80] at hC1 ⊢
  set m2 := (m.write128 (c.s0.sp - 32#64) Z).write128 (c.s0.sp - 16#64) Z with hm2d
  have hm2 : m2 ⊨ ((c.s0.sp - 16#64) ↦ₛ leBytes 16 Z) ∗ ((c.s0.sp - 32#64) ↦ₛ leBytes 16 Z) ∗ RS :=
    h2.2
  have hsv : m2 ⊨ (A ↦ₛ sv) ∗ ((c.s0.sp - 16#64) ↦ₛ leBytes 16 Z) ∗ ((c.s0.sp - 32#64) ↦ₛ leBytes 16 Z) ∗
      (c.O ↦ₛ c.y c.n) ∗ c.J ∗ memRegion c.T (frB c.nr - 96) ∗ bytesIn c.roK c.K c.ks ∗
      bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R := Satisfies.of_eq hm2 (by rw [hRS]; ac_rfl)
  have hl := hX.hsv.1
  have q := fun i (hi : i < 7) => rd64 hsv (8 * i) (by omega) _ (ssave_slice c.s0 sv hX.hsv.2 i hi)
  obtain ⟨q29, c29⟩ := q 0 (by omega)
  obtain ⟨q30, c30⟩ := q 1 (by omega)
  obtain ⟨q19, c19⟩ := q 2 (by omega)
  obtain ⟨q20, c20⟩ := q 3 (by omega)
  obtain ⟨q21, c21⟩ := q 4 (by omega)
  obtain ⟨q22, c22⟩ := q 5 (by omega)
  obtain ⟨q23, c23⟩ := q 6 (by omega)
  simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.reduceMul] at q29 c29 q30 c30 q19 c19 q20 c20 q21 c21 q22 c22 q23 c23
  have a0 : A = A + BitVec.ofNat 64 0 := (BitVec.add_zero A).symm
  have a8 : A + 8#64 = A + BitVec.ofNat 64 8 := rfl
  have a16 : A + 0x10#64 = A + BitVec.ofNat 64 16 := rfl
  have a24 : A + 0x10#64 + 8#64 = A + BitVec.ofNat 64 24 := by rw [a16, add_add_ofNat]
  have a32 : A + 0x20#64 = A + BitVec.ofNat 64 32 := rfl
  have a40 : A + 0x20#64 + 8#64 = A + BitVec.ofNat 64 40 := by rw [a32, add_add_ofNat]
  have a48 : A + 0x30#64 = A + BitVec.ofNat 64 48 := rfl
  refine Reach.mk hrun (ft hE hC1 146 (by decide) (by decide)
    (.ldr .W64 .X64 false (.gpr 23#5) (.Offset .sp 0x30#64)) (by decide +kernel)) ?_
  rw [ex_ldr64_sp 23#5 (by decide) _ hal (by rw [a48]; exact c23), Af4, a48, q23]
  refine Reach.mk hrun (ft hE hC1 147 (by decide) (by decide)
    (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) (by decide +kernel)) ?_
  rw [ex_ldp64_sp 21#5 22#5 (by decide) (by decide) _ hal (by rw [a32]; exact c21)
    (by rw [a40]; exact c22), Af4, a40, a32, q21, q22]
  refine Reach.mk hrun (ft hE hC1 148 (by decide) (by decide)
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by decide +kernel)) ?_
  rw [ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal (by rw [a16]; exact c19)
    (by rw [a24]; exact c20), Af4, a24, a16, q19, q20]
  refine Reach.mk hrun (ft hE hC1 149 (by decide) (by decide)
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x60#64)) (by decide +kernel)) ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [a0]; exact c29)
    (by rw [a8]; exact c30), Af4, a8, q30]
  rw [← a0] at q29
  rw [q29]
  refine fin_ret c hQ hrun (ft hE hC1 150 (by decide) (by decide) (.ret (.gpr 30#5))
    (by decide +kernel)) (by simp) (by rw [hA]; bv_omega) ?_ ?_
  · have hf := frB_ge c
    have lz : (leBytes 16 Z).length = 16 := leBytes_length 16 Z
    have t1 := T_add c 96 (by omega)
    have t2 := T_add c 32 (by omega)
    have t3 := T_add c 16 (by omega)
    set FR : SepProp := (c.O ↦ₛ c.y c.n) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗
        bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R with hFR
    have g1 : m2 ⊨ memRegion c.T (frB c.nr - 96) ∗ ((c.T + BitVec.ofNat 64 (frB c.nr - 96)) ↦ₛ sv) ∗
        ((c.s0.sp - 32#64) ↦ₛ leBytes 16 Z) ∗ ((c.s0.sp - 16#64) ↦ₛ leBytes 16 Z) ∗ FR := by
      rw [t1, ← hA, hFR]; exact Satisfies.of_eq hsv (by ac_rfl)
    have g2 := region_snoc g1 (by omega)
    rw [hl, show frB c.nr - 96 + 64 = frB c.nr - 32 by omega, ← t2] at g2
    have g3 := region_snoc g2 (by rw [lz]; omega)
    rw [lz, show frB c.nr - 32 + 16 = frB c.nr - 16 by omega, ← t3] at g3
    have g4 := region_snoc g3 (by rw [lz]; omega)
    rw [lz, show frB c.nr - 16 + 16 = frB c.nr by omega] at g4
    unfold Run.Mem
    rw [hFR] at g4
    exact Satisfies.of_eq g4 (by ac_rfl)
  · refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
    · have hk : i = BitVec.ofNat 5 i.toNat := by simp
      generalize hj : i.toNat = j at hk h1 h2
      subst hk
      interval_cases j <;> simp <;> exact hX.high _ (by decide) (by decide)
    · have n0 : i ≠ 0#5 := fun e => by subst e; simp at h1
      have n1 : i ≠ 1#5 := fun e => by subst e; simp at h1
      rw [AesGcmAllFw.upd_ne _ _ n1, AesGcmAllFw.upd_ne _ _ n0]
      exact hX.vhigh i h1 h2

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Gcm128.B_Within
/-! # Bounded assertions: the `UserSpace.within` side of a call

A callee's precondition is stated under `UserSpace.within`. `Bnd P` says every heap satisfying `P` has
all its bytes below `2^48`; it is closed under `∗` and holds for owned bytes in a `UserSpace.Range`.
`within_pre` turns `P ∗ F` and `Bnd P` into `within P ∗ F`. At a function entry, `Rng_of_within`
recovers the `Range` of an owned block from `within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact AesGcmAllArm.heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_pure (p : Prop) : Bnd ⌜p⌝ := by
  intro h hh
  rw [hh.1]; exact AesGcmAllArm.heapOk_empty

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact AesGcmAllArm.heapOk_empty

theorem Range_add_ofNat {a : BitVec 64} {n o k : Nat} (h : UserSpace.Range a n) (hk : o + k ≤ n) :
    UserSpace.Range (a + BitVec.ofNat 64 o) k := by
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Addr_of_range {a : BitVec 64} {n : Nat} (h : UserSpace.Range a n) (hn : 0 < n) :
    UserSpace.Addr a := by
  unfold UserSpace.Range at h; unfold UserSpace.Addr; omega

theorem heapOk_singleton (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singleton a b) := by
  intro x hx
  simp only [Heap.singleton] at hx
  by_cases e : x = a
  · rw [e]; exact h
  · simp [e] at hx

theorem heapOk_singletonRO (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singletonRO a b) := by
  intro x hx
  simp only [Heap.singletonRO] at hx
  by_cases e : x = a
  · rw [e]; exact h
  · simp [e] at hx

theorem Bnd_bytes : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytes
    refine Bnd_sep ?_ (Bnd_bytes bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singleton a b := hx
      rw [this]
      exact heapOk_singleton _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem Bnd_bytesRO : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ᵣ bs)
  | [], a, _ => by
    unfold pointsToBytesRO; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytesRO
    refine Bnd_sep ?_ (Bnd_bytesRO bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singletonRO a b := hx
      rw [this]
      exact heapOk_singletonRO _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem Bnd_memRegion (a : BitVec 64) (n : Nat) (h : UserSpace.Range a n) : Bnd (memRegion a n) := by
  intro x hx
  have := AesGcmAllArm.memRegion_within a n x
    (SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, x, Heap.disjoint_empty_left x,
      (Heap.union_empty_left x).symm, ⟨rfl, h⟩, hx⟩)
  exact this.2


theorem Bnd_memRegion' (a : BitVec 64) (n : Nat) (h : 0 < n → UserSpace.Range a n) :
    Bnd (memRegion a n) := by
  by_cases hn : n = 0
  · subst hn
    intro x hx
    obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hx
    have hr : x = regionHeap a 0 m := hm
    intro y hy
    rcases hy with hy | hy <;> rw [hr] at hy <;> simp [regionHeap, InRegion] at hy
  · exact Bnd_memRegion a n (h (by omega))

theorem Bnd_bytes' : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (0 < bs.length → UserSpace.Range a bs.length) → Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => Bnd_bytes _ a (h (by simp))

theorem Bnd_bytesIn' (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8))
    (h : 0 < bs.length → UserSpace.Range a bs.length) : Bnd (bytesIn ro a bs) := by
  unfold bytesIn; cases ro
  · exact Bnd_bytes' bs a h
  · cases bs with
    | nil => unfold pointsToBytesRO; exact Bnd_emp
    | cons b bs => exact Bnd_bytesRO _ a (h (by simp))

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem bytes_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ₛ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytes at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singleton a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singleton]
    · have := bytes_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp

theorem bytesRO_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ᵣ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytesRO at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singletonRO a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singletonRO]
    · have := bytesRO_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp


theorem sepAll_cons (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem Bnd_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    (h : ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length) :
    Bnd (sepAll (l.map fun d => g d ↦ᵣ f d)) := by
  induction l with
  | nil => simp only [List.map_nil, sepAll]; exact Bnd_emp
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons]
    refine Bnd_sep ?_ (ih fun e he => h e (List.mem_cons_of_mem _ he))
    cases hf : f d with
    | nil => simp only [pointsToBytesRO]; exact Bnd_emp
    | cons b bs =>
      refine Bnd_bytesRO _ _ ?_
      have := h d (List.mem_cons_self) (by rw [hf]; simp)
      rwa [hf] at this

end AesGcmAll128.B
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS3
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: `AES_encrypt`'s precondition at the small loop's call -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D
open AesGcmAll128.B (Bnd Bnd_sep Bnd_pure Bnd_bytes' Bnd_memRegion' within_pre Range_add_ofNat)

/-- Splitting a region at `n`. -/
theorem region_split {m : Memory} {a : BitVec 64} {n k : Nat} {F : SepProp}
    (h : m ⊨ memRegion a (n + k) ∗ F) (hnk : n + k < 2 ^ 64) :
    m ⊨ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k ∗ F := by
  have := sat_sep_mono h (memRegion_split a n k hnk)
  rw [sepConj_assoc] at this; exact this

theorem frame_range (c : Run) (o len : Nat) (h : o + len ≤ frB c.nr) :
    UserSpace.Range (c.T + BitVec.ofNat 64 o) len := by
  have hfr := c.hfr
  have e : frK c.key.length = frB c.nr := rfl
  rw [e] at hfr
  exact Range_add_ofNat hfr h

theorem small_call_pre_pf (c : Run) {k : Nat} {r : BitVec 5 → BitVec 64}
    {v : BitVec 5 → BitVec 128} {m : Memory} {sv ob : List (BitVec 8)}
    (hI : SInv c k r v m sv ob) (sb : State) (tgt : BitVec 64) (ps : PState) :
    m ⊨ UserSpace.within (encryptCSpec.pre (gAes' c k ob)
        (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v) ∗ roData c.pl) ∗ sframe' c k sv := by
  have hf := frB_ge c
  have e0 : (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v).readReg64 .x0 = c.s0.sp - 16#64 := by
    simp [sprep']
  have e1 : (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v).readReg64 .x1 = c.s0.sp - 32#64 := by
    simp [sprep']
  have e2 : (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v).readReg64 .x2 = c.K := by
    simp [sprep']
  have hl : (bytesOfBlock (incN k c.icb)).length = 16 := by simp [bytesOfBlock]
  have bf : ∀ (a : BitVec 64) (bs : List (BitVec 8)), bytesIn false a bs = (a ↦ₛ bs) := fun _ _ => rfl
  have e176 : c.s0.sp - 96#64 - BitVec.ofNat 64 80 = c.s0.sp - BitVec.ofNat 64 176 := by bv_omega
  have key : (encryptCSpec.pre (gAes' c k ob) (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v) ∗
      roData c.pl) = ⌜KeySchedOkC c.key c.ks ∧ (bytesOfBlock (incN k c.icb)).length = 16 ∧
        ob.length = 16⌝ ∗ ((c.s0.sp - 16#64) ↦ₛ bytesOfBlock (incN k c.icb)) ∗
        ((c.s0.sp - 32#64) ↦ₛ ob) ∗ memRegion (c.s0.sp - BitVec.ofNat 64 176) 80 ∗
        (bytesIn c.roK c.K c.ks ∗ roData c.pl) := by
    simp only [encryptCSpec, gAes', e0, e1, e2, ioPre, stackFrame, mkS_sp, bf, e176]
    ac_rfl
  rw [key]
  have t176 := T_add c 176 (by omega)
  have t32 := T_add c 32 (by omega)
  have t16 := T_add c 16 (by omega)
  have hm := hI.mem
  unfold Run.Mem smallStack at hm
  have hm1 : m ⊨ memRegion c.T (frB c.nr - 176 + 80) ∗ ((c.s0.sp - 96#64) ↦ₛ sv) ∗
      ((c.s0.sp - 32#64) ↦ₛ ob) ∗ ((c.s0.sp - 16#64) ↦ₛ bytesOfBlock (incN k c.icb)) ∗
      (c.O ↦ₛ c.y k) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R := by
    rw [show frB c.nr - 176 + 80 = frB c.nr - 96 by omega]
    exact Satisfies.of_eq hm (by ac_rfl)
  have hm2 := region_split hm1 (by omega)
  rw [t176] at hm2
  refine within_pre ?_ ?_
  · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
      (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_memRegion' _ _ fun _ => ?_) c.hW)))
    · rw [hl, ← t16]; exact frame_range c _ _ (by omega)
    · rw [hI.hob, ← t32]; exact frame_range c _ _ (by omega)
    · rw [← t176]; exact frame_range c _ _ (by omega)
  · rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨c.hkey, hl, hI.hob⟩, ?_⟩
    unfold sframe'
    exact Satisfies.of_eq hm2 (by ac_rfl)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS4
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the small path's entry (`0x10a0`-`0x10a8`, `0x1278`-`0x12a4`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-! ## Helpers -/

theorem region_bytes {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (hn : n < 2 ^ 64) :
    ∃ bs : List (BitVec 8), bs.length = n ∧ m ⊨ (a ↦ₛ bs) ∗ F := by
  have h' := sat_sep_mono h (memRegion_entails_bytes a n hn)
  rw [sepExists_sepConj] at h'
  obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc] at hb
  obtain ⟨hl, hb⟩ := sat_pure_sep.mp hb
  exact ⟨bs, hl, hb⟩

/-- Peel `k` owned bytes off the bottom of a region at `A + j`. -/
theorem peel {m : Memory} {A : BitVec 64} {j k n : Nat} {F : SepProp}
    (h : m ⊨ memRegion (A + BitVec.ofNat 64 j) (k + n) ∗ F) (hkn : k + n < 2 ^ 64) :
    ∃ bs : List (BitVec 8), bs.length = k ∧
      m ⊨ memRegion (A + BitVec.ofNat 64 (j + k)) n ∗ ((A + BitVec.ofNat 64 j) ↦ₛ bs) ∗ F := by
  have h1 := region_split h hkn
  rw [add_add_ofNat] at h1
  obtain ⟨bs, hl, hb⟩ := region_bytes h1 (by omega)
  exact ⟨bs, hl, Satisfies.of_eq hb (by ac_rfl)⟩

/-- A 64-bit store over 8 owned bytes. -/
theorem w64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = 8) (w : BitVec 64) :
    m.canWrite a 8 = true ∧ m.write64 a w ⊨ (a ↦ₛ unpack64 w) ∗ F := by
  have h := sat_write64' hs 0 (by omega) w
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h
  have e : splice bs 0 (unpack64 w) = unpack64 w := by simp [splice, hl]
  rw [e] at h
  exact h

theorem bv32_of_bytes (x y : BitVec 32) (h : ∀ j, j < 4 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun z => z.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show 8 * (i / 8) + i % 8 = i by omega] at this
  simpa [Nat.mod_lt i (by decide : 0 < 8)] using this

theorem rev_byte (x : BitVec 32) (j : Nat) (hj : j < 4) :
    ((rev32_64 (x.zeroExtend 64)).truncate 32).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (3 - j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold rev32_64
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp

/-- The counter word as `ldr w23, [x4, #12]; rev w23, w23` loads it. -/
theorem ctrw_load (c : Run) {m : Memory} (h : Readable m c.IV c.ivb) :
    (rev32_64 (((m.read32 (c.IV + 0xc#64)).zeroExtend 64).truncate 32 |>.zeroExtend 64)).truncate 32 =
      c.ctrw := by
  have hl := c.hivl
  have e : ((m.read32 (c.IV + 0xc#64)).zeroExtend 64).truncate 32 = m.read32 (c.IV + 0xc#64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]
  rw [e]
  apply bv32_of_bytes; intro j hj
  rw [rev_byte _ _ hj]
  have h1 := read32_of h 12 (by omega) (3 - j) (by omega)
  rw [show (0xc#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, h1]
  have h2 := AesGcmPort.blockOfBytes_byte c.ivb hl j (by omega)
  simp only [AesGcmPort.byte] at h2
  unfold Run.ctrw Run.icb
  have e3 : (BitVec.extractLsb' 0 32 (blockOfBytes c.ivb)).extractLsb' (8 * j) 8 =
      (blockOfBytes c.ivb).extractLsb' (8 * j) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 8 * j + i < 32 by omega]
  rw [e3, h2]
  congr 1; omega

theorem swp {m : Memory} {X Y Z : SepProp} (h : m ⊨ X ∗ (Y ∗ Z)) : m ⊨ Y ∗ (X ∗ Z) :=
  Satisfies.of_eq h (by ac_rfl)

theorem nxt {m : Memory} {X Y Z W : SepProp} (h : m ⊨ X ∗ (Y ∗ (Z ∗ W))) : m ⊨ Z ∗ ((X ∗ Y) ∗ W) :=
  Satisfies.of_eq h (by ac_rfl)

theorem app8 (a : BitVec 64) (l rest : List (BitVec 8)) (hl : l.length = 8) :
    (a ↦ₛ (l ++ rest)) = (a ↦ₛ l) ∗ ((a + 8#64) ↦ₛ rest) := by
  rw [pointsToBytes_append, hl]

theorem iv_readable (c : Run) {m : Memory} {X : SepProp} {k : Nat}
    (h : m ⊨ X ∗ ((c.O ↦ₛ c.y k) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗
      roData c.pl ∗ c.R)) : Readable m c.IV c.ivb :=
  readable_of_bytesIn (ro := c.roV) (F := X ∗ (c.O ↦ₛ c.y k) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗ roData c.pl ∗ c.R)
    (Satisfies.of_eq h (by ac_rfl))

theorem cc_cmp' (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, c_eq]
  by_cases h : y.toNat ≤ x.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem lo472 (pl : Placement) : Af pl 8 + 0x1d0#64 = Af pl 472 := by
  unfold Af; bv_omega

theorem leBytes_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (hl : bs.length = 16) : leBytes 16 (m.read128 a) = bs := by
  apply List.ext_getElem (by simp [leBytes, hl])
  intro j h1 h2
  have hj : j < 16 := by simpa [leBytes] using h1
  have := read128_of h 0 (by omega) j hj
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
  simp only [leBytes, List.getElem_map, List.getElem_range]
  rw [this]; simp

theorem small_entry_pf (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex)
    (hpc : c.s0.pc = Af c.pl 0) (hC : (P c.pl c.ex).CodeLoaded c.s0.mem) (h8 : c.n < 8)
    (hr : c.s0.regs.regs 0#5 = c.I ∧ c.s0.regs.regs 1#5 = c.O ∧
      c.s0.regs.regs 2#5 = BitVec.ofNat 64 c.n ∧ c.s0.regs.regs 3#5 = c.K ∧ c.s0.regs.regs 4#5 = c.IV) (hm : c.Mem c.s0.mem 0 (memRegion c.T (frB c.nr)))
    {Q : State → Prop}
    (h : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (sv ob : List (BitVec 8)), SInv c 0 r v m sv ob → (P c.pl c.ex).CodeLoaded m →
      Reach cpu (P c.pl c.ex) (mkS c.s0 (Af c.pl 520) r (c.s0.sp - 96#64) ps m v) Q) :
    Reach cpu (P c.pl c.ex) c.s0 Q := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hr
  have hrun := c.hrun
  have hf := frB_ge c
  have hn := c.hn1
  refine Reach.congr (mkS_self c.s0) ?_
  rw [hpc]
  set r := c.s0.regs.regs with hrd
  set v := c.s0.vregs.regs with hvd
  refine Reach.mk hrun (ft hE hC 0 (by decide) (by decide) (.hint 0x22#7) (by decide +kernel)) ?_
  rw [ex_hint, Af4]
  refine Reach.mk hrun (ft hE hC 1 (by decide) (by decide)
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 8#12 false) (by decide +kernel)) ?_
  rw [ex_cmp_imm 2#5 (by decide), Af4]
  refine Reach.mk hrun (ft hE hC 2 (by decide) (by decide) (.bCond .CC 0x1d0#64) (by decide +kernel)) ?_
  rw [ex_bcond, cc_cmp', h2, decide_eq_true (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega), if_pos rfl, lo472]
  set A : BitVec 64 := c.s0.sp - 96#64 with hA
  have hal : A &&& 0b1111#64 = 0#64 := al16_sub c.s0.sp 96 rfl (by decide) c.hal
  set FR : SepProp := (c.O ↦ₛ c.y 0) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗
    roData c.pl ∗ c.R with hFR
  have g0 : c.s0.mem ⊨ memRegion c.T (frB c.nr - 96 + 96) ∗ FR := by
    rw [show frB c.nr - 96 + 96 = frB c.nr by omega]; unfold Run.Mem at hm; rw [hFR]
    exact Satisfies.of_eq hm (by ac_rfl)
  have g1 := region_split g0 (by omega)
  rw [T_add c 96 (by omega), ← hA] at g1
  have g2 : c.s0.mem ⊨ memRegion (A + BitVec.ofNat 64 0) 96 ∗ (memRegion c.T (frB c.nr - 96) ∗ FR) := by
    rw [BitVec.add_zero]; exact Satisfies.of_eq g1 (by ac_rfl)
  obtain ⟨p0, l0, g⟩ := peel (k := 8) (n := 88) g2 (by norm_num)
  obtain ⟨p1, l1, g⟩ := peel (k := 8) (n := 80) g (by norm_num)
  obtain ⟨p2, l2, g⟩ := peel (k := 8) (n := 72) g (by norm_num)
  obtain ⟨p3, l3, g⟩ := peel (k := 8) (n := 64) g (by norm_num)
  obtain ⟨p4, l4, g⟩ := peel (k := 8) (n := 56) g (by norm_num)
  obtain ⟨p5, l5, g⟩ := peel (k := 8) (n := 48) g (by norm_num)
  obtain ⟨p6, l6, g⟩ := peel (k := 8) (n := 40) g (by norm_num)
  obtain ⟨p7, l7, g⟩ := peel (k := 8) (n := 32) g (by norm_num)
  obtain ⟨ob, lob, g⟩ := peel (k := 16) (n := 16) g (by norm_num)
  obtain ⟨cb, lcb, g⟩ := region_bytes g (by norm_num)
  simp only [Nat.reduceAdd, BitVec.add_zero] at g
  set MR := memRegion c.T (frB c.nr - 96) with hMR
  set ps1 := (AddWithCarry64 (BitVec.ofNat 64 c.n) (~~~BitVec.zeroExtend 64 8#12) true).2 with hps1
  have g3 : c.s0.mem ⊨ (A ↦ₛ p0) ∗ ((A + 8#64) ↦ₛ p1) ∗ ((A + 16#64) ↦ₛ p2) ∗ ((A + 24#64) ↦ₛ p3) ∗
      ((A + 32#64) ↦ₛ p4) ∗ ((A + 40#64) ↦ₛ p5) ∗ ((A + 48#64) ↦ₛ p6) ∗ ((A + 56#64) ↦ₛ p7) ∗
      ((A + 64#64) ↦ₛ ob) ∗ ((A + 80#64) ↦ₛ cb) ∗ (MR ∗ FR) := Satisfies.of_eq g (by ac_rfl)
  have eA : c.s0.sp + 0xffffffffffffffa0#64 = A := by rw [hA]; bv_omega
  -- stp x29, x30, [sp, #-0x60]!
  have q0 := w64 g3 l0 (r 29#5)
  have q1 := w64 (swp q0.2) l1 (r 30#5)
  have c1 := (w64 (swp g3) l1 (r 30#5)).1
  refine Reach.mkC hrun hC (ft hE hC 118 (by decide) (by decide)
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffa0#64)) (by decide +kernel))
    fun hC1 => ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ c.hal (by rw [eA]; exact q0.1)
    (by rw [eA]; exact c1), Af4, eA] at hC1 ⊢
  simp only [mkS_mem] at hC1
  -- stp x19, x20, [sp, #0x10]
  have a16 : A + 0x10#64 = A + 16#64 := rfl
  have a24 : A + 0x10#64 + 8#64 = A + 24#64 := by bv_omega
  have a32 : A + 0x20#64 = A + 32#64 := rfl
  have a40 : A + 0x20#64 + 8#64 = A + 40#64 := by bv_omega
  have a48 : A + 0x30#64 = A + 48#64 := rfl
  have a80 : A + 0x50#64 = A + 80#64 := rfl
  have q2 := w64 (nxt q1.2) l2 (r 19#5)
  have q3 := w64 (nxt q2.2) l3 (r 20#5)
  have c3 := (w64 (nxt (nxt q1.2)) l3 (r 20#5)).1
  refine Reach.mkC hrun hC1 (ft hE hC1 119 (by decide) (by decide)
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by decide +kernel)) fun hC2 => ?_
  rw [ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal (by rw [a16]; exact q2.1)
    (by rw [a24]; exact c3), Af4, a16, a24] at hC2 ⊢
  simp only [mkS_mem] at hC2
  -- stp x21, x22, [sp, #0x20]
  have q4 := w64 (nxt q3.2) l4 (r 21#5)
  have q5 := w64 (nxt q4.2) l5 (r 22#5)
  have c5 := (w64 (nxt (nxt q3.2)) l5 (r 22#5)).1
  refine Reach.mkC hrun hC2 (ft hE hC2 120 (by decide) (by decide)
    (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) (by decide +kernel)) fun hC3 => ?_
  rw [ex_stp64_sp 21#5 22#5 (by decide) (by decide) _ hal (by rw [a32]; exact q4.1)
    (by rw [a40]; exact c5), Af4, a32, a40] at hC3 ⊢
  simp only [mkS_mem] at hC3
  -- str x23, [sp, #0x30]
  have q6 := w64 (nxt q5.2) l6 (r 23#5)
  refine Reach.mkC hrun hC3 (ft hE hC3 121 (by decide) (by decide)
    (.str .X64 (.gpr 23#5) (.Offset .sp 0x30#64)) (by decide +kernel)) fun hC4 => ?_
  rw [ex_str64_sp 23#5 (by decide) _ hal (by rw [a48]; exact q6.1), Af4, a48] at hC4 ⊢
  simp only [mkS_mem] at hC4
  -- the four `mov`s
  refine Reach.mk hrun (ft hE hC4 122 (by decide) (by decide)
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) (by decide +kernel)) ?_
  rw [ex_mov 19#5 0#5 (by decide) (by decide), Af4]
  refine Reach.mk hrun (ft hE hC4 123 (by decide) (by decide)
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0) (by decide +kernel)) ?_
  rw [ex_mov 20#5 1#5 (by decide) (by decide), Af4]
  refine Reach.mk hrun (ft hE hC4 124 (by decide) (by decide)
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0) (by decide +kernel)) ?_
  rw [ex_mov 21#5 2#5 (by decide) (by decide), Af4]
  refine Reach.mk hrun (ft hE hC4 125 (by decide) (by decide)
    (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 3#5) .LSL 0) (by decide +kernel)) ?_
  rw [ex_mov 22#5 3#5 (by decide) (by decide), Af4]
  -- the counter word and the IV
  set m4 := ((((((c.s0.mem.write64 A (r 29#5)).write64 (A + 8#64) (r 30#5)).write64 (A + 16#64)
    (r 19#5)).write64 (A + 24#64) (r 20#5)).write64 (A + 32#64) (r 21#5)).write64 (A + 40#64)
    (r 22#5)).write64 (A + 48#64) (r 23#5) with hm4
  have hm4s : m4 ⊨ ((A ↦ₛ unpack64 (r 29#5)) ∗ ((A + 8#64) ↦ₛ unpack64 (r 30#5)) ∗
      ((A + 16#64) ↦ₛ unpack64 (r 19#5)) ∗ ((A + 24#64) ↦ₛ unpack64 (r 20#5)) ∗
      ((A + 32#64) ↦ₛ unpack64 (r 21#5)) ∗ ((A + 40#64) ↦ₛ unpack64 (r 22#5)) ∗
      ((A + 48#64) ↦ₛ unpack64 (r 23#5)) ∗ ((A + 56#64) ↦ₛ p7) ∗ ((A + 64#64) ↦ₛ ob) ∗
      ((A + 80#64) ↦ₛ cb) ∗ MR) ∗ FR := Satisfies.of_eq q6.2 (by ac_rfl)
  have hIV : Readable m4 c.IV c.ivb := iv_readable c (k := 0) (by rw [hFR] at hm4s; exact hm4s)
  have hl16 := c.hivl
  have k4 : ∀ x19 x20 x21 x22 : BitVec 64, AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd
      (AesGcmAllFw.upd r 19#5 x19) 20#5 x20) 21#5 x21) 22#5 x22 4#5 = c.IV := by
    intros; simp [h4]
  have rd12 : m4.canRead (c.IV + 0xc#64) 4 = true := canRead_slice hIV 12 4 (by omega)
  have rd0 : m4.canRead c.IV 16 = true := by
    have := canRead_slice hIV 0 16 (by omega); rwa [BitVec.add_zero] at this
  refine Reach.mk hrun (ft hE hC4 126 (by decide) (by decide)
    (.ldr .W32 .W32 false (.gpr 23#5) (.Offset (.gpr 4#5) 0xc#64)) (by decide +kernel)) ?_
  rw [ex_ldrw 23#5 4#5 (by decide) (by decide) _ (by rw [k4]; exact rd12), Af4, k4]
  refine Reach.mk hrun (ft hE hC4 127 (by decide) (by decide)
    (.ldrSimd .Q128 1#5 (.Offset (.gpr 4#5) 0#64)) (by decide +kernel)) ?_
  rw [ex_ldrq_0 1#5 4#5 (by decide) (by rw [AesGcmAllFw.upd_ne _ _ (by decide), k4]; exact rd0), Af4,
    AesGcmAllFw.upd_ne _ _ (show (4#5 : BitVec 5) ≠ 23#5 by decide), k4]
  refine Reach.mk hrun (ft hE hC4 128 (by decide) (by decide)
    (.dataProc1 .W32 .REV (.gpr 23#5) (.gpr 23#5)) (by decide +kernel)) ?_
  rw [ex_rev_w 23#5 23#5 (by decide) (by decide), Af4, AesGcmAllFw.upd_same, ctrw_load c hIV]
  have hcb := wr16 (Satisfies.of_eq hm4s (Q := ((A + 80#64) ↦ₛ cb) ∗
      ((A ↦ₛ unpack64 (r 29#5)) ∗ ((A + 8#64) ↦ₛ unpack64 (r 30#5)) ∗
      ((A + 16#64) ↦ₛ unpack64 (r 19#5)) ∗ ((A + 24#64) ↦ₛ unpack64 (r 20#5)) ∗
      ((A + 32#64) ↦ₛ unpack64 (r 21#5)) ∗ ((A + 40#64) ↦ₛ unpack64 (r 22#5)) ∗
      ((A + 48#64) ↦ₛ unpack64 (r 23#5)) ∗ ((A + 56#64) ↦ₛ p7) ∗ ((A + 64#64) ↦ₛ ob) ∗ MR ∗ FR))
      (by ac_rfl)) lcb (m4.read128 c.IV)
  refine Reach.mkC hrun hC4 (ft hE hC4 129 (by decide) (by decide)
    (.strSimd .Q128 1#5 (.Offset .sp 0x50#64)) (by decide +kernel)) fun hC5 => ?_
  rw [ex_strq_sp 1#5 _ hal (by rw [a80]; exact hcb.1), Af4, a80, AesGcmAllFw.upd_same] at hC5 ⊢
  simp only [mkS_mem] at hC5
  set sv := unpack64 (r 29#5) ++ (unpack64 (r 30#5) ++ (unpack64 (r 19#5) ++ (unpack64 (r 20#5) ++
    (unpack64 (r 21#5) ++ (unpack64 (r 22#5) ++ (unpack64 (r 23#5) ++ p7)))))) with hsvd
  have e32 : c.s0.sp - 32#64 = A + 64#64 := by rw [hA]; bv_omega
  have e16 : c.s0.sp - 16#64 = A + 80#64 := by rw [hA]; bv_omega
  have ecb : leBytes 16 (m4.read128 c.IV) = bytesOfBlock (incN 0 c.icb) := by
    rw [leBytes_read128 hIV hl16]; exact (bytesOfBlock_blockOfBytes c.ivb hl16).symm
  have hsvE : (A ↦ₛ sv) = (A ↦ₛ unpack64 (r 29#5)) ∗ ((A + 8#64) ↦ₛ unpack64 (r 30#5)) ∗
      ((A + 16#64) ↦ₛ unpack64 (r 19#5)) ∗ ((A + 24#64) ↦ₛ unpack64 (r 20#5)) ∗
      ((A + 32#64) ↦ₛ unpack64 (r 21#5)) ∗ ((A + 40#64) ↦ₛ unpack64 (r 22#5)) ∗
      ((A + 48#64) ↦ₛ unpack64 (r 23#5)) ∗ ((A + 56#64) ↦ₛ p7) := by
    rw [hsvd, app8 _ _ _ (unpack64_length _), app8 _ _ _ (unpack64_length _),
      show A + 8#64 + 8#64 = A + 16#64 by bv_omega, app8 _ _ _ (unpack64_length _),
      show A + 16#64 + 8#64 = A + 24#64 by bv_omega, app8 _ _ _ (unpack64_length _),
      show A + 24#64 + 8#64 = A + 32#64 by bv_omega, app8 _ _ _ (unpack64_length _),
      show A + 32#64 + 8#64 = A + 40#64 by bv_omega, app8 _ _ _ (unpack64_length _),
      show A + 40#64 + 8#64 = A + 48#64 by bv_omega, app8 _ _ _ (unpack64_length _),
      show A + 48#64 + 8#64 = A + 56#64 by bv_omega]
  refine h _ _ _ _ sv ob ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, lob, ?_⟩ hC5
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp
  · intro i a b
    have n19 : i ≠ 19#5 := fun e => by subst e; simp at a
    have n20 : i ≠ 20#5 := fun e => by subst e; simp at a
    have n21 : i ≠ 21#5 := fun e => by subst e; simp at a
    have n22 : i ≠ 22#5 := fun e => by subst e; simp at a
    have n23 : i ≠ 23#5 := fun e => by subst e; simp at a
    simp [n19, n20, n21, n22, n23] <;> rfl
  · intro i a b
    have n1 : i ≠ 1#5 := fun e => by subst e; simp at a
    simp [n1] <;> rfl
  · simp [hsvd, l7]
  · have e : sv = ssave c.s0 ++ p7 := by simp [hsvd, ssave] <;> rfl
    rw [e, List.take_left' (by simp [ssave])]
  · unfold Run.Mem smallStack
    rw [← hA, e32, e16, ← ecb, hsvE, ← hMR]
    have := hcb.2
    rw [hFR] at this
    exact Satisfies.of_eq this (by ac_rfl)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS5
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: input blocks, output blocks (after the `aes_v8` ctr32 proof's
`Base`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

theorem encrypt_len (c : Run) (p : List (BitVec 8)) : (encrypt c.key p).length = 16 := by
  have h := c.hkey.1
  have hk : (expandedKey c.key).length = 16 * (rounds c.key.length + 1) := by
    rw [AesGcmDebianAll.CaesKey.expandedKey_length c.key h]; unfold rounds; unfold KeyLenOk at h; omega
  unfold Fips197.encrypt cipher xorBytes
  simp only [List.length_zipWith, List.length_take, List.length_drop, hk]
  have : (shiftRows (subBytes (List.foldl
      (fun s j => List.zipWith (· ^^^ ·) (mixColumns (shiftRows (subBytes s)))
        (List.take 16 (List.drop (16 * (j + 1)) (expandedKey c.key))))
      (List.zipWith (· ^^^ ·) p (List.take 16 (List.drop (16 * 0) (expandedKey c.key))))
      (List.range (rounds c.key.length - 1))))).length = 16 := by simp [shiftRows]
  rw [this]; omega

namespace Run

variable (c : Run)

theorem outBlk_len (i : Nat) (hi : i < c.n) : (outBlk c.key c.icb c.x i).length = 16 := by
  have hx := c.hxl
  have e := encrypt_len c (bytesOfBlock (incN i c.icb))
  simp only [outBlk, xorBytes, List.length_zipWith, List.length_take, List.length_drop, e]
  omega

theorem out_len (k : Nat) (hk : k ≤ c.n) : (out c.key c.icb c.x k).length = 16 * k :=
  out_length _ _ _ _ fun i hi => c.outBlk_len i (by omega)

theorem y_len (k : Nat) (hk : k ≤ c.n) : (c.y k).length = c.x.length := by
  have := c.hbl; have := c.hxl
  rw [y, List.length_append, c.out_len k hk, List.length_drop]; omega

theorem y_drop (k off : Nat) (hk : k ≤ c.n) (ho : 16 * k ≤ off) :
    (c.y k).drop off = c.buf.drop off := by
  rw [y, List.drop_append, List.drop_of_length_le (by rw [c.out_len k hk]; exact ho),
    c.out_len k hk, List.nil_append, List.drop_drop]
  congr 1; omega

end Run

theorem leBytes_xor (a b : BitVec 128) :
    leBytes 16 (a ^^^ b) = xorBytes (leBytes 16 a) (leBytes 16 b) := by
  apply List.ext_getElem (by simp [leBytes, xorBytes])
  intro j h1 h2
  have e : ∀ (s : Nat), (a ^^^ b).extractLsb' s 8 = a.extractLsb' s 8 ^^^ b.extractLsb' s 8 := by
    intro s; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  simp [leBytes, xorBytes, e]

/-- Input block `i` is readable while at most `i` blocks have been written. -/
theorem input (c : Run) {m : Memory} {k : Nat} {G : SepProp} (h : c.Mem m k G) (i : Nat)
    (hk : k ≤ i) (hi : i < c.n) :
    m.canRead (c.I + BitVec.ofNat 64 (16 * i)) 16 = true ∧
    leBytes 16 (m.read128 (c.I + BitVec.ofNat 64 (16 * i))) = (c.x.drop (16 * i)).take 16 := by
  have hx := c.hxl
  have h' : m ⊨ (c.O ↦ₛ c.y k) ∗ c.J ∗ (G ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗
      roData c.pl ∗ c.R) := Satisfies.of_eq h (by ac_rfl)
  have hr := c.hIn m _ _ h' (16 * i) (c.y_drop k _ (by omega) (by omega))
  have hr2 := readable_take_drop hr 0 16
  rw [BitVec.add_zero, List.drop_zero] at hr2
  have hl : ((c.x.drop (16 * i)).take 16).length = 16 := by simp; omega
  refine ⟨?_, leBytes_read128 hr2 hl⟩
  have := canRead_slice hr2 0 16 (by omega)
  rwa [BitVec.add_zero] at this

/-- Output block `k` stored. -/
theorem store (c : Run) {m : Memory} {k : Nat} {G : SepProp} (h : c.Mem m k G) (hk : k < c.n)
    (w : BitVec 128) (hw : leBytes 16 w = outBlk c.key c.icb c.x k) :
    m.canWrite (c.O + BitVec.ofNat 64 (16 * k)) 16 = true ∧
      c.Mem (m.write128 (c.O + BitVec.ofNat 64 (16 * k)) w) (k + 1) G := by
  have hx := c.hxl
  have hb := c.hbl
  have hl := c.y_len k (by omega)
  have s := sat_write128 h (16 * k) (by omega) w
  refine ⟨s.1, ?_⟩
  have e : splice (c.y k) (16 * k) (leBytes 16 w) = c.y (k + 1) := by
    have l1 : (out c.key c.icb c.x k).length = 16 * k := c.out_len k (by omega)
    unfold splice
    rw [hw, c.outBlk_len k hk, c.y_drop k _ (by omega) (by omega)]
    unfold Run.y
    rw [out_succ, List.take_left' l1, show 16 * k + 16 = 16 * (k + 1) by omega]
  unfold Run.Mem
  rw [← e]
  exact s.2

/-- The block `k` the code stores: the input block XORed with the encrypted counter. -/
theorem blk (c : Run) {m : Memory} {k : Nat} {G : SepProp} (h : c.Mem m k G) (i : Nat)
    (hk : k ≤ i) (hi : i < c.n) (e : BitVec 128)
    (he : leBytes 16 e = encrypt c.key (bytesOfBlock (incN i c.icb))) :
    leBytes 16 (m.read128 (c.I + BitVec.ofNat 64 (16 * i)) ^^^ e) = outBlk c.key c.icb c.x i ∧
    leBytes 16 (e ^^^ m.read128 (c.I + BitVec.ofNat 64 (16 * i))) = outBlk c.key c.icb c.x i := by
  have h1 := (input c h i hk hi).2
  have e1 : leBytes 16 (m.read128 (c.I + BitVec.ofNat 64 (16 * i)) ^^^ e) =
      outBlk c.key c.icb c.x i := by
    rw [leBytes_xor, h1, he]; rfl
  exact ⟨e1, by rw [BitVec.xor_comm]; exact e1⟩

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS6
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the small loop after `AES_encrypt` (`0x12b8`-`0x12d8`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-! ## The counter block -/

theorem incN_hi (X : BitVec 128) (n n' : Nat) (s : Nat) (hs : 32 ≤ s) :
    (incN n X).extractLsb' s 8 = (incN n' X).extractLsb' s 8 := by
  rw [incN_split, incN_split]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [show ¬ s + i < 32 by omega]

theorem incN_lo (X : BitVec 128) (n : Nat) (s : Nat) (hs : s + 8 ≤ 32) :
    (incN n X).extractLsb' s 8 = (X.extractLsb' 0 32 + BitVec.ofNat 32 n).extractLsb' s 8 := by
  rw [incN_split]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [show s + i < 32 by omega]

theorem ctr_trunc (w : BitVec 32) (k : Nat) :
    (w.zeroExtend 64 + BitVec.ofNat 64 k + (1#12).zeroExtend 64).truncate 32 = w + BitVec.ofNat 32 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.zeroExtend_eq_setWidth]
  simp
  omega

theorem cb_next (c : Run) (k : Nat) :
    (bytesOfBlock (incN k c.icb)).take 12 ++
      [((rev32_64 (((c.ctrw.zeroExtend 64 + BitVec.ofNat 64 k + (1#12).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).extractLsb' 0 8,
       ((rev32_64 (((c.ctrw.zeroExtend 64 + BitVec.ofNat 64 k + (1#12).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).extractLsb' 8 8,
       ((rev32_64 (((c.ctrw.zeroExtend 64 + BitVec.ofNat 64 k + (1#12).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).extractLsb' 16 8,
       ((rev32_64 (((c.ctrw.zeroExtend 64 + BitVec.ofNat 64 k + (1#12).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).extractLsb' 24 8] =
      bytesOfBlock (incN (k + 1) c.icb) := by
  rw [ctr_trunc]
  have r0 := rev_byte (c.ctrw + BitVec.ofNat 32 (k + 1)) 0 (by omega)
  have r1 := rev_byte (c.ctrw + BitVec.ofNat 32 (k + 1)) 1 (by omega)
  have r2 := rev_byte (c.ctrw + BitVec.ofNat 32 (k + 1)) 2 (by omega)
  have r3 := rev_byte (c.ctrw + BitVec.ofNat 32 (k + 1)) 3 (by omega)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceSub] at r0 r1 r2 r3
  rw [r0, r1, r2, r3]
  apply List.ext_getElem (by simp [bytesOfBlock])
  intro i h1 h2
  have hi : i < 16 := by simpa [bytesOfBlock] using h2
  by_cases h12 : i < 12
  · rw [List.getElem_append_left (by simp [bytesOfBlock]; omega), List.getElem_take]
    simp only [bytesOfBlock, List.getElem_map, List.getElem_range]
    exact incN_hi _ _ _ _ (by omega)
  · rw [List.getElem_append_right (by simp [bytesOfBlock]; omega)]
    simp only [bytesOfBlock, List.getElem_map, List.getElem_range]
    have hl : (List.take 12 (List.map (fun i => (incN k c.icb).extractLsb' (8 * (15 - i)) 8)
        (List.range 16))).length = 12 := by simp
    rw [incN_lo _ _ _ (by omega)]
    unfold Run.ctrw
    simp only [hl]
    interval_cases i <;> rfl

/-- A 32-bit store at offset 12 of 16 owned bytes. -/
theorem wr32_12 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = 16) (w : BitVec 32) :
    m.canWrite (a + 12#64) 4 = true ∧
      m.write32 (a + 12#64) w ⊨ (a ↦ₛ (bs.take 12 ++ [w.extractLsb' 0 8, w.extractLsb' 8 8,
        w.extractLsb' 16 8, w.extractLsb' 24 8])) ∗ F := by
  refine ⟨canWrite_of fun i hi => ?_, ?_⟩
  · have := (sat_bytes_read hs (12 + i) (by omega)).2.1
    rwa [← add_add_ofNat] at this
  · have s0 := sat_bytes_write hs 12 (by omega) (w.extractLsb' 0 8)
    have s1 := sat_bytes_write s0 13 (by simp; omega) (w.extractLsb' 8 8)
    have s2 := sat_bytes_write s1 14 (by simp; omega) (w.extractLsb' 16 8)
    have s3 := sat_bytes_write s2 15 (by simp; omega) (w.extractLsb' 24 8)
    have e : ∀ j : Nat, a + 12#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (12 + j) := fun j => by
      rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, add_add_ofNat]
    have e' : (((bs.set 12 (w.extractLsb' 0 8)).set 13 (w.extractLsb' 8 8)).set 14
        (w.extractLsb' 16 8)).set 15 (w.extractLsb' 24 8) = bs.take 12 ++ [w.extractLsb' 0 8,
        w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8] := by
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      have hi : i < 16 := by simpa [hl] using h1
      by_cases h12 : i < 12
      · rw [List.getElem_append_left (by simp [hl]; omega), List.getElem_take]
        simp [List.getElem_set, show 12 ≠ i by omega, show 13 ≠ i by omega, show 14 ≠ i by omega,
          show 15 ≠ i by omega]
      · rw [List.getElem_append_right (by simp [hl]; omega)]
        interval_cases i <;> simp [List.getElem_set, hl]
    rw [← e']
    simp only [Memory.write32]
    rw [e 0, e 1, e 2, e 3]
    exact s3

theorem back48 (pl : Placement) : Af pl 568 + 0xffffffffffffffd0#64 = Af pl 520 := by
  unfold Af; bv_omega

theorem trunc_zext32 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]

theorem small_post_pf (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {k : Nat}
    {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128} {m : Memory}
    {sv ob : List (BitVec 8)} (hI : SInv c k r v m sv ob) {sb : State} {tgt : BitVec 64}
    {ps : PState} {sf : State} (hret : Ret (P c.pl c.ex) (sprep' c r) (c.s0.sp - 96#64) v sf)
    (hpost : sf.mem ⊨ encryptCSpec.post (gAes' c k ob)
      (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v) sf ∗ roData c.pl ∗ sframe' c k sv)
    {Q : State → Prop}
    (hloop : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (sv' ob' : List (BitVec 8)), SInv c (k + 1) r' v' m' sv' ob' →
      (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sf (Af c.pl 520) r' (c.s0.sp - 96#64) ps' m' v') Q)
    (hexit : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (sv' ob' cb' : List (BitVec 8)), SExit c r' v' m' sv' ob' cb' →
      (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sf (Af c.pl 572) r' (c.s0.sp - 96#64) ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) sf Q := by
  have hrun := hret.running
  have hf := frB_ge c
  have hk := hI.hk
  have hn := c.hn
  set p := bytesOfBlock (incN k c.icb) with hp
  set ob' := encrypt c.key p with hob'
  have hpl : p.length = 16 := by simp [hp, bytesOfBlock]
  have hobl : ob'.length = 16 := encrypt_len c p
  have e0 : (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v).readReg64 .x0 = c.s0.sp - 16#64 := by
    simp [sprep']
  have e1 : (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v).readReg64 .x1 = c.s0.sp - 32#64 := by
    simp [sprep']
  have e2 : (mkS sb tgt (sprep' c r) (c.s0.sp - 96#64) ps m v).readReg64 .x2 = c.K := by
    simp [sprep']
  have bf : ∀ (a : BitVec 64) (bs : List (BitVec 8)), bytesIn false a bs = (a ↦ₛ bs) := fun _ _ => rfl
  have e176 : c.s0.sp - 96#64 - BitVec.ofNat 64 80 = c.s0.sp - BitVec.ofNat 64 176 := by bv_omega
  simp only [encryptCSpec, gAes', ioPost, stackFrame, mkS_sp, e0, e1, e2, bf, e176] at hpost
  have t176 := T_add c 176 (by omega)
  have hM : c.Mem sf.mem k (smallStack c sv ob' p) := by
    have h1 : sf.mem ⊨ (memRegion c.T (frB c.nr - 176) ∗ memRegion (c.T + BitVec.ofNat 64 (frB c.nr - 176)) 80) ∗
        (((c.s0.sp - 16#64) ↦ₛ p) ∗ ((c.s0.sp - 32#64) ↦ₛ ob') ∗ ((c.s0.sp - 96#64) ↦ₛ sv) ∗
        (c.O ↦ₛ c.y k) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R) := by
      rw [t176]; unfold sframe' at hpost; exact Satisfies.of_eq hpost (by ac_rfl)
    have h2 := sat_sep_mono h1 (memRegion_merge c.T _ (frB c.nr - 176) 80 rfl (by omega) (by omega))
    rw [show frB c.nr - 176 + 80 = frB c.nr - 96 by omega] at h2
    unfold Run.Mem smallStack
    exact Satisfies.of_eq h2 (by ac_rfl)
  have hC0 := hret.code
  have hpc : sprep' c r 30#5 = Af c.pl 536 := by simp [sprep']
  have kr : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → sf.regs.regs i = r i := by
    intro i a b
    rw [hret.kept i a b]
    have n0 : i ≠ 0#5 := fun e => by subst e; simp at a
    have n1 : i ≠ 1#5 := fun e => by subst e; simp at a
    have n2 : i ≠ 2#5 := fun e => by subst e; simp at a
    have n30 : i ≠ 30#5 := fun e => by subst e; simp at b
    simp [sprep', n0, n1, n2, n30]
  refine Reach.congr (mkS_self sf) ?_
  rw [hret.pc, hret.sp, hpc]
  set R := sf.regs.regs with hR
  set V := sf.vregs.regs with hV
  set S0 : BitVec 64 := c.s0.sp - 96#64 with hS0
  have hal : S0 &&& 0b1111#64 = 0#64 := al16_sub c.s0.sp 96 rfl (by decide) c.hal
  have r19 : R 19#5 = c.I + BitVec.ofNat 64 (16 * k) := by rw [kr 19#5 (by decide) (by decide), hI.x19]
  have r20 : R 20#5 = c.O + BitVec.ofNat 64 (16 * k) := by rw [kr 20#5 (by decide) (by decide), hI.x20]
  have r21 : R 21#5 = BitVec.ofNat 64 (c.n - k) := by rw [kr 21#5 (by decide) (by decide), hI.x21]
  have r23 : R 23#5 = c.ctrw.zeroExtend 64 + BitVec.ofNat 64 k := by
    rw [kr 23#5 (by decide) (by decide), hI.x23]
  have hin := input c hM k le_rfl hk
  -- ldr q0, [x19], #16
  refine Reach.mk hrun (ft hE hC0 134 (by decide) (by decide)
    (.ldrSimd .Q128 0#5 (.PostIndex (.gpr 19#5) 0x10#64)) (by decide +kernel)) ?_
  rw [E8.ex_ldrq_post 0#5 19#5 (by decide) _ (by rw [r19]; exact hin.1), Af4, r19]
  -- ldr q1, [sp, #0x40]
  have e40 : S0 + 0x40#64 = c.s0.sp - 32#64 := by rw [hS0]; bv_omega
  have hobR : Readable sf.mem (c.s0.sp - 32#64) ob' := by
    unfold Run.Mem smallStack at hM
    exact readable_of_rw (F := (c.O ↦ₛ c.y k) ∗ c.J ∗ (((c.s0.sp - 96#64) ↦ₛ sv) ∗ ((c.s0.sp - 16#64) ↦ₛ p) ∗
      memRegion c.T (frB c.nr - 96)) ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗
      roData c.pl ∗ c.R) (Satisfies.of_eq hM (by ac_rfl))
  have rdob : sf.mem.canRead (c.s0.sp - 32#64) 16 = true := by
    have := canRead_slice hobR 0 16 (by omega); rwa [BitVec.add_zero] at this
  refine Reach.mk hrun (ft hE hC0 135 (by decide) (by decide)
    (.ldrSimd .Q128 1#5 (.Offset .sp 0x40#64)) (by decide +kernel)) ?_
  rw [ex_ldrq_sp 1#5 _ hal (by rw [e40]; exact rdob), Af4, e40]
  -- add x23, x23, #1
  refine Reach.mk hrun (ft hE hC0 136 (by decide) (by decide)
    (.addSubImm .W64 .ADD (.gpr 23#5) (.gpr 23#5) 1#12 false) (by decide +kernel)) ?_
  rw [ex_add_imm 23#5 23#5 (by decide) (by decide), Af4,
    AesGcmAllFw.upd_ne _ _ (show (23#5 : BitVec 5) ≠ 19#5 by decide), r23]
  -- rev w0, w23
  refine Reach.mk hrun (ft hE hC0 137 (by decide) (by decide)
    (.dataProc1 .W32 .REV (.gpr 0#5) (.gpr 23#5)) (by decide +kernel)) ?_
  rw [ex_rev_w 0#5 23#5 (by decide) (by decide), Af4, AesGcmAllFw.upd_same]
  -- str w0, [sp, #0x5c]
  set W : BitVec 32 := (rev32_64 (((c.ctrw.zeroExtend 64 + BitVec.ofNat 64 k + (1#12).zeroExtend 64).truncate
    32).zeroExtend 64)).truncate 32 with hW
  have e5c : S0 + 0x5c#64 = c.s0.sp - 16#64 + 12#64 := by rw [hS0]; bv_omega
  have hcbS : sf.mem ⊨ ((c.s0.sp - 16#64) ↦ₛ p) ∗ ((c.O ↦ₛ c.y k) ∗ c.J ∗ (((c.s0.sp - 96#64) ↦ₛ sv) ∗
      ((c.s0.sp - 32#64) ↦ₛ ob') ∗ memRegion c.T (frB c.nr - 96)) ∗ bytesIn c.roK c.K c.ks ∗
      bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R) := by
    unfold Run.Mem smallStack at hM
    exact Satisfies.of_eq hM (by ac_rfl)
  have hw := wr32_12 hcbS hpl W
  refine Reach.mkC hrun hC0 (ft hE hC0 138 (by decide) (by decide)
    (.str .W32 (.gpr 0#5) (.Offset .sp 0x5c#64)) (by decide +kernel)) fun hC1 => ?_
  rw [ex_strw_sp 0#5 (by decide) _ hal (by rw [e5c]; exact hw.1), Af4, e5c, AesGcmAllFw.upd_same,
    trunc_zext32] at hC1 ⊢
  simp only [mkS_mem] at hC1
  set M1 := sf.mem.write32 (c.s0.sp - 16#64 + 12#64) W with hM1d
  have hM1 : c.Mem M1 k (smallStack c sv ob' (bytesOfBlock (incN (k + 1) c.icb))) := by
    have := hw.2
    rw [hW, cb_next c k] at this
    unfold Run.Mem smallStack
    exact Satisfies.of_eq this (by ac_rfl)
  -- eor v0, v0, v1
  refine Reach.mk hrun (ft hE hC1 139 (by decide) (by decide)
    (.simdThreeSame true true 0#2 1#5 3#5 0#5 0#5) (by decide +kernel)) ?_
  rw [E8.ex_eor 1#5 0#5 0#5, Af4, AesGcmAllFw.upd_same,
    AesGcmAllFw.upd_ne _ _ (show (0#5 : BitVec 5) ≠ 1#5 by decide), AesGcmAllFw.upd_same]
  set A := sf.mem.read128 (c.I + BitVec.ofNat 64 (16 * k)) with hAd
  set B := sf.mem.read128 (c.s0.sp - 32#64) with hBd
  have he : leBytes 16 B = encrypt c.key (bytesOfBlock (incN k c.icb)) := leBytes_read128 hobR hobl
  have hb := (blk c hM k le_rfl hk B he).1
  have hst := store c hM1 hk _ hb
  -- str q0, [x20], #16
  refine Reach.mkC hrun hC1 (ft hE hC1 140 (by decide) (by decide)
    (.strSimd .Q128 0#5 (.PostIndex (.gpr 20#5) 0x10#64)) (by decide +kernel)) fun hC2 => ?_
  rw [KC.ex_strq_post 0#5 20#5 (by decide) _ (by
    simp only [AesGcmAllFw.upd_ne _ _ (show (20#5 : BitVec 5) ≠ 0#5 by decide),
      AesGcmAllFw.upd_ne _ _ (show (20#5 : BitVec 5) ≠ 23#5 by decide),
      AesGcmAllFw.upd_ne _ _ (show (20#5 : BitVec 5) ≠ 19#5 by decide), r20]
    exact hst.1)] at hC2 ⊢
  simp only [mkS_mem, AesGcmAllFw.upd_same,
    AesGcmAllFw.upd_ne _ _ (show (20#5 : BitVec 5) ≠ 0#5 by decide),
    AesGcmAllFw.upd_ne _ _ (show (20#5 : BitVec 5) ≠ 23#5 by decide),
    AesGcmAllFw.upd_ne _ _ (show (20#5 : BitVec 5) ≠ 19#5 by decide), r20, Af4] at hC2 ⊢
  -- subs x21, x21, #1
  refine Reach.mk hrun (ft hE hC2 141 (by decide) (by decide)
    (.addSubImm .W64 .SUBS (.gpr 21#5) (.gpr 21#5) 1#12 false) (by decide +kernel)) ?_
  rw [E8.ex_subs_imm 21#5 21#5 (by decide) (by decide), Af4]
  simp only [AesGcmAllFw.upd_ne _ _ (show (21#5 : BitVec 5) ≠ 20#5 by decide),
    AesGcmAllFw.upd_ne _ _ (show (21#5 : BitVec 5) ≠ 0#5 by decide),
    AesGcmAllFw.upd_ne _ _ (show (21#5 : BitVec 5) ≠ 23#5 by decide),
    AesGcmAllFw.upd_ne _ _ (show (21#5 : BitVec 5) ≠ 19#5 by decide), r21]
  -- b.ne
  refine Reach.mk hrun (ft hE hC2 142 (by decide) (by decide)
    (.bCond .NE 0xffffffffffffffd0#64) (by decide +kernel)) ?_
  rw [ex_bcond, ne_cmp]
  have hvh : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 → ((AesGcmAllFw.upd (AesGcmAllFw.upd
      (AesGcmAllFw.upd V 0#5 A) 1#5 B) 0#5 (A ^^^ B)) i).truncate 64 =
      (c.s0.vregs.regs i).truncate 64 := by
    intro i a b
    have n0 : i ≠ 0#5 := fun e => by subst e; simp at a
    have n1 : i ≠ 1#5 := fun e => by subst e; simp at a
    rw [AesGcmAllFw.upd_ne _ _ n0, AesGcmAllFw.upd_ne _ _ n1, AesGcmAllFw.upd_ne _ _ n0,
      hret.vkept i a b, hI.vhigh i a b]
  by_cases hlt : k + 1 < c.n
  · have hne : BitVec.ofNat 64 (c.n - k) ≠ (1#12).zeroExtend 64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    rw [decide_eq_true hne, if_pos rfl, back48]
    refine hloop _ _ _ _ sv ob' ⟨hlt, ?_, ?_, ?_, ?_, ?_, ?_, hvh, hI.hsv, hobl, hst.2⟩ hC2
    · simp
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; congr 2
    · simp
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; congr 2
    · simp
      apply BitVec.eq_of_toNat_eq; simp; omega
    · simp [kr 22#5 (by decide) (by decide), hI.x22]
    · simp
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, BitVec.ofNat_add]
    · intro i a b
      have n19 : i ≠ 19#5 := fun e => by subst e; simp at a
      have n20 : i ≠ 20#5 := fun e => by subst e; simp at a
      have n21 : i ≠ 21#5 := fun e => by subst e; simp at a
      have n0 : i ≠ 0#5 := fun e => by subst e; simp at a
      have n23 : i ≠ 23#5 := fun e => by subst e; simp at a
      simp only [AesGcmAllFw.upd_ne _ _ n19, AesGcmAllFw.upd_ne _ _ n20, AesGcmAllFw.upd_ne _ _ n21,
        AesGcmAllFw.upd_ne _ _ n0, AesGcmAllFw.upd_ne _ _ n23]
      rw [kr i (by omega) b, hI.high i a b]
  · have hkn : k + 1 = c.n := by omega
    have hd : decide (BitVec.ofNat 64 (c.n - k) ≠ (1#12).zeroExtend 64) = false := by
      rw [show c.n - k = 1 by omega]; decide
    rw [hd, if_neg Bool.false_ne_true, Af4]
    refine hexit _ _ _ _ sv ob' (bytesOfBlock (incN (k + 1) c.icb)) ⟨?_, hvh, hI.hsv, hobl,
      by simp [bytesOfBlock], by rw [← hkn]; exact hst.2⟩ hC2
    intro i a b
    have n19 : i ≠ 19#5 := fun e => by subst e; simp at a
    have n20 : i ≠ 20#5 := fun e => by subst e; simp at a
    have n21 : i ≠ 21#5 := fun e => by subst e; simp at a
    have n0 : i ≠ 0#5 := fun e => by subst e; simp at a
    have n23 : i ≠ 23#5 := fun e => by subst e; simp at a
    simp only [AesGcmAllFw.upd_ne _ _ n19, AesGcmAllFw.upd_ne _ _ n20, AesGcmAllFw.upd_ne _ _ n21,
      AesGcmAllFw.upd_ne _ _ n0, AesGcmAllFw.upd_ne _ _ n23]
    rw [kr i (by omega) b, hI.high i a b]

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainSmall
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: segments of the small path (blocks < 8) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

variable {cpu : V2.Cpu}

/-- `0x12a8`-`0x12b4`: `add x0, sp, #0x50; add x1, sp, #0x40; mov x2, x22; bl AES_encrypt`. -/
theorem small_prep_gen (hcpu : CpuHas Bits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hC : (P pl ex).CodeLoaded m) {Q : State → Prop}
    (h : Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 70080)
      (AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd r 0#5 (sp + 80#64)) 1#5 (sp + 64#64)) 2#5 (r 22#5)) 30#5 (Af pl 536))
      sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS sb (Af pl 520) r sp ps m v) Q := by
  refine Reach.mk hrun (ft hE hC 130 (by decide) (by decide)
    (.addSubImm .W64 .ADD (.gpr 0#5) .sp 80#12 false) (by decide +kernel)) ?_
  rw [ex_add_gpr_sp 0#5 (by decide), Af4]
  refine Reach.mk hrun (ft hE hC 131 (by decide) (by decide)
    (.addSubImm .W64 .ADD (.gpr 1#5) .sp 64#12 false) (by decide +kernel)) ?_
  rw [ex_add_gpr_sp 1#5 (by decide), Af4]
  refine Reach.mk hrun (ft hE hC 132 (by decide) (by decide)
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0) (by decide +kernel)) ?_
  rw [ex_mov 2#5 22#5 (by decide) (by decide), Af4]
  refine bl_aes hE hrun hC ?_
  have e : AesGcmAllFw.upd (AesGcmAllFw.upd r 0#5 (sp + (80#12).zeroExtend 64)) 1#5 (sp + (64#12).zeroExtend 64) 22#5 =
      r 22#5 := by simp
  rw [e]
  exact h

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE1
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: precision of the key schedule and the read-only data

Every heap satisfying `bytesIn roK K ks ∗ roData pl` owns the same bytes, so the user-space bound
of one such heap holds for all. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian

theorem rng_sepAll_heap {β : Type} (g : β → BitVec 64) (f : β → List (BitVec 8)) :
    ∀ (l : List β) (h : Heap), (sepAll (l.map fun d => g d ↦ᵣ f d)).holds h →
      UserSpace.HeapOk h → ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length
  | [], _, _, _, d, hd, _ => by simp at hd
  | d :: l, h, hh, hok, e, he, hl => by
    simp only [List.map_cons, AesGcmAll128.B.sepAll_cons] at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    obtain ⟨o1, o2⟩ := AesGcmAllArm.heapOk_union.mp hok
    rcases List.mem_cons.mp he with rfl | he
    · exact UserSpace.range_of_owns o1 hl (AesGcmAll128.B.bytesRO_phys _ _ h₁ hp)
    · exact rng_sepAll_heap g f l h₂ hq o2 e he hl

theorem ksro_precise_pf (roK : Bool) (K : BitVec 64) (ks : List (BitVec 8)) (pl : Placement)
    {h0 : Heap} (h0h : (bytesIn roK K ks ∗ roData pl).holds h0) (hok : UserSpace.HeapOk h0) :
    ∀ h : Heap, (bytesIn roK K ks ∗ roData pl).holds h → UserSpace.HeapOk h := by
  obtain ⟨h₁, h₂, -, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp h0h
  obtain ⟨o1, o2⟩ := AesGcmAllArm.heapOk_union.mp hok
  refine AesGcmAll128.B.Bnd_sep (AesGcmAll128.B.Bnd_bytesIn' roK K ks fun hn => ?_) ?_
  · unfold bytesIn at hp
    cases roK
    · exact UserSpace.range_of_owns o1 hn (AesGcmAll128.B.bytes_phys ks K h₁ hp)
    · exact UserSpace.range_of_owns o1 hn (AesGcmAll128.B.bytesRO_phys ks K h₁ hp)
  · unfold roData at *
    exact AesGcmAll128.B.Bnd_sepAll_map _ _ _ (rng_sepAll_heap _ _ _ h₂ hq o2)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainTop
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the contract unpacked into a `Run`, and the final state -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebian.Sp80038D AesGcmAllArm

/-- The three input/output modes: an owned output buffer, the input readable at every offset not
yet overwritten, and the postcondition, for any frame. -/
theorem io_split_g {m : Memory} {io : Option Bool} {inp out : BitVec 64}
    {x o : List (BitVec 8)} {Rest : SepProp} (h : m ⊨ ioPre io inp out x o ∗ Rest)
    (hl : o.length = x.length) :
    ∃ (buf : List (BitVec 8)) (J : SepProp), buf.length = x.length ∧
      (m ⊨ (out ↦ₛ buf) ∗ J ∗ Rest) ∧
      (∀ (m' : Memory) (y : List (BitVec 8)) (G : SepProp), (m' ⊨ (out ↦ₛ y) ∗ J ∗ G) →
        ∀ off, y.drop off = buf.drop off → Readable m' (inp + BitVec.ofNat 64 off) (x.drop off)) ∧
      (∀ (m' : Memory) (y : List (BitVec 8)) (G : SepProp), (m' ⊨ (out ↦ₛ y) ∗ J ∗ G) →
        m' ⊨ ioPost io inp out x y ∗ G) := by
  have tk : ∀ {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)}, Readable m a bs → ∀ off,
      Readable m (a + BitVec.ofNat 64 off) (bs.drop off) := by
    intro m a bs h off
    have := readable_take_drop h off (bs.drop off).length
    rwa [List.take_length] at this
  cases io with
  | none =>
    simp only [ioPre] at h
    rw [sepConj_assoc, sat_pure_sep] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨x, emp, rfl, Satisfies.of_eq h (by rw [emp_sepConj]), fun m' y G h' off e => ?_,
      fun m' y G h' => ?_⟩
    · rw [emp_sepConj] at h'
      rw [← e]
      exact tk (readable_of_rw h') off
    · rw [emp_sepConj] at h'
      exact h'
  | some ro =>
    simp only [ioPre] at h
    refine ⟨o, bytesIn ro inp x, hl, Satisfies.of_eq h (by ac_rfl), fun m' y G h' off _ => ?_,
      fun m' y G h' => ?_⟩
    · exact tk (readable_of_bytesIn (ro := ro) (F := (out ↦ₛ y) ∗ G)
        (Satisfies.of_eq h' (by ac_rfl))) off
    · simp only [ioPost]
      exact Satisfies.of_eq h' (by ac_rfl)

/-- (precision, proved in `MainE1`): the key schedule and the read-only data are precise assertions (one heap
each), so the user-space bound of one heap satisfying them holds for all. -/
theorem ksro_precise (roK : Bool) (K : BitVec 64) (ks : List (BitVec 8)) (pl : Placement)
    {h0 : Heap} (h0h : (bytesIn roK K ks ∗ roData pl).holds h0) (hok : UserSpace.HeapOk h0) :
    ∀ h : Heap, (bytesIn roK K ks ∗ roData pl).holds h → UserSpace.HeapOk h :=
  ksro_precise_pf roK K ks pl h0h hok

theorem within_pure_elim (p : Prop) (P : SepProp) :
    UserSpace.within (⌜p⌝ ∗ P) ⊢ ⌜p⌝ ∗ UserSpace.within P := by
  intro h ⟨hh, hok⟩
  obtain ⟨h₁, h₂, hd, rfl, ⟨he, hp⟩, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  subst he
  refine SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h₂, hd, rfl, ⟨rfl, hp⟩, hq, ?_⟩
  rwa [Heap.union_empty_left] at hok

theorem within_heap {m : Memory} {A B : SepProp} (h : m ⊨ UserSpace.within A ∗ B) :
    ∃ h0 : Heap, A.holds h0 ∧ UserSpace.HeapOk h0 := by
  obtain ⟨hh, hp, -⟩ := h
  obtain ⟨h1, h2, -, -, ⟨ha, hok⟩, -⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, ha, hok⟩

theorem run_of_pre_pf {pl : Placement} {ex : String → Option (State → State)}
    (g : Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × List (BitVec 8)) (R : SepProp) (s0 : State)
    (hrun : s0.status = .Running) (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hpre : s0.mem ⊨ UserSpace.within ((bsCtrSpec frK).pre g s0 ∗ roData pl) ∗ R) :
    ∃ c : Run, c.pl = pl ∧ c.ex = ex ∧ c.s0 = s0 ∧
      (s0.regs.regs 0#5 = c.I ∧ s0.regs.regs 1#5 = c.O ∧
        s0.regs.regs 2#5 = BitVec.ofNat 64 c.n ∧ s0.regs.regs 3#5 = c.K ∧ s0.regs.regs 4#5 = c.IV) ∧
      c.Mem s0.mem 0 (memRegion c.T (frB c.nr)) ∧ Fin c (Done pl (bsCtrSpec frK) g R s0) := by
  obtain ⟨io, roK, roV, key, ks, x, o, ivb⟩ := g
  simp only [bsCtrSpec, stackFrame] at hpre
  set D := roData pl with hD
  set X0 := s0.readReg64 .x0 with hX0
  set X1 := s0.readReg64 .x1 with hX1
  set X2 := s0.readReg64 .x2 with hX2
  set X3 := s0.readReg64 .x3 with hX3
  set X4 := s0.readReg64 .x4 with hX4
  rw [sepConj_assoc] at hpre
  have h1 := sat_sep_mono hpre (within_pure_elim _ _)
  rw [sepConj_assoc] at h1
  obtain ⟨⟨hkey, hn1, hxl, hx36, hol, hivl⟩, h2⟩ := sat_pure_sep.mp h1
  have h3 : s0.mem ⊨ (UserSpace.within (bytesIn roK X3 ks ∗ D) ∗
      UserSpace.within (memRegion (s0.sp - BitVec.ofNat 64 (frK key.length)) (frK key.length)) ∗ (ioPre io X0 X1 x o ∗ bytesIn roV X4 ivb)) ∗ R := by
    refine sat_sep_mono h2 (Entails.trans (within_mono (Entails.of_eq ?_))
      (Entails.trans (within_split _ _) (sepConj_mono (Entails.refl _)
        (Entails.trans (within_split _ _) (sepConj_mono (Entails.refl _) (within_elim _))))))
    ac_rfl
  have h3' : s0.mem ⊨ UserSpace.within (bytesIn roK X3 ks ∗ D) ∗
      (UserSpace.within (memRegion (s0.sp - BitVec.ofNat 64 (frK key.length)) (frK key.length)) ∗ (ioPre io X0 X1 x o ∗ bytesIn roV X4 ivb) ∗ R) :=
    Satisfies.of_eq h3 (by ac_rfl)
  obtain ⟨h0, h0h, h0ok⟩ := within_heap h3'
  have hW := ksro_precise roK X3 ks pl h0h h0ok
  have h5 : s0.mem ⊨ UserSpace.within (memRegion (s0.sp - BitVec.ofNat 64 (frK key.length)) (frK key.length)) ∗ ((UserSpace.within (bytesIn roK X3 ks ∗ D) ∗
      (ioPre io X0 X1 x o ∗ bytesIn roV X4 ivb)) ∗ R) := Satisfies.of_eq h3 (by ac_rfl)
  have h6 := sat_sep_mono h5 (memRegion_range _ _)
  rw [sepConj_assoc] at h6
  obtain ⟨hr, h7⟩ := sat_pure_sep.mp h6
  have hkl := hkey.1
  have hfr : UserSpace.Range (s0.sp - BitVec.ofNat 64 (frK key.length)) (frK key.length) := by
    refine hr ?_
    unfold frK rounds; unfold KeyLenOk at hkl; omega
  have h8 : s0.mem ⊨ ioPre io X0 X1 x o ∗ (bytesIn roK X3 ks ∗ bytesIn roV X4 ivb ∗ memRegion (s0.sp - BitVec.ofNat 64 (frK key.length)) (frK key.length) ∗ D ∗ R) := by
    have := sat_sep_mono (Satisfies.of_eq h7 (Q := UserSpace.within (bytesIn roK X3 ks ∗ D) ∗
      (memRegion (s0.sp - BitVec.ofNat 64 (frK key.length)) (frK key.length) ∗ ioPre io X0 X1 x o ∗ bytesIn roV X4 ivb ∗ R)) (by ac_rfl)) (within_elim _)
    exact Satisfies.of_eq this (by ac_rfl)
  obtain ⟨buf, J, hbuf, hm0, hIn, hOut⟩ := io_split_g h8 hol
  have hn32 : X2.toNat ≤ 2 ^ 32 := by omega
  let c : Run := {
    pl := pl, ex := ex, s0 := s0, I := X0, O := X1, K := X3, IV := X4, io := io, roK := roK,
    roV := roV, key := key, ks := ks, x := x, ivb := ivb, buf := buf, n := X2.toNat, J := J, R := R,
    hkey := hkey, hxl := hxl, hn1 := hn1, hn := hn32, hivl := hivl, hbl := hbuf, hIn := hIn,
    hOut := hOut, hW := hW, hfr := hfr, hal := hal, hrun := hrun }
  refine ⟨c, rfl, rfl, rfl, ⟨(readGpr_eq s0 0#5 (by decide)).symm, (readGpr_eq s0 1#5 (by decide)).symm,
    ?_, (readGpr_eq s0 3#5 (by decide)).symm, (readGpr_eq s0 4#5 (by decide)).symm⟩, ?_, ?_⟩
  · rw [← readGpr_eq s0 2#5 (by decide)]
    show X2 = BitVec.ofNat 64 X2.toNat
    simp
  · have ey : c.y 0 = buf := by simp [Run.y, out, c]
    show s0.mem ⊨ (X1 ↦ₛ c.y 0) ∗ J ∗ memRegion (s0.sp - BitVec.ofNat 64 (frK key.length))
      (frK key.length) ∗ bytesIn roK X3 ks ∗ bytesIn roV X4 ivb ∗ D ∗ R
    rw [ey]
    exact Satisfies.of_eq hm0 (by ac_rfl)
  · intro sb r ps m v hrun' hm hk
    refine done_of_mkS (s1 := sb) hrun' rfl rfl hk.1 hk.2 ?_
    have hm' : m ⊨ (X1 ↦ₛ c.y c.n) ∗ J ∗ memRegion (s0.sp - BitVec.ofNat 64 (frK key.length))
      (frK key.length) ∗ bytesIn roK X3 ks ∗ bytesIn roV X4 ivb ∗ D ∗ R := hm
    have hfin := hOut m (c.y c.n) (memRegion (s0.sp - BitVec.ofNat 64 (frK key.length))
      (frK key.length) ∗ bytesIn roK X3 ks ∗ bytesIn roV X4 ivb ∗ D ∗ R) (Satisfies.of_eq hm' (by ac_rfl))
    have ey : c.y c.n = gctr key (blockOfBytes ivb) x := by
      have a : c.buf.drop (16 * c.n) = [] := by
        apply List.drop_of_length_le
        have := c.hbl; have := c.hxl; omega
      rw [Run.y, a, List.append_nil]
      exact (gctr_eq_out key (blockOfBytes ivb) x c.n c.hxl).symm
    rw [ey] at hfin
    simp only [bsCtrSpec, stackFrame]
    rw [← hD, ← hX0, ← hX1, ← hX3, ← hX4]
    exact Satisfies.of_eq hfin (by ac_rfl)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.ProvInit.Frozen
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp
set_option autoImplicit false
namespace AesGcmAllInitFrozen
open Arm64

theorem write8_cells_ne (m : Memory) (b a : BitVec 64) (v : BitVec 8) (h : a ≠ b) :
    (m.write8 b v).cells a = m.cells a := by
  unfold Memory.write8; simp [h]

theorem perm_write8 (m : Memory) (b a : BitVec 64) (v : BitVec 8) :
    (m.write8 b v).perm a = m.perm a := by
  unfold Memory.write8 Memory.rawPerm Memory.perm
  by_cases h : a = b
  · subst h
    dsimp only
    simp only [↓reduceIte]
    rcases m.cells a with _ | ⟨_ | p, _⟩ <;> rfl
  · simp [h]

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


theorem KeepRx.refl (m : Memory) : KeepRx m m := fun _ _ => rfl

theorem perm_eq_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.perm a = m.perm a := by
  unfold Memory.perm; rw [h]

theorem KeepRx.trans {m₁ m₂ m₃ : Memory} (h₁ : KeepRx m₁ m₂) (h₂ : KeepRx m₂ m₃) : KeepRx m₁ m₃ := by
  intro a ha
  have e1 := h₁ a ha
  have hp : m₂.perm a = some Perm.rx := by rw [perm_eq_of_cells e1]; exact ha
  rw [h₂ a hp, e1]

theorem ne_of_writable {m : Memory} {a b : BitVec 64} (ha : m.perm a = some Perm.rx)
    (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true) : a ≠ b := by
  rintro rfl
  rw [ha] at hb
  simp [Option.w, Option.x, Perm.rx] at hb

theorem keep_write8 {m : Memory} {b : BitVec 64} (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true)
    (v : BitVec 8) : KeepRx m (m.write8 b v) :=
  fun a ha => write8_cells_ne m b a v (ne_of_writable ha hb)

theorem wr_at {m : Memory} {b : BitVec 64} {n : Nat} (h : m.canWrite b n = true) {i : Nat}
    (hi : i < n) : Wr m (b + BitVec.ofNat 64 i) := (allPerm_iff m _ b n).1 h i hi

theorem keep_write16 {m : Memory} {b : BitVec 64} (h : m.canWrite b 2 = true) (v : BitVec 16) :
    KeepRx m (m.write16 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  simp only [Memory.write16]
  refine (keep_write8 h0 _).trans (keep_write8 ?_ _)
  simp only [Wr, perm_write8] at h1 ⊢; exact h1

theorem keep_write32 {m : Memory} {b : BitVec 64} (h : m.canWrite b 4 = true) (v : BitVec 32) :
    KeepRx m (m.write32 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  simp only [Memory.write32]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem keep_write64 {m : Memory} {b : BitVec 64} (h : m.canWrite b 8 = true) (v : BitVec 64) :
    KeepRx m (m.write64 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  have h4 : Wr m (b + 4#64) := wr_at h (i := 4) (by omega)
  have h5 : Wr m (b + 5#64) := wr_at h (i := 5) (by omega)
  have h6 : Wr m (b + 6#64) := wr_at h (i := 6) (by omega)
  have h7 : Wr m (b + 7#64) := wr_at h (i := 7) (by omega)
  simp only [Memory.write64]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))))))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem perm_writeSized (m : Memory) (sz : MemWidth) (b v : BitVec 64) :
    (m.writeSized sz b v).perm = m.perm := by
  funext a
  cases sz <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, perm_write8]

theorem keep_writeSized {m : Memory} {sz : MemWidth} {b : BitVec 64} (h : m.canWrite b sz.bytes = true)
    (v : BitVec 64) : KeepRx m (m.writeSized sz b v) := by
  cases sz
  · exact keep_write8 (by simpa [Memory.canWrite, Memory.allPerm] using h) _
  · exact keep_write16 h _
  · exact keep_write32 h _
  · exact keep_write64 h _


theorem allPerm_congr {m m' : Memory} (h : m'.perm = m.perm) (p : Option Perm → Bool) (a : BitVec 64)
    (n : Nat) : m'.allPerm p a n = m.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, h, ih]

theorem foldl_write_keep (sz : MemWidth) (addr : Nat → BitVec 64) (val : Nat → BitVec 64) (l : List Nat) :
    ∀ (m : Memory), (∀ k ∈ l, m.canWrite (addr k) sz.bytes = true) →
      KeepRx m (l.foldl (fun m k => m.writeSized sz (addr k) (val k)) m) := by
  induction l with
  | nil => intro m _; exact KeepRx.refl _
  | cons k l ih =>
    intro m hl
    simp only [List.foldl_cons]
    refine (keep_writeSized (hl k (by simp)) _).trans (ih _ fun k' hk' => ?_)
    have e : (m.writeSized sz (addr k) (val k)).canWrite (addr k') sz.bytes = m.canWrite (addr k') sz.bytes :=
      allPerm_congr (perm_writeSized m sz _ _) _ _ _
    rw [e]; exact hl k' (by simp [hk'])

theorem canWrite_sub {m : Memory} {ea : BitVec 64} {e n : Nat} (h : m.canWrite ea (n * e) = true)
    {k : Nat} (hk : k < n) : m.canWrite (ea + BitVec.ofNat 64 (k * e)) e = true := by
  refine (allPerm_iff m _ _ e).2 fun i hi => ?_
  have := wr_at h (i := k * e + i) (by
    have : (k + 1) * e ≤ n * e := Nat.mul_le_mul_right e hk
    rw [Nat.add_mul] at this; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

theorem foldl_mem (F : State → Nat → State) (hF : ∀ acc k, (F acc k).mem = acc.mem) (l : List Nat) :
    ∀ s : State, (l.foldl F s).mem = s.mem := by
  induction l with
  | nil => intro s; rfl
  | cons k l ih => intro s; simp only [List.foldl_cons]; rw [ih, hF]

theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl
theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl

theorem lane_keep (i : V2.SimdLaneInstr) (s : State) : KeepRx s.mem (V2.execSimdLane i s).mem := by
  unfold V2.execSimdLane
  dsimp only
  repeat' split
  all_goals first | exact KeepRx.refl _ | skip
  all_goals
    first
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [foldl_mem _ ?_]
       · exact KeepRx.refl _
       · intro acc k; rfl)
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [setMem_mem]
       refine foldl_write_keep _ _ _ _ _ fun k hk => ?_
       exact canWrite_sub (by simpa using ‹¬(!s.mem.canWrite _ _) = true›) (List.mem_range.1 hk))
    | skip


/-! ## The other extension groups write no memory -/

theorem fin_mem (s : State) (rd : BitVec 5) (res : BitVec 128) (f : BitVec 32) :
    (V2.SimdScalar.finish s rd res f).mem = s.mem := rfl
theorem undef_mem (s : State) (w : String) : (V2.SimdScalar.undefinedFields s w).mem = s.mem := rfl
theorem finEx_mem (s : State) (rd : BitVec 5) (e : Nat) (r : Except String (BitVec 128))
    (f : Option (BitVec 32)) : (V2.SimdScalar.finishExcept s rd e r f).mem = s.mem := by
  unfold V2.SimdScalar.finishExcept; split <;> rfl

theorem shiftImm_mem (u : Bool) (immh : BitVec 4) (immb : BitVec 3) (op : BitVec 5) (rn rd : BitVec 5)
    (s : State) : (V2.SimdScalar.execShiftImm u immh immb op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execShiftImm
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeSame_mem (u : Bool) (size : BitVec 2) (rm op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeSame u size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeSame
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeDiff_mem (size : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeDiff size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeDiff
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem twoReg_mem (u : Bool) (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execTwoRegMisc u size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execTwoRegMisc
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem pairwise_mem (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execPairwise size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execPairwise
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem scalar_mem (i : V2.SimdScalar.Instr) (s : State) : (V2.SimdScalar.exec i s).mem = s.mem := by
  cases i <;> simp only [V2.SimdScalar.exec] <;> split
  all_goals first
    | exact shiftImm_mem _ _ _ _ _ _ _ | exact threeSame_mem _ _ _ _ _ _ _
    | exact threeDiff_mem _ _ _ _ _ _ | exact twoReg_mem _ _ _ _ _ _ | exact pairwise_mem _ _ _ _ _
    | rfl

theorem elem_mem (i : V2.SimdElem.Instr) (s : State) : (V2.SimdElem.exec i s).mem = s.mem := by
  unfold V2.SimdElem.exec
  dsimp only
  split <;> rfl

theorem sm_mem (i : V2.CryptoSm.Instr) (s : State) : (V2.CryptoSm.exec i s).mem = s.mem := by
  unfold V2.CryptoSm.exec
  cases i <;> rfl

theorem keep_of_eq {m m' : Memory} (h : m' = m) : KeepRx m m' := by subst h; exact KeepRx.refl _

theorem isa_keep (i : V2.isa.Instr) (s : State) : KeepRx s.mem (V2.isa.exec i s).mem := by
  rcases i with (i | i) | (i | i)
  · exact keep_of_eq (scalar_mem i s)
  · exact keep_of_eq (elem_mem i s)
  · exact lane_keep i s
  · exact keep_of_eq (sm_mem i s)


/-! ## One v2 step keeps the code loaded -/

theorem cl_of_keepRx {p : Program} {m m' : Memory} (h : p.CodeLoaded m) (hk : KeepRx m m') :
    p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hk _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem cl_of_keepsFrozen {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hk : m.KeepsFrozen m') : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨hb, hp, hlf⟩ := h.2.2 i hi
  have hf : m.Frozen (p.base + BitVec.ofNat 64 i) := by
    unfold Memory.Frozen; rw [hp]; rfl
  obtain ⟨hb', hp', hlf', _⟩ := hk _ hf
  exact ⟨hb'.trans hb, hp'.trans hp, hlf'.trans hlf⟩

theorem fetch_base {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : V2.fetchMem V2.isa p m pc = some (.base i)) : p.fetchMem m pc = some i := by
  unfold V2.fetchMem at h
  unfold Program.fetchMem
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · unfold V2.decode at h
        rename_i h1 h2 h3
        simp only [h1, h2, h3, if_false, Bool.false_eq_true, Bool.not_eq_true] at *
        revert h
        cases hd : Arm64.decode (m.read32 pc) with
        | none => simp
        | some j => intro h; simp at h; simp [h]

theorem execBase_cases (cpu : V2.Cpu) (p : Program) (i : Instr) (s : State) :
    (V2.execBase cpu p i s).mem = s.mem ∨ V2.execBase cpu p i s = p.evalInst i s := by
  unfold V2.execBase
  split
  · split
    · split
      · left; show ((s.writeReg64 _ cpu.midr).advancePC).mem = s.mem
        rw [advancePC_mem, writeReg64_mem]
      · left; rfl
    · right; rfl
  · right; rfl

theorem step_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Step V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  cases h with
  | exec hr hf =>
    rename_i d
    unfold V2.execDecoded
    split
    · cases d with
      | base i =>
        have hst : Step p s (p.evalInst i s) := Step.exec hr (fetch_base hf)
        show p'.CodeLoaded (V2.execBase cpu p i s).mem
        rcases execBase_cases cpu p i s with h | h
        · rw [h]; exact hL
        · rw [h]; exact Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hL
      | ext i => exact cl_of_keepRx hL (isa_keep i s)
    · exact hL
  | halt_unmapped hr hf he => exact hL
  | externHook hr he hk hs => exact cl_of_keepsFrozen hL hk
  | extern_fault hr he hn => exact hL

theorem steps_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Steps V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  induction h with
  | refl _ => exact hL
  | step h1 _ ih => exact ih (step_cl h1 p' hL)

end AesGcmAllInitFrozen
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

/-- (proved in `MainTop`, from the precision stub `ksro_precise`): contract unpacking and the final postcondition: from the contract's precondition, the
data of a run, with the entry registers and memory, and the final states it accepts. -/
theorem run_of_pre {pl : Placement} {ex : String → Option (State → State)}
    (g : Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × List (BitVec 8)) (R : SepProp) (s0 : State)
    (hrun : s0.status = .Running) (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hpre : s0.mem ⊨ UserSpace.within ((bsCtrSpec frK).pre g s0 ∗ roData pl) ∗ R) :
    ∃ c : Run, c.pl = pl ∧ c.ex = ex ∧ c.s0 = s0 ∧ EntryRegs c s0.regs.regs ∧
      c.Mem s0.mem 0 (memRegion c.T (frB c.nr)) ∧ Fin c (Done pl (bsCtrSpec frK) g R s0) :=
  run_of_pre_pf g R s0 hrun hal hpre

/-- STUB (machine, `0x10a0`-`0x12a4`, blocks < 8): `bti`, `cmp`, `b.lo` taken, the 96-byte
frame, `x19`-`x23` set, the counter word, the IV copied to `sp + 0x50`; the loop head. -/
theorem small_entry (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex)
    (hpc : c.s0.pc = Af c.pl 0) (hC : (P c.pl c.ex).CodeLoaded c.s0.mem) (h8 : c.n < 8)
    (hr : EntryRegs c c.s0.regs.regs) (hm : c.Mem c.s0.mem 0 (memRegion c.T (frB c.nr)))
    {Q : State → Prop}
    (h : ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (sv ob : List (BitVec 8)), SInv c 0 r v m sv ob → (P c.pl c.ex).CodeLoaded m →
      Reach cpu (P c.pl c.ex) (mkS c.s0 (Af c.pl 520) r (c.s0.sp - 96#64) ps m v) Q) :
    Reach cpu (P c.pl c.ex) c.s0 Q := by
  exact small_entry_pf hcpu c hE hpc hC h8 hr hm h

/-- (machine, proved via `MainSmall.small_prep_gen`; `0x12a8`-`0x12b4`): `x0 = sp + 0x50`, `x1 = sp + 0x40`, `x2 = key`,
`bl AES_encrypt` (relocated `CALL26`). -/
theorem small_prep (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {sv ob : List (BitVec 8)}
    (hC : (P c.pl c.ex).CodeLoaded m) (hI : SInv c k r v m sv ob) {Q : State → Prop}
    (h : Reach cpu (P c.pl c.ex)
      (mkS sb (c.pl.base + BitVec.ofNat 64 AESoff) (sprep c r) (c.s0.sp - 96#64) ps m v) Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 520) r (c.s0.sp - 96#64) ps m v) Q := by
  refine small_prep_gen hcpu hE hrun hC ?_
  have e1 : c.s0.sp - 96#64 + 80#64 = c.s0.sp - 16#64 := by bv_omega
  have e2 : c.s0.sp - 96#64 + 64#64 = c.s0.sp - 32#64 := by bv_omega
  rw [e1, e2, hI.x22]
  exact h

/-- STUB (separation logic): `AES_encrypt`'s precondition (with `within`) for block `k`, the
caller's frame beside it. -/
theorem small_call_pre (c : Run) {k : Nat} {r : BitVec 5 → BitVec 64}
    {v : BitVec 5 → BitVec 128} {m : Memory} {sv ob : List (BitVec 8)}
    (hI : SInv c k r v m sv ob) (sb : State) (tgt : BitVec 64) (ps : PState) :
    m ⊨ UserSpace.within (encryptCSpec.pre (gAes c k ob)
        (mkS sb tgt (sprep c r) (c.s0.sp - 96#64) ps m v) ∗ roData c.pl) ∗ sframe c k sv := by
  exact small_call_pre_pf c hI sb tgt ps

/-- STUB (machine, `0x12b8`-`0x12d8`): the encrypted counter XORed with the input block and
stored, the counter word advanced; back to the loop head, or to the exit after the last block. -/
theorem small_post (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {k : Nat}
    {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128} {m : Memory}
    {sv ob : List (BitVec 8)} (hI : SInv c k r v m sv ob) {sb : State} {tgt : BitVec 64}
    {ps : PState} {sf : State} (hret : Ret (P c.pl c.ex) (sprep c r) (c.s0.sp - 96#64) v sf)
    (hpost : sf.mem ⊨ encryptCSpec.post (gAes c k ob)
      (mkS sb tgt (sprep c r) (c.s0.sp - 96#64) ps m v) sf ∗ roData c.pl ∗ sframe c k sv)
    {Q : State → Prop}
    (hloop : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (sv' ob' : List (BitVec 8)), SInv c (k + 1) r' v' m' sv' ob' →
      (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sf (Af c.pl 520) r' (c.s0.sp - 96#64) ps' m' v') Q)
    (hexit : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (sv' ob' cb' : List (BitVec 8)), SExit c r' v' m' sv' ob' cb' →
      (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sf (Af c.pl 572) r' (c.s0.sp - 96#64) ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) sf Q := by
  exact small_post_pf hcpu c hE hI hret hpost hloop hexit

/-- STUB (machine, `0x12dc`-`0x12f8`): the two blocks at `sp + 0x40` zeroed, `x19`-`x23`,
`x29`, `x30` restored, `sp` back, `ret`. -/
theorem small_exit (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {sv ob cb : List (BitVec 8)} (hC : (P c.pl c.ex).CodeLoaded m)
    (hX : SExit c r v m sv ob cb) {Q : State → Prop} (hQ : Fin c Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 572) r (c.s0.sp - 96#64) ps m v) Q := by
  exact small_exit_pf hcpu c hE hrun hC hX hQ

/-! ## Assembly -/

/-- One pass of the small loop: the call of `AES_encrypt` through its contract. -/
theorem small_pass (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {sv ob : List (BitVec 8)}
    (hC : (P c.pl c.ex).CodeLoaded m) (hI : SInv c k r v m sv ob) {Q : State → Prop}
    (hloop : ∀ (sf : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (sv' ob' : List (BitVec 8)), sf.status = .Running →
      SInv c (k + 1) r' v' m' sv' ob' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sf (Af c.pl 520) r' (c.s0.sp - 96#64) ps' m' v') Q)
    (hexit : ∀ (sf : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (sv' ob' cb' : List (BitVec 8)), sf.status = .Running →
      SExit c r' v' m' sv' ob' cb' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sf (Af c.pl 572) r' (c.s0.sp - 96#64) ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 520) r (c.s0.sp - 96#64) ps m v) Q := by
  refine small_prep hcpu c hE hrun hC hI ?_
  have hal : (c.s0.sp - 96#64) &&& 0b1111#64 = 0#64 := al16_sub c.s0.sp 96 rfl (by decide) c.hal
  refine call_internal (gAes c k ob) publicOk_AES_encrypt.2 hE (off := AESoff)
    (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) rfl (sframe c k sv) hrun hal hC
    (fun sf hs => AesGcmAllInitFrozen.steps_cl hs _ hC) (small_call_pre c hI sb _ ps) ?_
  intro sf hret hpost
  exact small_post hcpu c hE hI hret hpost
    (fun r' ps' m' v' sv' ob' hI' hC' => hloop sf r' ps' m' v' sv' ob' hret.running hI' hC')
    (fun r' ps' m' v' sv' ob' cb' hX hC' => hexit sf r' ps' m' v' sv' ob' cb' hret.running hX hC')

/-- The small loop, from its head to the return. -/
theorem small_loop (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {Q : State → Prop}
    (hQ : Fin c Q) : ∀ (d k : Nat) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (sv ob : List (BitVec 8)), c.n - k = d →
      sb.status = .Running → (P c.pl c.ex).CodeLoaded m → SInv c k r v m sv ob →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 520) r (c.s0.sp - 96#64) ps m v) Q := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k sb r ps m v sv ob hd hrun hC hI
    have := hI.hk
    exact small_pass hcpu c hE hrun hC hI
      (fun sf r' ps' m' v' sv' ob' hrun' hI' hC' =>
        ih (c.n - (k + 1)) (by omega) (k + 1) sf r' ps' m' v' sv' ob' rfl hrun' hC' hI')
      (fun sf r' ps' m' v' sv' ob' cb' hrun' hX hC' => small_exit hcpu c hE hrun' hC' hX hQ)

/-- Blocks < 8. -/
theorem small_ok (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex)
    (hpc : c.s0.pc = Af c.pl 0) (hC : (P c.pl c.ex).CodeLoaded c.s0.mem) (h8 : c.n < 8)
    (hr : EntryRegs c c.s0.regs.regs) (hm : c.Mem c.s0.mem 0 (memRegion c.T (frB c.nr)))
    {Q : State → Prop} (hQ : Fin c Q) : Reach cpu (P c.pl c.ex) c.s0 Q :=
  small_entry hcpu c hE hpc hC h8 hr hm fun r ps m v sv ob hI hC' =>
    small_loop hcpu c hE hQ _ 0 c.s0 r ps m v sv ob rfl c.hrun hC' hI

/-- `internalOk`, entered with the precondition under `within` (as in the `armv8` GCM proof). -/
theorem internalOk_of_within {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α}
    (off : Nat) (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)),
      EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R := hpre
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc,
    Satisfies.of_eq hpost (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩

/-- The development theorem. -/
theorem ctr32_ok :
    publicOk "ossl_bsaes_ctr32_encrypt_blocks"
      (onCpu BaseCpu (bsCtrSpec fun kl => 128 * AesGcmDebian.Fips197.rounds kl - 16)) := by
  refine ⟨by unfold opensslDebianAesGcmAllLib; decide +kernel, internalOk_of_within F0
    (by unfold opensslDebianAesGcmAllText; decide +kernel)
    (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE g R s0 hpc hrun hpre hal hCL => ?_⟩
  simp only [onCpu, withPure] at hpre
  rw [sepConj_assoc] at hpre
  have h1 := sat_sep_mono hpre (within_pure_elim _ _)
  rw [sepConj_assoc] at h1
  obtain ⟨hreq, h2⟩ := sat_pure_sep.mp h1
  have hcpu : CpuHas Bits cpu := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [hreq.1, hreq.2]
  obtain ⟨c, rfl, rfl, rfl, hr, hm, hQ⟩ := run_of_pre (pl := pl) (ex := ex) g R s0 hrun hal h2
  have hpc' : c.s0.pc = Af c.pl 0 := hpc
  refine Reach.mono (Q := Done c.pl (bsCtrSpec frK) g R c.s0) ?_ fun s h => h
  by_cases h8 : c.n < 8
  · exact small_ok hcpu c hE hpc' hCL h8 hr hm hQ
  · exact big_ok_bs hcpu c hE hpc' hCL (by omega) hr hm hQ

end AesGcmDebianAll.Bs.Main
end

theorem solution : type_of% @AesGcmDebianAll.Bs.Main.ctr32_ok := @AesGcmDebianAll.Bs.Main.ctr32_ok
