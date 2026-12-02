-- Prove2me | solution 1 for AesGcmDebianAll.internalOk_aes_gcm_initkey_of_gcmOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:11:19.878723+00:00
-- url     : https://prove2.me/submissions/2a02ddb0-ead0-4e58-a995-250fb4d2975c

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Theorems.hex_40.hex_1a.Thm_AesGcmDebianAll_publicOk_aes_v8_set_encrypt_key
import Theorems.hex_45.hex_a8.Thm_AesGcmDebianAll_publicOk_AES_set_encrypt_key

section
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
end

section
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
end

section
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
end

section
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
end

section
section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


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

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw

end
end

section
section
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

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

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

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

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
end

section
section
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

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmAllLib.program pl ex

abbrev T : CodeBlock := opensslDebianAesGcmAllText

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
theorem gotRelaxed {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    GotRelaxed pl := h.2.1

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

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmAllPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmAllText.symbols = some off) :
    opensslDebianAesGcmAllLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmAllFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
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

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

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

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Flags of `cmp` -/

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
end

section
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

theorem decode_ldr64 (w : BitVec 32) (hK : w &&& 0xffc00000#32 = 0xf9400000#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        (((w.extractLsb' 10 12).zeroExtend 64) <<< 3))) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  have hb := fun i => (show (w.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hK])
  have hc : (w &&& 0x3f000000#32 == 0x39000000#32) = true := by
    simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and] at this ⊢
    interval_cases i <;> simp_all
  have e30 : BitVec.extractLsb' 30 2 w = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (30 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  have e22 : BitVec.extractLsb' 22 2 w = 1#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (22 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  rw [if_pos hc, e30, e22]
  rfl

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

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

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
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

theorem ldrToAdd_class (A : BitVec 32) :
    ldrToAddWord A &&& 0xffc00000#32 = 0x91000000#32 ∧
      (ldrToAddWord A).extractLsb' 0 5 = A.extractLsb' 0 5 ∧
      (ldrToAddWord A).extractLsb' 5 5 = A.extractLsb' 5 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ldrToAddWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp

theorem decode_ldrLo12 {A : BitVec 32} (hA : A &&& 0xffc00000#32 = 0xf9400000#32) (Tg : BitVec 64)
    (hal : Lo12Aligned 3 Tg) :
    decode (lo12Word 3 A Tg) =
      some (.ldr .W64 .X64 false (Reg.fromZRBits (A.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (A.extractLsb' 5 5)) (Tg &&& 0xfff#64))) := by
  have hb := fun i => (show (A.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hA])
  have hm : lo12Word 3 A Tg &&& 0xffc00000#32 = 0xf9400000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have r0 : (lo12Word 3 A Tg).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 3 A Tg).extractLsb' 5 5 = A.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have himm : ((lo12Word 3 A Tg).extractLsb' 10 12).zeroExtend 64 <<< 3 = Tg &&& 0xfff#64 := by
    have hz : ∀ i, i < 3 → Tg.getLsbD i = false := by
      intro i hi
      have := congrArg (fun x => x.getLsbD i) hal
      simp only [lo12AlignMask, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      interval_cases i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      exact hz _ (by omega)
  rw [decode_ldr64 _ hm, r0, r5, himm]

theorem decode_nopWord : decode nopWord = some .nop := by decide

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

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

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

/-- The target of a relocation against an external symbol with addend `0`. -/
theorem target_extern {pl : Placement} {r : RelocEntry} {sym : String} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = none) : T.target pl r = pl.ρ sym := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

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

/-! ## GOT accesses -/

/-- The two relocated instructions of a GOT access, in the linker's three shapes. -/
theorem got_site {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧
    (pl.relax off = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some .nop ∧
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.adr false (.gpr n) (T.target pl r1 - (pl.base + BitVec.ofNat 64 (off + 4))))) ∧
    (pl.relax off = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
        some (.adr true (.gpr n)
          (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)))) ∧
    (pl.relax off = false → pl.relax (off + 4) = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) ((T.target pl r1).extractLsb' 0 12) false)) ∧
    (pl.relax off = false → pl.relax (off + 4) = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.ldr .W64 .X64 false (.gpr n)
          (.Offset (.gpr n) (T.target pl r1 &&& 0xfff#64)))) := by
  have hg' := hg
  unfold CodeBlock.gotPairAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, a1⟩, a2⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0xf9400000#32 := by simpa [isLdr64UnsignedWord] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, hr2⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, a1, a2]
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have nr1 : T.relaxableAt off = false := by
    unfold CodeBlock.relaxableAt; rw [h1, h2]; simp [k1]
  have x1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [nr1]; rfl
  have x2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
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
  have gprev : (decide (4 ≤ off) && (T.gotPairAt (off - 4) && pl.relax (off - 4))) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have gprev' : (decide (4 ≤ off) && T.gotPairAt (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have g1 : r1.kind.isGotOrTlsIe = true := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = true := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [x1, hprev, g1, hnu, ht1, hw1, hg, Bool.and_assoc, gprev, gprev', Bool.true_and,
      Bool.false_eq_true, if_false, Bool.true_or, Bool.or_false]
    cases pl.relax off
    · simp only [Bool.false_eq_true, if_false]; rw [k1]; rfl
    · simp only [if_true]; rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) =
      if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else if pl.relax (off + 4) then lo12Word 0 (ldrToAddWord w2) (T.target pl r1)
      else lo12Word 3 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [x2, e4, d4, x1, g2, hnu, ht2, tt, hw2, hg, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.false_eq_true, if_false, Bool.or_true]
    cases pl.relax off
    · cases pl.relax (off + 4)
      · simp only [Bool.false_eq_true, if_false]; rw [k2]; rfl
      · simp only [Bool.false_eq_true, if_false, if_true]; rw [k2]; rfl
    · simp only [if_true]
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  refine ⟨hn, fun c1 => ?_, fun c1 => ?_, fun c1 c2 => ?_, fun c1 c2 => ?_⟩
  · simp only [c1, if_true] at f1 f2
    rw [decode_nopWord] at f1
    have hrg : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, Bool.and_self, if_true] at hr2
      exact hr2
    rw [decode_adrRelaxed _ hrg, rd2, fromZR_ne hn] at f2
    exact ⟨f1, f2⟩
  · simp only [c1, Bool.false_eq_true, if_false] at f1
    have hrg : AdrpInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
      rw [ht1, k1] at hr1
      simp only [CodeBlock.relocInRange, c1, Bool.and_false, Bool.false_eq_true, if_false] at hr1
      exact hr1
    rw [f1, decode_adrp cA hrg, hrd, fromZR_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false, if_true] at f2
    obtain ⟨q1, q2, q3⟩ := ldrToAdd_class w2
    rw [f2, decode_addLo12 q1, q2, q3, rd2, rn2, fromSP_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false] at f2
    have hrg : Lo12Aligned 3 (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, c2, Bool.and_false,
        Bool.false_eq_true, if_false] at hr2
      exact hr2
    rw [f2, decode_ldrLo12 cB _ hrg, rd2, rn2, fromZR_ne hn, fromSP_ne hn]

/-- A GOT access that the linker relaxed (`gotDirect`, for a function of the block always, by
`GotLocalRelaxed`) puts the symbol's address into `xN`. -/
theorem got_direct {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) (hd : gotDirect pl off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  obtain ⟨hn, s1, s2, s3, _⟩ := got_site hP hCL h1 h2 hg hw1 hw2 hrd
  cases c1 : pl.relax off
  · have c2 : pl.relax (off + 4) = true := by
      simpa [gotDirect, c1] using hd
    refine Reach.mk hrun (s2 c1) ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine Reach.mk hrun (s3 c1 c2) ?_
    rw [ex_add_imm _ _ hn hn, upd_upd, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · obtain ⟨f1, f2⟩ := s1 c1
    refine Reach.mk hrun f1 ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel]
    exact h

end AesGcmAllFw

end
end

section
section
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

end AesGcmAllFw

end
end

section
section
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

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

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

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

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

/-- What a caller knows after a call from the registers `r`, `sp`, `v` with return address
`r 30`: the state `sf` is running at the return address with the callee-saved state restored,
the code still loaded. -/
structure Ret (p : Program) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = r 30#5
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64
  code : p.CodeLoaded sf.mem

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
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmAllFw

end
end

section
section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian

end AesGcmAllFw

end
end

section
section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

end AesGcmPort

end
end

section
section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj
open AesGcmAllFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

/-- Keeps the names that the `open … (…)` lines list reachable when a solution is pruned. -/
instance portKeep : Inhabited Unit :=
  have _ := (@AesGcmAllFw.lo, @AesGcmAllFw.hi, @AesGcmAllFw.pm, @AesGcmAllFw.revD)
  have _ := @AesGcmAllFw.trunc64_eq_lo
  have _ := @AesGcmAllFw.ext8_eq
  have _ := @AesGcmAllFw.lo_append
  have _ := @AesGcmAllFw.hi_append
  have _ := @AesGcmAllFw.hi_lo_self
  ⟨()⟩

end AesGcmPort

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (lo hi revD lo_append hi_append)

end AesGcmPort

end
end

section
section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AesGcmAllFw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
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


/-- Keeping the cells of every read-execute byte. -/
def KeepRx (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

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

abbrev Wr (m : Memory) (b : BitVec 64) : Prop :=
  ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true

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
end

section
section
/-! # Shared lemmas of the `initkey` proofs

Stack frames as byte slices and cells, the instruction shapes the C code of the provider uses that
the framework lacks, fetch through a slice at a variable base, the capability word, and the engine of
the provider context. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

variable {cpu : V2.Cpu}

theorem steps_cl' {p : Program} {s sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := AesGcmAllInitFrozen.steps_cl h p hL

/-! ## Stack frames -/

theorem memRegion_zero (a : BitVec 64) : memRegion a 0 = emp := by
  have h1 : memRegion a 0 ⊢ emp := by
    intro h hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 0 (by omega) h hh
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact hb
  have h2 : emp ⊢ memRegion a 0 := fun h hh => bytes_entails_memRegion a [] h hh
  ext h
  exact ⟨h1 h, h2 h⟩

theorem bytes8_word (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem sub_add8 (sp : BitVec 64) (a : Nat) :
    sp - BitVec.ofNat 64 (a + 8) + 8#64 = sp - BitVec.ofNat 64 a := by
  rw [show BitVec.ofNat 64 (a + 8) = BitVec.ofNat 64 a + 8#64 by rw [BitVec.ofNat_add]]
  generalize BitVec.ofNat 64 a = x
  bv_omega

theorem slots_eq (sp : BitVec 64) (k : Nat) : ∀ (n : Nat) (cont : SepProp → SepProp),
    stackFrameSlotsCont sp k (n + 1) cont =
      ∃∗ bs : List (BitVec 8), ⌜bs.length = 8 * (n + 1)⌝ ∗
        cont ((sp - BitVec.ofNat 64 (8 * (k + n + 1))) ↦ₛ bs) := by
  intro n
  induction n with
  | zero =>
    intro cont
    ext h
    simp only [stackFrameSlotsCont, SepProp.holds_sepExists_iff, pure_sepConj_holds]
    have e : (k + 1) * 8 = 8 * (k + 0 + 1) := by omega
    rw [e]
    constructor
    · rintro ⟨v, hv⟩
      rw [pointsTo64_eq_bytes] at hv
      exact ⟨unpack64 v, rfl, hv⟩
    · rintro ⟨bs, hl, hb⟩
      obtain ⟨v, rfl⟩ := bytes8_word bs hl
      exact ⟨v, by rw [pointsTo64_eq_bytes]; exact hb⟩
  | succ n ih =>
    intro cont
    ext h
    rw [stackFrameSlotsCont]
    simp only [SepProp.holds_sepExists_iff, ih, pure_sepConj_holds]
    have e1 : (k + n + 2) * 8 = 8 * (k + n + 1) + 8 := by omega
    have e2 : 8 * (k + (n + 1) + 1) = 8 * (k + n + 1) + 8 := by omega
    have key : ∀ (v : BitVec 64) (bs : List (BitVec 8)),
        ((sp - BitVec.ofNat 64 ((k + n + 2) * 8)) ↦₆₄ v) ∗
          ((sp - BitVec.ofNat 64 (8 * (k + n + 1))) ↦ₛ bs) =
        ((sp - BitVec.ofNat 64 (8 * (k + (n + 1) + 1))) ↦ₛ (unpack64 v ++ bs)) := by
      intro v bs
      rw [e1, e2, pointsToBytes_append, pointsTo64_eq_bytes, unpack64_length,
        show BitVec.ofNat 64 8 = 8#64 from rfl, sub_add8]
    constructor
    · rintro ⟨v, bs, hl, hb⟩
      rw [key] at hb
      exact ⟨_, by simp [hl]; omega, hb⟩
    · rintro ⟨bs, hl, hb⟩
      obtain ⟨v, hv⟩ := bytes8_word (bs.take 8) (by simp; omega)
      refine ⟨v, bs.drop 8, by simp; omega, ?_⟩
      rw [key, hv, List.take_append_drop]
      exact hb

theorem frame_eq (sp : BitVec 64) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) :
    stackFrameAt sp N = ∃∗ bs : List (BitVec 8), ⌜bs.length = N⌝ ∗ ((sp - BitVec.ofNat 64 N) ↦ₛ bs) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 8 * (n + 1) := ⟨N / 8 - 1, by omega⟩
  unfold stackFrameAt
  rw [if_neg (by simp; omega), if_pos (by simpa using h8)]
  unfold stackFrameSlotsFrom
  rw [show N / 8 = n + 1 by omega, slots_eq]
  simp only [Nat.zero_add, ← hn]

/-- The contracts' `stackFrame s N` (a region) as stack slots. -/
theorem region_frame (s : State) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) (hN : N < 2 ^ 64) :
    stackFrame s N = stackFrameAt s.sp N := by
  rw [frame_eq _ N h8 h0]
  unfold stackFrame
  ext h
  constructor
  · intro hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes _ N hN h hh
    exact ⟨bs, hb⟩
  · rintro ⟨bs, hb⟩
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    have := bytes_entails_memRegion (s.sp - BitVec.ofNat 64 N) bs h hb
    rwa [hl] at this

/-- The top `a` bytes and the `b` bytes below them. -/
theorem frame_split (sp : BitVec 64) (a b N : Nat) (hN : N = a + b) (ha : a % 8 = 0) (ha0 : 0 < a)
    (hb : b % 8 = 0) (hb0 : 0 < b) :
    stackFrameAt sp N = stackFrameAt (sp - BitVec.ofNat 64 a) b ∗ stackFrameAt sp a := by
  subst hN
  rw [frame_eq sp (a + b) (by omega) (by omega), frame_eq _ b hb hb0, frame_eq sp a ha ha0]
  have e1 : sp - BitVec.ofNat 64 a - BitVec.ofNat 64 b = sp - BitVec.ofNat 64 (a + b) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 a = x; generalize BitVec.ofNat 64 b = y
    bv_omega
  have e2 : sp - BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 b = sp - BitVec.ofNat 64 a := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 a = x; generalize BitVec.ofNat 64 b = y
    bv_omega
  ext h
  simp only [sepExists_sepConj, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨bs, hh⟩
    obtain ⟨hl, hh⟩ := pure_sepConj_holds.mp hh
    rw [pointsToBytes_split _ bs b (by omega), e2] at hh
    refine ⟨bs.take b, ?_⟩
    rw [sepConj_assoc, pure_sepConj_holds]
    refine ⟨by simp; omega, ?_⟩
    rw [e1, sepConj_comm, sepExists_sepConj, SepProp.holds_sepExists_iff]
    refine ⟨bs.drop b, ?_⟩
    rw [sepConj_assoc, pure_sepConj_holds]
    refine ⟨by simp; omega, ?_⟩
    rw [sepConj_comm]; exact hh
  · rintro ⟨l, hh⟩
    rw [sepConj_assoc, pure_sepConj_holds] at hh
    obtain ⟨hl, hh⟩ := hh
    rw [sepConj_comm, sepExists_sepConj, SepProp.holds_sepExists_iff] at hh
    obtain ⟨u, hh⟩ := hh
    rw [sepConj_assoc, pure_sepConj_holds] at hh
    obtain ⟨hu, hh⟩ := hh
    refine ⟨l ++ u, ?_⟩
    rw [pure_sepConj_holds, pointsToBytes_append, hl, e2, ← e1, sepConj_comm]
    exact ⟨by simp; omega, hh⟩

theorem frame32 (sp : BitVec 64) :
    stackFrameAt sp 32 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗ ((sp - 8#64) ↦₆₄ v3) :=
  rfl

theorem two_write {m : Memory} {a b x y : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F) (x' y' : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      ((m.write64 a x').write64 b y' ⊨ (a ↦₆₄ x') ∗ (b ↦₆₄ y') ∗ F) := by
  have h1 := sat64_read hs
  have hb : m ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq hs (by ac_rfl)
  have h2 := sat64_read hb
  have w1 := sat64_write hs x'
  have w1' : m.write64 a x' ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x') ∗ F) := Satisfies.of_eq w1 (by ac_rfl)
  have w2 := sat64_write w1' y'
  exact ⟨h1.2.2, h2.2.2, Satisfies.of_eq w2 (by ac_rfl)⟩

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

theorem ex_tbnz' (t : BitVec 5) (ht : t ≠ 31#5) (b : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 true (.gpr t) b off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD b = true then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD b <;> simp [execInstWithSvc, ht, h]

theorem ex_orr32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ORR (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ||| mask.truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
    State.readReg32, hd, hn]

theorem ex_lsl32_3 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 29 28) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 <<< 3).zeroExtend 64)) sp ps m v := by
  have e : ∀ x y : BitVec 64, evalBitfield .W32 .UBFM x y 29 28 =
      ((y.truncate 32) <<< 3).zeroExtend 64 := by
    intro x y
    have h : evalBitfield .W32 .UBFM x y 29 28 =
        ((((y.truncate 32).zeroExtend 64) <<< 3).truncate 32).zeroExtend 64 := rfl
    rw [h]; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega, show i - 3 < 64 by omega]
  simp [execInstWithSvc, execBitfield, State.readReg, State.writeReg, State.readReg32, hd, hn, e]

end exec

/-! ## The capability word -/

theorem cap_read {m : Memory} {pl : Placement} {cap : BitVec 32} {F : SepProp}
    (h : m ⊨ capRes pl cap ∗ F) :
    m.canRead (pl.ρ "OPENSSL_armcap_P") 4 = true ∧ m.read32 (pl.ρ "OPENSSL_armcap_P") = cap := by
  have hR : Readable m (pl.ρ "OPENSSL_armcap_P") (leBytes 4 cap) := readable_of_ro h
  have l4 : (leBytes 4 cap).length = 4 := leBytes_length _ _
  refine ⟨?_, ?_⟩
  · have := canRead_slice hR 0 4 (by omega)
    simpa using this
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hj : i / 8 < 4 := by omega
    have e := read32_of hR 0 (by omega) (i / 8) hj
    rw [show pl.ρ "OPENSSL_armcap_P" + BitVec.ofNat 64 0 = pl.ρ "OPENSSL_armcap_P" from by simp] at e
    rw [leBytes_getElem _ _ _ (by rw [l4]; omega)] at e
    have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) e
    simp only [BitVec.getLsbD_extractLsb'] at this
    have hi8 : i % 8 < 8 := Nat.mod_lt _ (by omega)
    simp only [hi8, decide_true, Bool.true_and, zero_add] at this
    rw [show 8 * (i / 8) + i % 8 = i by omega] at this
    simpa [hi] using this

/-! ## The engine of the provider context -/

theorem add_ofNat_eq (ctx : BitVec 64) (a b c : Nat) (h : a + b = c) :
    ctx + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ctx + BitVec.ofNat 64 c := by
  rw [add_add_ofNat, h]

theorem eng_split (ctx : BitVec 64) (eb : List (BitVec 8)) (h : eb.length = 712) :
    ((ctx + 248#64) ↦ₛ eb) =
      ((ctx + 248#64) ↦ₛ eb.take 448) ∗ ((ctx + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
        ((ctx + 704#64) ↦ₛ (eb.drop 456).take 244) ∗ ((ctx + 948#64) ↦ₛ eb.drop 700) := by
  have e1 : ctx + 248#64 + BitVec.ofNat 64 448 = ctx + 696#64 :=
    add_ofNat_eq ctx 248 448 696 rfl
  have e2 : ctx + 696#64 + BitVec.ofNat 64 8 = ctx + 704#64 := add_ofNat_eq ctx 696 8 704 rfl
  have e3 : ctx + 704#64 + BitVec.ofNat 64 244 = ctx + 948#64 := add_ofNat_eq ctx 704 244 948 rfl
  rw [pointsToBytes_split _ eb 448 (by omega), e1,
    pointsToBytes_split _ (eb.drop 448) 8 (by simp; omega), e2, List.drop_drop,
    pointsToBytes_split _ (eb.drop (448 + 8)) 244 (by simp; omega), e3, List.drop_drop]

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

theorem uAt_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  simp only [uAt, unpack64, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
    Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-- The engine closed, from its four parts, when the `ctr` pointer is the word `a`. -/
theorem eng_close {Rep : GcmRep} {cpu : V2.Cpu} {pl : Placement} {ctx : BitVec 64} {st : GcmAbs}
    {cfg : GcmCfg} {cb ks tl : List (BitVec 8)} {a : BitVec 64} (hcfg : CfgCpu cpu cfg)
    (lcb : cb.length = 448) (lks : ks.length = 244) (ltl : tl.length = 12)
    (hR : Rep cfg pl (ctx + 248#64) (ctx + 704#64) cb st) (hK : KeyOk cfg.impl st.key ks)
    (hC : CtrFnOk cpu pl cfg.impl a ∨ (cfg.impl = .c ∧ a = 0#64)) {m : Memory} {F : SepProp}
    (hs : m ⊨ ((ctx + 248#64) ↦ₛ cb) ∗ ((ctx + 696#64) ↦ₛ unpack64 a) ∗ ((ctx + 704#64) ↦ₛ ks) ∗
        ((ctx + 948#64) ↦ₛ tl) ∗ F) :
    m ⊨ provEng (provRepOf Rep) cpu pl ctx st ∗ F := by
  have l2 : (unpack64 a).length = 8 := unpack64_length a
  have hl : (cb ++ unpack64 a ++ ks ++ tl).length = 712 := by simp [lcb, l2, lks, ltl]
  have t1 : (cb ++ unpack64 a ++ ks ++ tl).take 448 = cb := by
    rw [List.append_assoc, List.append_assoc, List.take_left' lcb]
  have d1 : (cb ++ unpack64 a ++ ks ++ tl).drop 448 = unpack64 a ++ (ks ++ tl) := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' lcb]
  have t2 : ((cb ++ unpack64 a ++ ks ++ tl).drop 448).take 8 = unpack64 a := by
    rw [d1, List.take_left' l2]
  have d2 : (cb ++ unpack64 a ++ ks ++ tl).drop 456 = ks ++ tl := by
    rw [show 456 = 448 + 8 from rfl, ← List.drop_drop, d1, List.drop_left' l2]
  have t3 : ((cb ++ unpack64 a ++ ks ++ tl).drop 456).take 244 = ks := by
    rw [d2, List.take_left' lks]
  have d3 : (cb ++ unpack64 a ++ ks ++ tl).drop 700 = tl := by
    rw [show 700 = 456 + 244 from rfl, ← List.drop_drop, d2, List.drop_left' lks]
  have ea : uAt 8 (cb ++ unpack64 a ++ ks ++ tl) 448 = a.toNat := by
    rw [← uAt_unpack a]
    apply uAt_congr
    intro k hk
    have : ((cb ++ unpack64 a ++ ks ++ tl).drop 448).take 8 = unpack64 a := t2
    conv_rhs => rw [← this]
    simp only [List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_take, if_pos hk,
      List.getElem?_drop]
  unfold provEng
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb ++ unpack64 a ++ ks ++ tl, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  refine ⟨⟨hl, cfg, hcfg, by rw [t1]; exact hR, by rw [t3]; exact hK, ?_⟩, ?_⟩
  · rw [ea, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rcases hC with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rw [h2]; rfl
  · rw [eng_split ctx _ hl, t1, t2, t3, d3]
    exact Satisfies.of_eq hs (by ac_rfl)

end AesGcmAllProvInit

end
end

section
section
/-! # The code of the two `initkey` functions, fetched through slices at a variable base

`WA` is the 44-word `armv8_aes_gcm_initkey` (text offset `0xf9a0`), `WB` the 53-word `aes_gcm_initkey`
(`0xfa50`). The lemmas are generic in the base `F` and the words `W` of a function (with a slice of
the code, `Slice F W`); facts about relocations are hypotheses, decided for each function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

variable {cpu : V2.Cpu}

def WB : List (BitVec 32) :=
  [0xd503233f#32, 0xa9be7bfd#32, 0x90000003#32, 0xf9400063#32, 0x910003fd#32, 0xa90153f3#32,
   0xaa0003f3#32, 0x910b0274#32, 0xb9400063#32, 0xaa0103e0#32, 0x531d7041#32, 0xaa1403e2#32,
   0x37100403#32, 0x370002c3#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32, 0xaa1403e1#32,
   0x9103e260#32, 0x94000000#32, 0xd2800002#32, 0x39415261#32, 0x52800020#32, 0xf9015e62#32,
   0x321e0021#32, 0x39015261#32, 0xa94153f3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32,
   0xd2800002#32, 0xd2800003#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0x94000000#32,
   0x90000002#32, 0xf9400042#32, 0xaa1403e1#32, 0x9103e260#32, 0x94000000#32, 0x90000002#32,
   0xf9400042#32, 0x17ffffea#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32, 0xaa1403e1#32,
   0x9103e260#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32, 0x17ffffe1#32]

theorem slB : Slice 0xfa50 WB := by unfold Slice WB; decide +kernel

/-! ## Fetch, one instruction -/

theorem wordAt_i {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) {i off : Nat} {w : BitVec 32}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff]
  show opensslDebianAesGcmAllText.wordAt (F + 4 * i) = w
  rw [wordAt_of_slice sl i hi, e]

/-- An unrelocated instruction of the function: one step. -/
theorem stepI {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) (hF4 : F % 4 = 0) (hFl : F + 4 * W.length ≤ 79792)
    {i off : Nat} {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i) (hr : T.relocAt? off = none)
    (hd : decode w = some ins)
    (h : Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  exact Reach.mk hrun (fetch_slice hP hCL sl i off hw ⟨hoff, by omega, by omega⟩ hr hd) h hg

/-- As `stepI`, for an instruction that may store: the code stays loaded. -/
theorem stepCI {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) (hF4 : F % 4 = 0) (hFl : F + 4 * W.length ≤ 79792)
    {i off : Nat} {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i) (hr : T.relocAt? off = none)
    (hd : decode w = some ins)
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)).mem →
      Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  exact Reach.mkC hrun hCL (fetch_slice hP hCL sl i off hw ⟨hoff, by omega, by omega⟩ hr hd) h hg

/-! ## GOT accesses to functions of the block, and calls -/

/-- The relocations of a GOT access to `sym` at `off`. -/
def gotChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some _ => (r1.kind == .adrGotPage) && (r1.sym == sym) && (r1.addend == 0)
  | _, _ => false

/-- The relocation half of `gotPairAt` at `off`. -/
def gotRel (off : Nat) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some r2 => (r1.kind == .adrGotPage) && (r2.kind == .ld64GotLo12Nc) &&
      (r1.sym == r2.sym) && (r1.addend == 0) && (r2.addend == 0)
  | _, _ => false

/-- The word half of `gotPairAt`. -/
def gotWords (w1 w2 : BitVec 32) : Bool :=
  isAdrpWord w1 && isLdr64UnsignedWord w2 && ((w1 &&& 0x1f#32) == (w2 &&& 0x1f#32)) &&
    (((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32)) && ((w1 &&& 0x1f#32) != 0x1f#32)

theorem gotPair_of {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) {off i : Nat} {w1 w2 : BitVec 32}
    (hr : gotRel off = true) (hw1 : W[i]? = some w1) (hw2 : W[i + 1]? = some w2)
    (hoff : off = F + 4 * i) (h : gotWords w1 w2 = true) : T.gotPairAt off = true := by
  have e1 := wordAt_i sl hw1 hoff
  have e2 := wordAt_i sl hw2 (off := off + 4) (by omega)
  unfold gotRel at hr
  unfold CodeBlock.gotPairAt
  unfold gotWords at h
  split at hr
  · rename_i r1 r2 h1 h2
    rw [h1, h2]
    simp only [Bool.and_eq_true] at hr h ⊢
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hr
    obtain ⟨⟨⟨⟨f, g⟩, i'⟩, j⟩, k⟩ := h
    rw [e1, e2]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i'⟩, j⟩, k⟩
  · cases hr

theorem gp_sl {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) {i : Nat} {w1 w2 : BitVec 32}
    (hw1 : W[i]? = some w1) (hw2 : W[i + 1]? = some w2) (hr : gotRel (F + 4 * i) = true)
    (hg : gotWords w1 w2 = true) : T.gotPairAt (F + 4 * i) = true :=
  gotPair_of sl hr hw1 hw2 rfl hg

theorem got_fn {pl : Placement} {ex : String → Option (State → State)}
    (hE : AesGcmDebianAll.EnvOk pl ex) {F : Nat} {W : List (BitVec 32)} (sl : Slice F W)
    {off o i : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (hc : gotChk off sym = true) (hg : T.gotPairAt off = true)
    (hsym : lookup sym opensslDebianAesGcmAllText.symbols = some o)
    (hmem : sym ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (hw1 : W[i]? = some w1) (hw2 : W[i + 1]? = some w2) (hoff : off = F + 4 * i)
    (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (pl.base + BitVec.ofNat 64 o)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold gotChk at hc
  split at hc
  · rename_i r1 r2 h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨k, es⟩, ea⟩ := hc
    have hd : AesGcmDebianAll.gotDirect pl off = true := by
      have := gotRelaxed hE r1 (reloc_mem h1) k
      rwa [reloc_off h1] at this
    refine got_direct (placeable hE) h1 h2 hg hd (wordAt_i sl hw1 hoff)
      (wordAt_i sl hw2 (off := off + 4) (by omega)) hrd hrun hCL ?_
    rw [target_symbol es ea hsym]
    exact h
  · cases hc

/-- The relocation of a `bl sym` at `off`. -/
def blChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off with
  | some r => (r.kind == .call26) && (r.sym == sym) && (r.addend == 0) && (T.b2bNext? r).isNone
  | none => false

/-- `bl sym` at `off`, for a function `sym` of the block at offset `o`. -/
theorem bl_fn {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (sl : Slice F W)
    {off o i : Nat} {sym : String}
    (hc : blChk off sym = true) (hsym : lookup sym opensslDebianAesGcmAllText.symbols = some o)
    (hw : W[i]? = some 0x94000000#32) (hoff : off = F + 4 * i)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 o)
      (upd r 30#5 (pl.base + BitVec.ofNat 64 (off + 4))) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k, es⟩, ea⟩, hb⟩ := hc
    have f := fetch_bl hP hCL h1 k hb (wordAt_i sl hw hoff)
    refine Reach.mk hrun f ?_
    rw [ex_bl, target_symbol es ea hsym, pc4,
      show pl.base + BitVec.ofNat 64 off + (pl.base + BitVec.ofNat 64 o -
        (pl.base + BitVec.ofNat 64 off)) = pl.base + BitVec.ofNat 64 o by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact h
  · cases hc

theorem pcI (b : BitVec 64) (k : Nat) : b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc4 b k

end AesGcmAllProvInit

end
end

section
section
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
end

section
section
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

open AesGcmAllArm in
/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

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

theorem Range_mono {a : BitVec 64} {n k : Nat} (h : UserSpace.Range a n) (hk : k ≤ n) :
    UserSpace.Range a k := by
  unfold UserSpace.Range at *; omega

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

theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (AesGcmAllArm.within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (AesGcmAllArm.within_split P Q)
  exact Satisfies.of_eq this (by ac_rfl)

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

/-- The `Range` of an owned block, from `within`. -/
theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

theorem rng_bytesIn {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (bytesIn ro a bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  unfold bytesIn at h
  cases ro
  · exact rng_bytes h hn
  · obtain ⟨h0, hh, hm⟩ := h
    obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
    exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_memRegion {a : BitVec 64} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (memRegion a n) ∗ F) (hn : 0 < n) : UserSpace.Range a n := by
  have := sat_sep_mono h (AesGcmAllArm.memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn

theorem rng_stack {s : State} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (stackFrame s n) ∗ F) (hn : 0 < n) :
    UserSpace.Range (s.sp - BitVec.ofNat 64 n) n := rng_memRegion h hn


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

theorem rng_bytesRO {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ᵣ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (sepAll (l.map fun d => g d ↦ᵣ f d)) ∗ F) :
    ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length := by
  induction l generalizing F with
  | nil => intro d hd; simp at hd
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons] at h
    have h2 := within_split' h
    intro e he hl
    rcases List.mem_cons.mp he with rfl | he
    · exact rng_bytesRO (Satisfies.of_eq h2 rfl) hl
    · exact ih (F := (UserSpace.within (g d ↦ᵣ f d)) ∗ F)
        (Satisfies.of_eq h2 (by ac_rfl)) e he hl

/-- The read-only data of the library is below `2^48`, from `within` at an entry. -/
theorem bnd_roData {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (roData pl) ∗ F) : Bnd (roData pl) := by
  unfold roData at *
  exact Bnd_sepAll_map _ _ _ (rng_sepAll_map _ _ _ h)


/-- `publicOk_ofW` for an internal function. -/
theorem internalOk_ofW {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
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
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost
    (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩


end AesGcmAll128.B

end
end

section
section
/-! # The three calls of `initkey`: the key schedule and `CRYPTO_gcm128_init`

Each takes the abstract state at the callee's entry (`mkS sb tgt r sp ps m v`), the
`UserSpace.Range`s of what it passes and `Bnd (roData pl)` (`B_Within`), and returns what the callee
leaves at its return. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {sb : State}
  {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop} {F : SepProp}

theorem bits_read {x : BitVec 64} {n : Nat} (h : x.toNat = 8 * n) (hn : n ≤ 32) :
    (x.truncate 32).toNat = 8 * n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, h]
  omega

/-- `aes_v8_set_encrypt_key(key, 8 |key|, c + 704)`. -/
theorem call_sk_v8 (hE : EnvOk pl ex) (hsk : publicOk "aes_v8_set_encrypt_key"
      (onCpu ReqAes AesGcmDebian.setKeySpec))
    {kp c : BitVec 64} {ro : Bool} {key ks : List (BitVec 8)} (hrq : ReqAes cpu)
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl "aes_v8_set_encrypt_key")
    (h0 : r 0#5 = kp) (h1 : (r 1#5).toNat = 8 * key.length) (h2 : r 2#5 = c + 704#64)
    (hkp : kp ≠ 0#64) (hc0 : c + 704#64 ≠ 0#64) (hkl : KeyLenOk key.length) (hks : ks.length = 244)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hrk : UserSpace.Range kp key.length) (hrks : UserSpace.Range (c + 704#64) 244)
    (hrs : UserSpace.Range (sp - 16#64) 16) (hro : Bnd (roData pl))
    (hm : m ⊨ bytesIn ro kp key ∗ ((c + 704#64) ↦ₛ ks) ∗ memRegion (sp - 16#64) 16 ∗ roData pl ∗ F)
    (hc : ∀ (sf : State) (ks' : List (BitVec 8)), Ret (P pl ex) r sp v sf → KeyOk .v8 key ks' →
      (sf.mem ⊨ bytesIn ro kp key ∗ ((c + 704#64) ↦ₛ ks') ∗ memRegion (sp - 16#64) 16 ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = kp := by
    simp only [mkS_readGpr, Reg.x0]; simpa using h0
  have e2 : (mkS sb tgt r sp ps m v).readReg64 .x2 = c + 704#64 := by
    simp only [mkS_readGpr, Reg.x2]; simpa using h2
  have e1 : ((mkS sb tgt r sp ps m v).readReg32 .x1).toNat = 8 * key.length := by
    have hk : key.length ≤ 32 := by unfold KeyLenOk at hkl; omega
    exact bits_read h1 hk
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  refine call_internal (cpu := cpu) (ro, key, ks) hsk.2 hE (off := 0)
    (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnAddr_of (by decide +kernel))) F hrun hal hCL
    hpc ?_ ?_
  · simp only [onCpu, withPure, AesGcmDebian.setKeySpec, e0, e2, stackFrame, mkS_sp,
      show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl, sepConj_assoc]
    refine within_pre ?_ ?_
    · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => hrk)
        (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_memRegion _ _ hrs) hro))))
      rw [hks]; exact hrks
    · rw [sepConj_assoc, sat_pure_sep]
      refine ⟨hrq, ?_⟩
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨hkl, e1, hks, ?_, ?_⟩, ?_⟩
      · exact hkp
      · exact hc0
      · exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hret hpost
    simp only [onCpu, withPure, AesGcmDebian.setKeySpec, e0, e2, stackFrame, mkS_sp,
      show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl, sepConj_assoc] at hpost
    rw [sat_pure_sep] at hpost
    have hpost2 : sf.mem ⊨ (∃∗ ks' : List (BitVec 8), ⌜KeySchedOk key ks'⌝ ∗ ((c + 704#64) ↦ₛ ks')) ∗
        (bytesIn ro kp key ∗ memRegion (sp - 16#64) 16 ∗ roData pl ∗ F) :=
      Satisfies.of_eq hpost.2 (by ac_rfl)
    rw [sepExists_sepConj, sat_sepExists] at hpost2
    obtain ⟨ks', hpost3⟩ := hpost2
    rw [sepConj_assoc, sat_pure_sep] at hpost3
    obtain ⟨hsched, hpost4⟩ := hpost3
    exact hc sf ks' hret hsched (Satisfies.of_eq hpost4 (by ac_rfl))

/-- `AES_set_encrypt_key(key, 8 |key|, c + 704)`, which uses no stack. -/
theorem call_sk_c (hE : EnvOk pl ex) (hsk : publicOk "AES_set_encrypt_key" (fun _ _ => setKeyCSpec 0))
    {kp c : BitVec 64} {ro : Bool} {key ks : List (BitVec 8)}
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl "AES_set_encrypt_key")
    (h0 : r 0#5 = kp) (h1 : (r 1#5).toNat = 8 * key.length) (h2 : r 2#5 = c + 704#64)
    (hkp : kp ≠ 0#64) (hc0 : c + 704#64 ≠ 0#64) (hkl : KeyLenOk key.length) (hks : ks.length = 244)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hrk : UserSpace.Range kp key.length) (hrks : UserSpace.Range (c + 704#64) 244)
    (hro : Bnd (roData pl))
    (hm : m ⊨ bytesIn ro kp key ∗ ((c + 704#64) ↦ₛ ks) ∗ roData pl ∗ F)
    (hc : ∀ (sf : State) (ks' : List (BitVec 8)), Ret (P pl ex) r sp v sf → KeyOk .c key ks' →
      (sf.mem ⊨ bytesIn ro kp key ∗ ((c + 704#64) ↦ₛ ks') ∗ roData pl ∗ F) →
        Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = kp := by
    simp only [mkS_readGpr, Reg.x0]; simpa using h0
  have e2 : (mkS sb tgt r sp ps m v).readReg64 .x2 = c + 704#64 := by
    simp only [mkS_readGpr, Reg.x2]; simpa using h2
  have e1 : ((mkS sb tgt r sp ps m v).readReg32 .x1).toNat = 8 * key.length := by
    have hk : key.length ≤ 32 := by unfold KeyLenOk at hkl; omega
    exact bits_read h1 hk
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  refine call_internal (cpu := cpu) (ro, key, ks) hsk.2 hE (off := 68384)
    (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnAddr_of (by decide +kernel))) F hrun hal hCL
    hpc ?_ ?_
  · simp only [setKeyCSpec, e0, e2, stackFrame, mkS_sp, memRegion_zero, emp_sepConj, sepConj_assoc]
    refine within_pre ?_ ?_
    · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => hrk)
        (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro))
      rw [hks]; exact hrks
    · rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨hkl, e1, hks, ?_, ?_⟩, ?_⟩
      · exact hkp
      · exact hc0
      · exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hret hpost
    simp only [setKeyCSpec, e0, e2, stackFrame, mkS_sp, memRegion_zero, emp_sepConj,
      sepConj_assoc] at hpost
    rw [sat_pure_sep] at hpost
    have hpost2 : sf.mem ⊨ (∃∗ ks' : List (BitVec 8), ⌜KeySchedOkC key ks'⌝ ∗ ((c + 704#64) ↦ₛ ks')) ∗
        (bytesIn ro kp key ∗ roData pl ∗ F) :=
      Satisfies.of_eq hpost.2 (by ac_rfl)
    rw [sepExists_sepConj, sat_sepExists] at hpost2
    obtain ⟨ks', hpost3⟩ := hpost2
    rw [sepConj_assoc, sat_pure_sep] at hpost3
    obtain ⟨hsched, hpost4⟩ := hpost3
    exact hc sf ks' hret hsched (Satisfies.of_eq hpost4 (by ac_rfl))

/-- `CRYPTO_gcm128_init(c + 248, c + 704, block)` for the block function of `impl`. -/
theorem call_ginit (hE : EnvOk pl ex) {Rep : GcmRep}
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 Rep))
    {c : BitVec 64} {impl : AesImpl} {key ks cb : List (BitVec 8)} {cap : BitVec 32}
    (hks : KeyOk impl key ks) (hlks : ks.length = 244) (hlcb : cb.length = 448)
    (hcs : CapSound cpu cap) (hcfg : CfgCpu cpu ⟨impl, cap.getLsbD 5⟩)
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl "CRYPTO_gcm128_init")
    (h0 : r 0#5 = c + 248#64) (h1 : r 1#5 = c + 704#64)
    (h2 : r 2#5 = opensslDebianAesGcmAllLib.fnAddr pl (blockFn impl))
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hrc : UserSpace.Range (c + 248#64) 448) (hrks : UserSpace.Range (c + 704#64) 244)
    (hrcap : UserSpace.Range (pl.ρ "OPENSSL_armcap_P") 4)
    (hrs : UserSpace.Range (sp - 4144#64) 4144) (hro : Bnd (roData pl))
    (hm : m ⊨ ((c + 248#64) ↦ₛ cb) ∗ ((c + 704#64) ↦ₛ ks) ∗ capRes pl cap ∗
      memRegion (sp - 4144#64) 4144 ∗ roData pl ∗ F)
    (hc : ∀ (sf : State) (cb' : List (BitVec 8)), Ret (P pl ex) r sp v sf → cb'.length = 448 →
      Rep ⟨impl, cap.getLsbD 5⟩ pl (c + 248#64) (c + 704#64) cb' (GcmAbs.keyed key) →
      (sf.mem ⊨ ((c + 248#64) ↦ₛ cb') ∗ ((c + 704#64) ↦ₛ ks) ∗ capRes pl cap ∗
        memRegion (sp - 4144#64) 4144 ∗ roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 248#64 := by
    simp only [mkS_readGpr, Reg.x0]; simpa using h0
  have e1 : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 704#64 := by
    simp only [mkS_readGpr, Reg.x1]; simpa using h1
  have e2 : (mkS sb tgt r sp ps m v).readReg64 .x2 =
      opensslDebianAesGcmAllLib.fnAddr pl (blockFn impl) := by
    simp only [mkS_readGpr, Reg.x2]; simpa using h2
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  refine call_internal (cpu := cpu) (false, cb, key, ks, cap, impl) hinit.2 hE (off := 58912)
    (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnAddr_of (by decide +kernel))) F hrun hal hCL
    hpc ?_ ?_
  · simp only [gcmInitSpec, e0, e1, e2, stackFrame, mkS_sp,
      show (BitVec.ofNat 64 4144 : BitVec 64) = 4144#64 from rfl, AesGcmDebian.bytesIn,
      Bool.false_eq_true, if_false, sepConj_assoc]
    refine within_pre ?_ ?_
    · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep
        (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (by unfold capRes; exact Bnd_bytesRO _ _ (by rw [leBytes_length]; exact hrcap))
        (Bnd_sep (Bnd_memRegion _ _ hrs) hro))))
      · rw [hlcb]; exact hrc
      · rw [hlks]; exact hrks
    · rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨hlcb, hks, hcs, hcfg, trivial⟩, ?_⟩
      exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hret hpost
    simp only [gcmInitSpec, e0, e1, e2, stackFrame, mkS_sp,
      show (BitVec.ofNat 64 4144 : BitVec 64) = 4144#64 from rfl, AesGcmDebian.bytesIn,
      Bool.false_eq_true, if_false, sepConj_assoc] at hpost
    unfold gcmCtx at hpost
    simp only [sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨cb', hpost⟩ := hpost
    rw [sepConj_assoc, sat_pure_sep] at hpost
    obtain ⟨⟨hl', hrep⟩, hpost⟩ := hpost
    exact hc sf cb' hret hl' hrep (Satisfies.of_eq hpost (by ac_rfl))

end

end AesGcmAllProvInit

end
end

section
section
/-! # The prologue of both `initkey` functions

The first twelve words are the same in both: `paciasp`, the frame record and the saved `x19`, `x20`
(a 32-byte frame), the load of `OPENSSL_armcap_P` through the GOT, `x19 = ctx`, `x20 = ctx + 704`,
`w3 = cap`, `x0 = key`, `w1 = 8 * keylen`, `x2 = x20`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

variable {cpu : V2.Cpu}

def PW : List (BitVec 32) :=
  [0xd503233f#32, 0xa9be7bfd#32, 0x90000003#32, 0xf9400063#32, 0x910003fd#32, 0xa90153f3#32,
   0xaa0003f3#32, 0x910b0274#32, 0xb9400063#32, 0xaa0103e0#32, 0x531d7041#32, 0xaa1403e2#32]

/-- The facts about the prologue of the function at `F` with words `W`. -/
structure Pro (F : Nat) (W : List (BitVec 32)) : Prop where
  sl : Slice F W
  f4 : F % 4 = 0
  fl : F + 4 * W.length ≤ 79792
  w : ∀ i < 12, W[i]? = PW[i]?
  nr : ∀ i ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], T.relocAt? (F + 4 * i) = none
  g1 : T.relocAt? (F + 8) = some { off := F + 8, kind := .adrGotPage, sym := "OPENSSL_armcap_P" }
  g2 : T.relocAt? (F + 8 + 4) =
    some { off := F + 8 + 4, kind := .ld64GotLo12Nc, sym := "OPENSSL_armcap_P" }
  gp : T.gotPairAt (F + 8) = true

theorem proB : Pro 0xfa50 WB :=
  ⟨slB, by decide, by decide, by unfold WB PW; decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    gp_sl slB (i := 2) (w1 := 0x90000003#32) (w2 := 0xf9400063#32) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem Pro.wget {F : Nat} {W : List (BitVec 32)} (hp : Pro F W) {i : Nat} {w : BitVec 32}
    (hi : i < 12) (h : PW[i]? = some w) : W[i]? = some w := by
  rw [hp.w i hi]; exact h

theorem Pro.nr' {F : Nat} {W : List (BitVec 32)} (hp : Pro F W) {i : Nat}
    (hi : i ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11]) {off : Nat} (h : off = F + 4 * i) :
    T.relocAt? off = none := by
  rw [h]; exact hp.nr i hi

theorem armcap_none : lookup "OPENSSL_armcap_P" T.symbols = none := by decide +kernel

theorem bits_of {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : n ≤ 32) :
    (((x.truncate 32) <<< 3).zeroExtend 64).toNat = 8 * n := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.truncate_eq_setWidth, h,
    Nat.shiftLeft_eq]
  have h1 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  have h2 : (n * 2 ^ 3) % 2 ^ 32 = 8 * n := by omega
  rw [h1, h2]
  exact Nat.mod_eq_of_lt (by omega)

theorem pro {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {F : Nat} {W : List (BitVec 32)} (hp : Pro F W)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {cap : BitVec 32} {G : SepProp}
    {o0 o1 o2 o3 : BitVec 64}
    (hrun : s0.status = .Running) (hCL : (P pl ex).CodeLoaded m) (hal : sp &&& 0b1111#64 = 0#64)
    (hm : m ⊨ ((sp - 32#64) ↦₆₄ o0) ∗ ((sp - 24#64) ↦₆₄ o1) ∗ ((sp - 16#64) ↦₆₄ o2) ∗
      ((sp - 8#64) ↦₆₄ o3) ∗ capRes pl cap ∗ G)
    (hcont : ∀ (r1 : BitVec 5 → BitVec 64) (m1 : Memory),
      r1 3#5 = cap.zeroExtend 64 → r1 0#5 = r 1#5 →
      r1 1#5 = ((r 2#5).truncate 32 <<< 3).zeroExtend 64 → r1 2#5 = r 0#5 + 704#64 →
      r1 19#5 = r 0#5 → r1 20#5 = r 0#5 + 704#64 → r1 29#5 = sp - 32#64 → r1 30#5 = r 30#5 →
      (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r1 k = r k) →
      (P pl ex).CodeLoaded m1 →
      (m1 ⊨ ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ r 20#5) ∗ capRes pl cap ∗ G) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F + 48)) r1 (sp - 32#64) ps m1 v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 F) r sp ps m v) Q := by
  have hP := placeable hE
  have hal' : (sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub sp 32 rfl (by decide) hal
  have aneg : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have a8 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a16 : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
  have a24 : sp - 16#64 + 8#64 = sp - 8#64 := by bv_omega
  have hF4 := hp.f4
  have hFl := hp.fl
  obtain ⟨cw0, cw1, hm1⟩ := two_write hm (r 29#5) (r 30#5)
  -- paciasp
  refine stepI hrun hP hCL hp.sl hF4 hFl (i := 0) (hp.wget (i := 0) (by decide) rfl) (by omega)
    (hp.nr' (i := 0) (by simp) (by omega)) (ins := .hint 0x19#7) rfl ?_
  rw [ex_hint, pcI]
  -- stp x29, x30, [sp, #-32]!
  refine stepCI hrun hP hCL hp.sl hF4 hFl (i := 1) (hp.wget (i := 1) (by decide) rfl) (by omega)
    (hp.nr' (i := 1) (by simp) (by omega))
    (ins := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64)) rfl ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact cw0)
    (by rw [aneg, a8]; exact cw1), pcI, aneg, a8]
  intro hCL1
  rw [mkS_mem] at hCL1
  generalize (m.write64 (sp - 32#64) (r 29#5)).write64 (sp - 24#64) (r 30#5) = m1 at hm1 hCL1 ⊢
  -- the GOT load of `OPENSSL_armcap_P`
  have hgd : gotDirect pl (F + 8) = true := by
    have := gotRelaxed hE _ (reloc_mem hp.g1) rfl
    rwa [reloc_off hp.g1] at this
  refine got_direct hP hp.g1 hp.g2 hp.gp hgd (n := 3#5) (w1 := 0x90000003#32) (w2 := 0xf9400063#32)
    (wordAt_i hp.sl (hp.wget (i := 2) (by decide) rfl) (by omega))
    (wordAt_i hp.sl (hp.wget (i := 3) (by decide) rfl) (by omega)) (by decide) hrun hCL1 ?_
  rw [target_extern rfl rfl armcap_none, show F + 8 + 8 = F + 4 * 4 by omega]
  -- mov x29, sp
  refine stepI hrun hP hCL1 hp.sl hF4 hFl (i := 4) (hp.wget (i := 4) (by decide) rfl) (by omega)
    (hp.nr' (i := 4) (by simp) (by omega))
    (ins := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) rfl ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pcI]
  simp only [show BitVec.zeroExtend 64 (0#12) = 0#64 from rfl, BitVec.add_zero]
  -- stp x19, x20, [sp, #16]
  obtain ⟨cw2, cw3, hm2⟩ := two_write (show m1 ⊨ ((sp - 16#64) ↦₆₄ o2) ∗ ((sp - 8#64) ↦₆₄ o3) ∗
      (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ capRes pl cap ∗ G)
      from Satisfies.of_eq hm1 (by ac_rfl)) (r 19#5) (r 20#5)
  refine stepCI hrun hP hCL1 hp.sl hF4 hFl (i := 5) (hp.wget (i := 5) (by decide) rfl) (by omega)
    (hp.nr' (i := 5) (by simp) (by omega))
    (ins := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl ?_
  rw [ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact cw2)
    (by rw [a16, a24]; exact cw3), pcI, a16, a24]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hCL2
  rw [mkS_mem] at hCL2
  generalize (m1.write64 (sp - 16#64) (r 19#5)).write64 (sp - 8#64) (r 20#5) = m2 at hm2 hCL2 ⊢
  have hcap := cap_read (Satisfies.of_eq hm2 (by ac_rfl) : m2 ⊨ capRes pl cap ∗
    (((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
      ((sp - 24#64) ↦₆₄ r 30#5) ∗ G))
  -- mov x19, x0
  refine stepI hrun hP hCL2 hp.sl hF4 hFl (i := 6) (hp.wget (i := 6) (by decide) rfl) (by omega)
    (hp.nr' (i := 6) (by simp) (by omega))
    (ins := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) rfl ?_
  rw [ex_mov 19#5 0#5 (by decide) (by decide), pcI]
  -- add x20, x19, #0x2c0
  refine stepI hrun hP hCL2 hp.sl hF4 hFl (i := 7) (hp.wget (i := 7) (by decide) rfl) (by omega)
    (hp.nr' (i := 7) (by simp) (by omega))
    (ins := .addSubImm .W64 .ADD (.gpr 20#5) (.gpr 19#5) 0x2c0#12 false) rfl ?_
  rw [ex_add_imm 20#5 19#5 (by decide) (by decide), pcI]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true,
    show BitVec.zeroExtend 64 (704#12) = 704#64 from rfl]
  -- ldr w3, [x3]
  refine stepI hrun hP hCL2 hp.sl hF4 hFl (i := 8) (hp.wget (i := 8) (by decide) rfl) (by omega)
    (hp.nr' (i := 8) (by simp) (by omega))
    (ins := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 3#5) 0#64)) rfl ?_
  rw [ex_ldrw 3#5 3#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, BitVec.add_zero]; exact hcap.1), pcI]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, BitVec.add_zero, hcap.2]
  -- mov x0, x1
  refine stepI hrun hP hCL2 hp.sl hF4 hFl (i := 9) (hp.wget (i := 9) (by decide) rfl) (by omega)
    (hp.nr' (i := 9) (by simp) (by omega))
    (ins := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0) rfl ?_
  rw [ex_mov 0#5 1#5 (by decide) (by decide), pcI]
  -- lsl w1, w2, #3
  refine stepI hrun hP hCL2 hp.sl hF4 hFl (i := 10) (hp.wget (i := 10) (by decide) rfl) (by omega)
    (hp.nr' (i := 10) (by simp) (by omega))
    (ins := .bitfield .W32 .UBFM (.gpr 1#5) (.gpr 2#5) 29 28) rfl ?_
  rw [ex_lsl32_3 1#5 2#5 (by decide) (by decide), pcI]
  -- mov x2, x20
  refine stepI hrun hP hCL2 hp.sl hF4 hFl (i := 11) (hp.wget (i := 11) (by decide) rfl) (by omega)
    (hp.nr' (i := 11) (by simp) (by omega))
    (ins := .logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0) rfl ?_
  rw [ex_mov 2#5 20#5 (by decide) (by decide), pcI]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  rw [show F + 4 * 11 + 4 = F + 48 by omega]
  refine hcont _ m2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (fun k h1 h2 => ?_) hCL2 (Satisfies.of_eq hm2 (by ac_rfl))
  have ne : ∀ j : BitVec 5, j.toNat < 21 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by subst e; omega
  simp only [upd_apply, if_neg (ne 20#5 (by decide)), if_neg (ne 19#5 (by decide)),
    if_neg (ne 29#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 2#5 (by decide)),
    if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide))]

end AesGcmAllProvInit

end
end

section
section
/-! # After the key schedule: the block function and `CRYPTO_gcm128_init`

From the state just after the call of the key-schedule function (a GOT load of the block function,
`mov x1, x20`, `add x0, x19, #0xf8`, `bl CRYPTO_gcm128_init`) to the state just after the second
call. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

variable {cpu : V2.Cpu}

/-- The facts about the instructions from word `i0` on: `adrp`/`ldr` (the GOT load of `blk`),
`mov x1, x20`, `add x0, x19, #0xf8`, `bl CRYPTO_gcm128_init`. -/
structure Chain (F : Nat) (W : List (BitVec 32)) (i0 : Nat) (blk : String) (oblk : Nat) : Prop where
  sl : Slice F W
  f4 : F % 4 = 0
  fl : F + 4 * W.length ≤ 79792
  w0 : W[i0]? = some 0x90000002#32
  w1 : W[i0 + 1]? = some 0xf9400042#32
  w2 : W[i0 + 2]? = some 0xaa1403e1#32
  w3 : W[i0 + 3]? = some 0x9103e260#32
  w4 : W[i0 + 4]? = some 0x94000000#32
  nr2 : T.relocAt? (F + 4 * (i0 + 2)) = none
  nr3 : T.relocAt? (F + 4 * (i0 + 3)) = none
  gc : gotChk (F + 4 * i0) blk = true
  gp : T.gotPairAt (F + 4 * i0) = true
  sym : lookup blk opensslDebianAesGcmAllText.symbols = some oblk
  mem : blk ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst
  bl : blChk (F + 4 * (i0 + 4)) "CRYPTO_gcm128_init" = true

theorem chain1 {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {F : Nat} {W : List (BitVec 32)} {i0 : Nat} {blk : String} {oblk : Nat}
    (hc : Chain F W i0 blk oblk) {impl : AesImpl} (hblk : blk = blockFn impl) {Rep : GcmRep}
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 Rep))
    {c T : BitVec 64} {key ks cb : List (BitVec 8)} {cap : BitVec 32} {G : SepProp}
    (hks : KeyOk impl key ks) (hlks : ks.length = 244) (hlcb : cb.length = 448)
    (hcs : CapSound cpu cap) (hcfg : CfgCpu cpu ⟨impl, cap.getLsbD 5⟩)
    {sb : State} {r1 r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v1 v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hrun : sb.status = .Running) (hal : T &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (h19 : r1 19#5 = c) (h20 : r1 20#5 = c + 704#64)
    (hk : ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r1 k = r k)
    (kv1 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v1 k).truncate 64 = (v k).truncate 64)
    (hrc : UserSpace.Range (c + 248#64) 448) (hrks : UserSpace.Range (c + 704#64) 244)
    (hrcap : UserSpace.Range (pl.ρ "OPENSSL_armcap_P") 4)
    (hrs : UserSpace.Range (T - 4144#64) 4144) (hro : Bnd (roData pl))
    (hm : m ⊨ ((c + 248#64) ↦ₛ cb) ∗ ((c + 704#64) ↦ₛ ks) ∗ capRes pl cap ∗
      memRegion (T - 4144#64) 4144 ∗ roData pl ∗ G)
    (hcont : ∀ (sb2 : State) (r2 : BitVec 5 → BitVec 64) (ps2 : PState) (m4 : Memory)
        (v2 : BitVec 5 → BitVec 128) (cb' : List (BitVec 8)),
      sb2.status = .Running → r2 19#5 = c → (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r2 k = r k) →
      r2 29#5 = r1 29#5 →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (v k).truncate 64) →
      (P pl ex).CodeLoaded m4 → cb'.length = 448 →
      Rep ⟨impl, cap.getLsbD 5⟩ pl (c + 248#64) (c + 704#64) cb' (GcmAbs.keyed key) →
      (m4 ⊨ ((c + 248#64) ↦ₛ cb') ∗ ((c + 704#64) ↦ₛ ks) ∗ capRes pl cap ∗
        memRegion (T - 4144#64) 4144 ∗ roData pl ∗ G) →
      Reach cpu (P pl ex) (mkS sb2 (pl.base + BitVec.ofNat 64 (F + 4 * (i0 + 5))) r2 T ps2 m4 v2) Q) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 (F + 4 * i0)) r1 T ps m v1) Q := by
  have hP := placeable hE
  have hF4 := hc.f4
  have hFl := hc.fl
  have hfn : opensslDebianAesGcmAllLib.fnAddr pl blk = pl.base + BitVec.ofNat 64 oblk :=
    fnAddr_of hc.sym
  -- the GOT load of the block function
  refine got_fn hE hc.sl (off := F + 4 * i0) (o := oblk) (sym := blk) (i := i0) (n := 2#5)
    (w1 := 0x90000002#32) (w2 := 0xf9400042#32) hc.gc hc.gp hc.sym hc.mem hc.w0 hc.w1 rfl
    (by decide) hrun hCL ?_
  rw [show F + 4 * i0 + 8 = F + 4 * (i0 + 2) by omega]
  -- mov x1, x20
  refine stepI hrun hP hCL hc.sl hF4 hFl (i := i0 + 2) hc.w2 rfl hc.nr2
    (ins := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) rfl ?_
  rw [ex_mov 1#5 20#5 (by decide) (by decide), pcI]
  -- add x0, x19, #0xf8
  refine stepI hrun hP hCL hc.sl hF4 hFl (i := i0 + 3) hc.w3 (by omega) hc.nr3
    (ins := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0xf8#12 false) rfl ?_
  rw [ex_add_imm 0#5 19#5 (by decide) (by decide), pcI]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h19, h20,
    show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl]
  -- bl CRYPTO_gcm128_init
  refine bl_fn hP hc.sl (off := F + 4 * (i0 + 4)) (o := 58912) (i := i0 + 4)
    (sym := "CRYPTO_gcm128_init") hc.bl (by decide +kernel) hc.w4 rfl hrun hCL ?_
  refine call_ginit hE hinit (c := c) (impl := impl) (cb := cb) (key := key) (ks := ks) (cap := cap)
    hks hlks hlcb hcs hcfg (fnAddr_of (by decide +kernel)).symm (by simp) (by simp) ?_ hrun hal hCL
    hrc hrks hrcap hrs hro hm ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, hfn, hblk]
    rw [← hblk, hfn]
  intro sf2 cb' hRet hl hrep hpost
  have hCL4 := hRet.code
  have run2 : sf2.status = .Running := hRet.running
  rw [← mkS_self sf2, hRet.pc, hRet.sp]
  simp only [upd_apply, if_true]
  rw [show F + 4 * (i0 + 4) + 4 = F + 4 * (i0 + 5) by omega]
  generalize hm7 : sf2.mem = m4 at hpost hCL4 ⊢
  generalize hr2 : sf2.regs.regs = r2
  have k2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r2 k = r1 k := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [← hr2, hRet.kept k h1 h2]
    simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 2#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide))]
  generalize hv2 : sf2.vregs.regs = v2
  generalize hps2 : sf2.pstate = ps2
  have kv2 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (v k).truncate 64 :=
    fun k h1 h2 => by rw [← hv2, hRet.vkept k h1 h2]; exact kv1 k h1 h2
  exact hcont sf2 r2 ps2 m4 v2 cb' run2 (by rw [k2 _ (by decide) (by decide), h19])
    (fun k h1 h2 => by rw [k2 k (by omega) (by omega)]; exact hk k h1 h2)
    (k2 _ (by decide) (by decide)) kv2 hCL4 hl hrep hpost

end AesGcmAllProvInit

end
end

section
section
/-! # The end of both `initkey` functions

From the instruction `orr w1, w1, #4` (word 24) to the `ret` (word 34): set `key_set`, restore the
frame, clear the scratch registers, return; and the three instructions that precede it
(a store of the CTR function, a load of the parameter byte, `mov w0, #1`) in either order. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

variable {cpu : V2.Cpu}

theorem frameAt_region (T : BitVec 64) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) (hN : N < 2 ^ 64) :
    stackFrameAt T N = memRegion (T - BitVec.ofNat 64 N) N := by
  rw [frame_eq _ N h8 h0]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    have := bytes_entails_memRegion (T - BitVec.ofNat 64 N) bs h hb
    rwa [hl] at this
  · intro hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes _ N hN h hh
    exact ⟨bs, hb⟩

def FW : List (BitVec 32) :=
  [0x321e0021#32, 0x39015261#32, 0xa94153f3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32,
   0xd2800002#32, 0xd2800003#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32]

/-- The facts about words 24 to 34 of the function at `F` with words `W`. -/
structure Fin (F : Nat) (W : List (BitVec 32)) : Prop where
  sl : Slice F W
  f4 : F % 4 = 0
  fl : F + 4 * W.length ≤ 79792
  w : ∀ i < 11, W[24 + i]? = FW[i]?
  nr : ∀ i ∈ [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], T.relocAt? (F + 4 * i) = none

theorem finB : Fin 0xfa50 WB :=
  ⟨slB, by decide, by decide, by unfold WB FW; decide +kernel, by decide +kernel⟩

theorem Fin.wget {F : Nat} {W : List (BitVec 32)} (hf : Fin F W) {i : Nat} {w : BitVec 32}
    (hi : i < 11) (h : FW[i]? = some w) {j : Nat} (hj : j = 24 + i) : W[j]? = some w := by
  rw [hj, hf.w i hi]; exact h

theorem Fin.nr' {F : Nat} {W : List (BitVec 32)} (hf : Fin F W) {i : Nat}
    (hi : i ∈ [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]) {off : Nat} (h : off = F + 4 * i) :
    T.relocAt? off = none := by
  rw [h]; exact hf.nr i hi

set_option maxHeartbeats 8000000 in
theorem fin_tail {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {F : Nat} {W : List (BitVec 32)} (hf : Fin F W) {Rep : GcmRep} {req : V2.Cpu → Prop}
    {pm cb' ks' tl key : List (BitVec 8)} {a c kp : BitVec 64} {ro : Bool} {cap : BitVec 32}
    {cfg : GcmCfg} {R : SepProp} {r r2 : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {v v2 : BitVec 5 → BitVec 128} {s0 sb : State} {ps2 : PState} {m : Memory} {eb : List (BitVec 8)}
    (run : sb.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (hal' : (sp - 32#64) &&& 0b1111#64 = 0#64) (hpm : pm.length = 88)
    (ltl : tl.length = 12) (lcb' : cb'.length = 448) (lks : ks'.length = 244)
    (hcfg : CfgCpu cpu cfg) (hrep : Rep cfg pl (c + 248#64) (c + 704#64) cb' (GcmAbs.keyed key))
    (hK : KeyOk cfg.impl key ks')
    (hC : CtrFnOk cpu pl cfg.impl a ∨ (cfg.impl = .c ∧ a = 0#64))
    (hrr : s0.regs.regs = r) (hsp : s0.sp = sp) (hvv : s0.vregs.regs = v)
    (hx0 : s0.readReg64 .x0 = c) (hx1 : s0.readReg64 .x1 = kp)
    (h0 : r2 0#5 = 1#64) (h1 : r2 1#5 = (pm.getD 84 0).zeroExtend 64) (h19 : r2 19#5 = c)
    (kept : ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r2 k = r k)
    (kv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (v k).truncate 64)
    (hm : m ⊨ (c ↦ₛ pm) ∗ ((c + 248#64) ↦ₛ cb') ∗ ((c + 696#64) ↦ₛ unpack64 a) ∗
      ((c + 704#64) ↦ₛ ks') ∗ ((c + 948#64) ↦ₛ tl) ∗
      (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ r 20#5)) ∗
      memRegion (sp - 32#64 - 4144#64) 4144 ∗ capRes pl cap ∗ bytesIn ro kp key ∗ roData pl ∗ R) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 (F + 96)) r2 (sp - 32#64) ps2 m v2)
      (Done pl (provInitkeySpec req 4176 (provRepOf Rep) cpu pl) (pm, eb, ro, key, cap) R s0) := by
  have hP := placeable hE
  have hF4 := hf.f4
  have hFl := hf.fl
  have a8 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a16 : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
  have a24 : sp - 16#64 + 8#64 = sp - 8#64 := by bv_omega
  generalize hMR : memRegion (sp - 32#64 - 4144#64) 4144 = MR at hm
  generalize hCAP : capRes pl cap = CAP at hm
  generalize hKEY : bytesIn ro kp key = KEY at hm
  generalize hD : roData pl = D at hm
  have hR := readable_of_rw hm
  have c84 : m.canRead (c + 0x54#64) 1 = true := by
    have := canRead_slice hR 84 1 (by omega)
    simpa using this
  have v84 : m.read8 (c + 0x54#64) = pm.getD 84 0 := by
    have := read8_of hR 84 (by omega)
    rw [show (0x54#64 : BitVec 64) = BitVec.ofNat 64 84 from rfl, this,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hw := sat_bytes_write hm 84 (by omega) (pm.getD 84 0 ||| 4#8)
  rw [show c + BitVec.ofNat 64 84 = c + 0x54#64 from rfl] at hw
  have cw : m.canWrite (c + 0x54#64) 1 = true := by
    refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hm (84 + i) (by omega)
    rw [show c + 0x54#64 + BitVec.ofNat 64 i = c + BitVec.ofNat 64 (84 + i) by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
    exact this.2.1
  have ev : ((((((pm.getD 84 0).zeroExtend 64).truncate 32 |||
      (0x400000004#64 : BitVec 64).truncate 32).zeroExtend 64).truncate 8 : BitVec 8)) =
      pm.getD 84 0 ||| 4#8 := by
    generalize pm.getD 84 0 = b
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have e4 : (0x400000004#64 : BitVec 64).truncate 32 = 4#32 := by decide
    rw [e4]
    interval_cases i <;> simp
  -- orr w1, w1, #4
  refine stepI run hP hCL hf.sl hF4 hFl (i := 24) (hf.wget (i := 0) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 24) (by simp) (by omega))
    (ins := .logicalImm .W32 .ORR (.gpr 1#5) (.gpr 1#5) 0x400000004#64) rfl ?_
  rw [ex_orr32_imm 1#5 1#5 (by decide) (by decide), pcI]
  -- strb w1, [x19, #0x54]
  refine stepCI run hP hCL hf.sl hF4 hFl (i := 25) (hf.wget (i := 1) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 25) (by simp) (by omega))
    (ins := .str .B8 (.gpr 1#5) (.Offset (.gpr 19#5) 0x54#64)) rfl ?_
  rw [ex_strb_off 1#5 19#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, h19]; exact cw), pcI]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h19, h1, ev]
  intro hCL6
  rw [mkS_mem] at hCL6
  generalize m.write8 (c + 0x54#64) (pm.getD 84 0 ||| 4#8) = m6 at hw hCL6 ⊢
  generalize hpm' : pm.set 84 (pm.getD 84 0 ||| 4#8) = pm' at hw
  generalize hQ : (((c + 248#64) ↦ₛ cb') ∗ ((c + 696#64) ↦ₛ unpack64 a) ∗ ((c + 704#64) ↦ₛ ks') ∗
      ((c + 948#64) ↦ₛ tl) ∗ MR ∗ CAP ∗ KEY ∗ D ∗ R) = Q
  have hm13 : m6 ⊨ ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
      ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ (c ↦ₛ pm') ∗ Q := by
    rw [← hQ]; exact Satisfies.of_eq hw (by ac_rfl)
  clear hw
  have g0 := sat64_read (show m6 ⊨ ((sp - 16#64) ↦₆₄ r 19#5) ∗ (((sp - 32#64) ↦₆₄ r 29#5) ∗
    ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ (c ↦ₛ pm') ∗ Q) from
      Satisfies.of_eq hm13 (by ac_rfl))
  have g1 := sat64_read (show m6 ⊨ ((sp - 8#64) ↦₆₄ r 20#5) ∗ (((sp - 32#64) ↦₆₄ r 29#5) ∗
    ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗ (c ↦ₛ pm') ∗ Q) from
      Satisfies.of_eq hm13 (by ac_rfl))
  have g2 := sat64_read (show m6 ⊨ ((sp - 32#64) ↦₆₄ r 29#5) ∗ (((sp - 24#64) ↦₆₄ r 30#5) ∗
    ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ (c ↦ₛ pm') ∗ Q) from hm13)
  have g3 := sat64_read (show m6 ⊨ ((sp - 24#64) ↦₆₄ r 30#5) ∗ (((sp - 32#64) ↦₆₄ r 29#5) ∗
    ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ (c ↦ₛ pm') ∗ Q) from
      Satisfies.of_eq hm13 (by ac_rfl))
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 26) (off := F + 96 + 4 + 4) (hf.wget (i := 2) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 26) (by simp) (by omega))
    (ins := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl ?_
  rw [ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact g0.2.1)
    (by rw [a16, a24]; exact g1.2.1), pcI, a16, a24, g0.1, g1.1]
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 27) (hf.wget (i := 3) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 27) (by simp) (by omega))
    (ins := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)) rfl ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' g2.2.1 (by rw [a8]; exact g3.2.1),
    pcI, a8, g2.1, g3.1, show sp - 32#64 + 32#64 = sp by bv_omega]
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 28) (hf.wget (i := 4) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 28) (by simp) (by omega)) (ins := .hint 0x1d#7) rfl ?_
  rw [ex_hint, pcI]
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 29) (hf.wget (i := 5) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 29) (by simp) (by omega))
    (ins := .moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) rfl ?_
  rw [ex_movz64 1#5 (by decide), pcI]
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 30) (hf.wget (i := 6) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 30) (by simp) (by omega))
    (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) rfl ?_
  rw [ex_movz64 2#5 (by decide), pcI]
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 31) (hf.wget (i := 7) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 31) (by simp) (by omega))
    (ins := .moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) rfl ?_
  rw [ex_movz64 3#5 (by decide), pcI]
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 32) (hf.wget (i := 8) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 32) (by simp) (by omega))
    (ins := .moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) rfl ?_
  rw [ex_movz64 16#5 (by decide), pcI]
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 33) (hf.wget (i := 9) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 33) (by simp) (by omega))
    (ins := .moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) rfl ?_
  rw [ex_movz64 17#5 (by decide), pcI]
  refine stepI run hP hCL6 hf.sl hF4 hFl (i := 34) (hf.wget (i := 10) (by decide) rfl rfl)
    (by omega) (hf.nr' (i := 34) (by simp) (by omega)) (ins := .ret (.gpr 30#5)) rfl ?_
  rw [ex_ret]
  refine Reach.done (done_of_mkS run ?_ hsp.symm ?_ ?_ ?_)
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [hrr]
  · intro k hk1 hk2
    have ne : ∀ j : BitVec 5, j.toNat < 19 → k ≠ j := fun j hj e => by subst e; omega
    have n30 : k ≠ 30#5 := fun e => by subst e; simp at hk2
    show _ = s0.regs.regs k
    rw [hrr]
    simp only [upd_apply, if_neg (ne 17#5 (by decide)), if_neg (ne 16#5 (by decide)),
      if_neg (ne 3#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)),
      if_neg (ne 0#5 (by decide)), if_neg n30]
    by_cases c29 : k = 29#5
    · simp [c29]
    by_cases c20 : k = 20#5
    · simp [c20]
    by_cases c19 : k = 19#5
    · simp [c19]
    simp only [if_neg c29, if_neg c20, if_neg c19]
    have h21 : 21 ≤ k.toNat := by
      have a1 : k.toNat ≠ 19 := fun e => c19 (BitVec.eq_of_toNat_eq e)
      have a2 : k.toNat ≠ 20 := fun e => c20 (BitVec.eq_of_toNat_eq e)
      omega
    have h29 : k.toNat < 29 := by
      have : k.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
      omega
    exact kept k h21 h29
  · intro k hk1 hk2
    rw [hvv]
    exact kv k hk1 hk2
  · dsimp only [provInitkeySpec]
    rw [region_frame s0 4176 rfl (by omega) (by omega), hsp, hx0, hx1]
    rw [show setKeySet pm = pm' by rw [← hpm']; rfl, hCAP, hKEY, hD, sepConj_assoc, sat_pure_sep]
    refine ⟨?_, ?_⟩
    · simp [mkS, State.readReg32, State.readReg64, RegFile.read, upd, h0]
    have hfin : m6 ⊨ provEng (provRepOf Rep) cpu pl c (GcmAbs.keyed key) ∗
        ((c ↦ₛ pm') ∗ KEY ∗ CAP ∗ stackFrameAt sp 4176 ∗ D ∗ R) := by
      refine eng_close (Rep := Rep) (cb := cb') (a := a) (ks := ks') (tl := tl) hcfg lcb' lks ltl
        hrep hK hC ?_
      rw [frame_split sp 32 4144 4176 rfl rfl (by omega) rfl (by omega), frame32,
        show BitVec.ofNat 64 32 = 32#64 from rfl,
        frameAt_region (sp - 32#64) 4144 rfl (by omega) (by omega),
        show BitVec.ofNat 64 4144 = 4144#64 from rfl, hMR]
      have : m6 ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
          ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗
            ((sp - 8#64) ↦₆₄ v3)) ∗
          (((c + 248#64) ↦ₛ cb') ∗ ((c + 696#64) ↦ₛ unpack64 a) ∗ ((c + 704#64) ↦ₛ ks') ∗
            ((c + 948#64) ↦ₛ tl) ∗ MR ∗ (c ↦ₛ pm') ∗ KEY ∗ CAP ∗ D ∗ R) := by
        simp only [sepExists_sepConj, sat_sepExists]
        refine ⟨r 29#5, r 30#5, r 19#5, r 20#5, ?_⟩
        rw [← hQ] at hm13
        exact Satisfies.of_eq hm13 (by ac_rfl)
      exact Satisfies.of_eq this (by ac_rfl)
    exact Satisfies.of_eq hfin (by ac_rfl)

end AesGcmAllProvInit

end
end

section
section
/-! # Words 21 to 23 of both `initkey` functions

The store of the CTR function (`str x2, [x19, #0x2b8]`), the load of the parameter byte
(`ldrb w1, [x19, #0x54]`) and `mov w0, #1`, in the order of `armv8_aes_gcm_initkey` (store, load,
move) and of `aes_gcm_initkey` (load, move, store). Both end at word 24. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)

variable {cpu : V2.Cpu}

/-- The facts about words 21 to 23. -/
structure Fr (F : Nat) (W : List (BitVec 32)) (a b c : BitVec 32) : Prop where
  sl : Slice F W
  f4 : F % 4 = 0
  fl : F + 4 * W.length ≤ 79792
  w21 : W[21]? = some a
  w22 : W[22]? = some b
  w23 : W[23]? = some c
  n21 : T.relocAt? (F + 4 * 21) = none
  n22 : T.relocAt? (F + 4 * 22) = none
  n23 : T.relocAt? (F + 4 * 23) = none

theorem frB : Fr 0xfa50 WB 0x39415261#32 0x52800020#32 0xf9015e62#32 :=
  ⟨slB, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The store of the CTR function at `c + 696`. -/
theorem step_str {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (sl : Slice F W)
    (hF4 : F % 4 = 0) (hFl : F + 4 * W.length ≤ 79792) {i : Nat}
    (hw : W[i]? = some 0xf9015e62#32) {off : Nat} (hoff : off = F + 4 * i)
    (hr : T.relocAt? off = none)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c a : BitVec 64} {mid : List (BitVec 8)}
    {G : SepProp} (hrun : sb.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (lmid : mid.length = 8) (h19 : r 19#5 = c) (h2 : r 2#5 = a)
    (hm : m ⊨ ((c + 696#64) ↦ₛ mid) ∗ G)
    (hcont : ∀ m' : Memory, (P pl ex).CodeLoaded m' → (m' ⊨ ((c + 696#64) ↦ₛ unpack64 a) ∗ G) →
      Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 (off + 4)) r sp ps m' v) Q) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hs := sat_write64' hm 0 (by omega) a
  have es : splice mid 0 (unpack64 a) = unpack64 a := by
    unfold splice; simp [lmid]
  rw [es, show c + 696#64 + BitVec.ofNat 64 0 = c + 0x2b8#64 by simp] at hs
  refine stepCI hrun hP hCL sl hF4 hFl hw hoff hr
    (ins := .str .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0x2b8#64)) rfl ?_
  rw [ex_str64_gpr 2#5 19#5 (by decide) (by decide) _ (by rw [h19]; exact hs.1), pcI, h19, h2]
  intro hCL1
  rw [mkS_mem] at hCL1
  exact hcont _ hCL1 hs.2

/-- The load of the parameter byte `key_set` at `c + 84`. -/
theorem step_ldrb {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (sl : Slice F W)
    (hF4 : F % 4 = 0) (hFl : F + 4 * W.length ≤ 79792) {i : Nat}
    (hw : W[i]? = some 0x39415261#32) {off : Nat} (hoff : off = F + 4 * i)
    (hr : T.relocAt? off = none)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c : BitVec 64} {pm : List (BitVec 8)}
    {G : SepProp} (hrun : sb.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (hpm : pm.length = 88) (h19 : r 19#5 = c) (hm : m ⊨ (c ↦ₛ pm) ∗ G)
    (hcont : Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 (off + 4))
      (upd r 1#5 ((pm.getD 84 0).zeroExtend 64)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hR := readable_of_rw hm
  have c84 : m.canRead (c + 0x54#64) 1 = true := by
    have := canRead_slice hR 84 1 (by omega)
    simpa using this
  have v84 : m.read8 (c + 0x54#64) = pm.getD 84 0 := by
    have := read8_of hR 84 (by omega)
    rw [show (0x54#64 : BitVec 64) = BitVec.ofNat 64 84 from rfl, this,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine stepI hrun hP hCL sl hF4 hFl hw hoff hr
    (ins := .ldr .W32 .B8 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x54#64)) rfl ?_
  rw [ex_ldrb 1#5 19#5 (by decide) (by decide) _ (by rw [h19]; exact c84), pcI, h19, v84]
  exact hcont

theorem front_b {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {F : Nat} {W : List (BitVec 32)} (hf : Fr F W 0x39415261#32 0x52800020#32 0xf9015e62#32)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c a : BitVec 64} {pm mid : List (BitVec 8)}
    {G : SepProp} (hrun : sb.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (hpm : pm.length = 88) (lmid : mid.length = 8) (h19 : r 19#5 = c) (h2 : r 2#5 = a)
    (hm : m ⊨ (c ↦ₛ pm) ∗ ((c + 696#64) ↦ₛ mid) ∗ G)
    (hcont : ∀ m' : Memory, (P pl ex).CodeLoaded m' →
      (m' ⊨ (c ↦ₛ pm) ∗ ((c + 696#64) ↦ₛ unpack64 a) ∗ G) →
      Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 (F + 96))
        (upd (upd r 1#5 ((pm.getD 84 0).zeroExtend 64)) 0#5 ((1#16).zeroExtend 64)) sp ps m' v) Q) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 (F + 84)) r sp ps m v) Q := by
  have hP := placeable hE
  refine step_ldrb hP hf.sl hf.f4 hf.fl (i := 21) hf.w21 (by omega) hf.n21 hrun hCL hpm h19
    (G := ((c + 696#64) ↦ₛ mid) ∗ G) hm ?_
  refine stepI hrun hP hCL hf.sl hf.f4 hf.fl (i := 22) hf.w22 (by omega) hf.n22
    (ins := .moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) rfl ?_
  rw [ex_movz32' 0#5 (by decide), pcI]
  refine step_str hP hf.sl hf.f4 hf.fl (i := 23) hf.w23 (by omega) hf.n23 hrun hCL lmid
    (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact h19)
    (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact h2)
    (G := (c ↦ₛ pm) ∗ G) (Satisfies.of_eq hm (by ac_rfl)) ?_
  intro m1 hCL1 hm1
  rw [show F + 84 + 4 + 4 + 4 = F + 96 by omega]
  exact hcont m1 hCL1 (Satisfies.of_eq hm1 (by ac_rfl))

end AesGcmAllProvInit

end
end

section
section
/-! # The entry of both `initkey` functions

From the contract's precondition (with `UserSpace.within`) to the state after the prologue
(`pro`): the ranges, the split of the engine bytes and of the stack frame, and the data `Bd` a body
(the code from word 12 on) works from. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem reach_entry' {cpu : V2.Cpu} {p : Program} {s0 : State} {Q : State → Prop} {a : BitVec 64}
    (h : s0.pc = a)
    (hr : Reach cpu p (mkS s0 a s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q) :
    Reach cpu p s0 Q := by
  subst h; exact hr

theorem within_rest {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    m ⊨ UserSpace.within B ∗ (UserSpace.within A ∗ R) :=
  Satisfies.of_eq (within_split' h) (by ac_rfl)

/-- The `Range`s of what `initkey` owns, from the `within` of its precondition. -/
theorem ik_rng {X : SepProp} {m : Memory} {c kp : BitVec 64} {pm eb key : List (BitVec 8)}
    {ro : Bool} {pl : Placement} {cap : BitVec 32} {s : State} {R : SepProp}
    (h : m ⊨ UserSpace.within (X ∗ (c ↦ₛ pm) ∗ ((c + 248#64) ↦ₛ eb) ∗ bytesIn ro kp key ∗
      capRes pl cap ∗ stackFrame s 4176 ∗ roData pl) ∗ R) :
    (0 < eb.length → UserSpace.Range (c + 248#64) eb.length) ∧
      (0 < key.length → UserSpace.Range kp key.length) ∧
      UserSpace.Range (s.sp - BitVec.ofNat 64 4176) 4176 ∧
      UserSpace.Range (pl.ρ "OPENSSL_armcap_P") 4 ∧ Bnd (roData pl) := by
  have h1 := within_rest h
  have h2 := within_rest h1
  have h3 := within_rest h2
  have h4 := within_rest h3
  have h5 := within_rest h4
  have h6 := within_rest h5
  refine ⟨fun hn => rng_bytes (within_split' h2) hn, fun hn => rng_bytesIn (within_split' h3) hn,
    rng_stack (within_split' h5) (by omega), ?_, bnd_roData h6⟩
  have := rng_bytesIn (ro := true) (a := pl.ρ "OPENSSL_armcap_P") (bs := leBytes 4 cap)
    (within_split' h4) (by rw [leBytes_length]; omega)
  rwa [leBytes_length] at this

/-- The memory of the context and frame that the key calls leave alone. -/
def Gtail (sp : BitVec 64) (r : BitVec 5 → BitVec 64) (c : BitVec 64) (pm mid tl : List (BitVec 8))
    (R : SepProp) : SepProp :=
  ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
    ((sp - 8#64) ↦₆₄ r 20#5) ∗ (c ↦ₛ pm) ∗ ((c + 696#64) ↦ₛ mid) ∗ ((c + 948#64) ↦ₛ tl) ∗ R

/-- Everything a body (the code from word 12) works from. -/
structure Bd (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State))
    (req : V2.Cpu → Prop) where
  pm : List (BitVec 8)
  eb : List (BitVec 8)
  ro : Bool
  key : List (BitVec 8)
  cap : BitVec 32
  R : SepProp
  s0 : State
  r : BitVec 5 → BitVec 64
  r1 : BitVec 5 → BitVec 64
  sp : BitVec 64
  ps : PState
  v : BitVec 5 → BitVec 128
  m1 : Memory
  c : BitVec 64
  kp : BitVec 64
  ks : List (BitVec 8)
  cb : List (BitVec 8)
  mid : List (BitVec 8)
  tl : List (BitVec 8)
  hrun : s0.status = .Running
  hal : sp &&& 0b1111#64 = 0#64
  hrr : s0.regs.regs = r
  hsp : s0.sp = sp
  hvv : s0.vregs.regs = v
  hx0 : s0.readReg64 .x0 = c
  hx1 : s0.readReg64 .x1 = kp
  hc : r 0#5 = c
  hk : r 1#5 = kp
  h2 : (r 2#5).toNat = key.length
  r1_3 : r1 3#5 = cap.zeroExtend 64
  r1_0 : r1 0#5 = kp
  r1_1 : r1 1#5 = ((r 2#5).truncate 32 <<< 3).zeroExtend 64
  r1_2 : r1 2#5 = c + 704#64
  r1_19 : r1 19#5 = c
  r1_20 : r1 20#5 = c + 704#64
  r1_29 : r1 29#5 = sp - 32#64
  r1_30 : r1 30#5 = r 30#5
  kept : ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r1 k = r k
  hCL : (P pl ex).CodeLoaded m1
  lpm : pm.length = 88
  lcb : cb.length = 448
  lmid : mid.length = 8
  lks : ks.length = 244
  ltl : tl.length = 12
  hkl : KeyLenOk key.length
  hkp0 : kp ≠ 0#64
  hc0 : c + 704#64 ≠ 0#64
  hcs : CapSound cpu cap
  hreq : req cpu
  hrk : UserSpace.Range kp key.length
  hrc : UserSpace.Range (c + 248#64) 448
  hrks : UserSpace.Range (c + 704#64) 244
  hrcap : UserSpace.Range (pl.ρ "OPENSSL_armcap_P") 4
  hr16 : UserSpace.Range (sp - 32#64 - 16#64) 16
  hrs : UserSpace.Range (sp - 32#64 - 4144#64) 4144
  hro : Bnd (roData pl)
  hm : m1 ⊨ bytesIn ro kp key ∗ ((c + 704#64) ↦ₛ ks) ∗ ((c + 248#64) ↦ₛ cb) ∗ capRes pl cap ∗
    memRegion (sp - 32#64 - 4144#64) 4144 ∗ roData pl ∗ Gtail sp r c pm mid tl R

set_option maxHeartbeats 8000000 in
theorem ik_main {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {F : Nat} {W : List (BitVec 32)} (hp : Pro F W) {req : V2.Cpu → Prop}
    {Rep : GcmRep}
    (body : ∀ b : Bd cpu pl ex req,
      Reach cpu (P pl ex) (mkS b.s0 (pl.base + BitVec.ofNat 64 (F + 48)) b.r1 (b.sp - 32#64) b.ps
        b.m1 b.v)
        (Done pl (provInitkeySpec req 4176 (provRepOf Rep) cpu pl)
          (b.pm, b.eb, b.ro, b.key, b.cap) b.R b.s0))
    (x : List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 32) (R : SepProp)
    (s0 : State) (hpc : s0.pc = pl.base + BitVec.ofNat 64 F) (hrun : s0.status = .Running)
    (hpreW : s0.mem ⊨ UserSpace.within ((provInitkeySpec req 4176 (provRepOf Rep) cpu pl).pre x s0 ∗
      roData pl) ∗ R)
    (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach cpu (P pl ex) s0 (Done pl (provInitkeySpec req 4176 (provRepOf Rep) cpu pl) x R s0) := by
  obtain ⟨pm, eb, ro, key, cap⟩ := x
  have hP := placeable hE
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  simp only [provInitkeySpec, e0, e1, e2, sepConj_assoc] at hpreW
  obtain ⟨rE, rK, rS, rC, hro⟩ := ik_rng hpreW
  have hpre := unwithin hpreW
  clear hpreW
  simp only [sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨lpm, leb, hkl, h2, hkp, hc0, hcs, hreq⟩, hm0⟩ := hpre
  refine reach_entry' hpc ?_
  generalize hr : s0.regs.regs = r at *
  generalize hsp : s0.sp = sp at *
  generalize hvv : s0.vregs.regs = v
  generalize hps : s0.pstate = ps
  generalize hmm : s0.mem = m at hm0 hCL ⊢
  obtain ⟨c, hc⟩ : ∃ c, r 0#5 = c := ⟨_, rfl⟩
  obtain ⟨kp, hk⟩ : ∃ kp, r 1#5 = kp := ⟨_, rfl⟩
  rw [hc, hk] at hm0
  rw [hk] at rK
  rw [hc] at rE
  rw [hc] at hc0
  rw [hk] at hkp
  have hkl0 : 0 < key.length := by unfold KeyLenOk at hkl; omega
  have hrk := rK hkl0
  have hrE := rE (by omega)
  rw [leb] at hrE
  have hrc : UserSpace.Range (c + 248#64) 448 := Range_mono hrE (by omega)
  have hrks : UserSpace.Range (c + 704#64) 244 := by
    have := Range_add_ofNat hrE (o := 456) (k := 244) (by omega)
    rwa [add_ofNat_eq c 248 456 704 rfl |> fun h => show c + 248#64 + BitVec.ofNat 64 456 =
      c + 704#64 from h] at this
  have hr16 : UserSpace.Range (sp - 32#64 - 16#64) 16 := by
    have := Range_add_ofNat rS (o := 4128) (k := 16) (by omega)
    have e : sp - BitVec.ofNat 64 4176 + BitVec.ofNat 64 4128 = sp - 32#64 - 16#64 := by bv_omega
    rwa [e] at this
  have hrs : UserSpace.Range (sp - 32#64 - 4144#64) 4144 := by
    have e : sp - BitVec.ofNat 64 4176 = sp - 32#64 - 4144#64 := by bv_omega
    rw [e] at rS
    exact Range_mono rS (by omega)
  have hal' : (sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub sp 32 rfl (by decide) hal
  -- the engine and the frame
  rw [eng_split c eb leb, region_frame s0 4176 rfl (by omega) (by omega), hsp,
    frame_split sp 32 4144 4176 rfl rfl (by omega) rfl (by omega), frame32,
    show BitVec.ofNat 64 32 = 32#64 from rfl,
    frameAt_region (sp - 32#64) 4144 rfl (by omega) (by omega),
    show BitVec.ofNat 64 4144 = 4144#64 from rfl] at hm0
  have lcb : (eb.take 448).length = 448 := by simp [leb]
  have lmid : ((eb.drop 448).take 8).length = 8 := by simp [leb]
  have lks : ((eb.drop 456).take 244).length = 244 := by simp [leb]
  have ltl : (eb.drop 700).length = 12 := by simp [leb]
  generalize eb.take 448 = cb at *
  generalize (eb.drop 448).take 8 = mid at *
  generalize (eb.drop 456).take 244 = ks at *
  generalize eb.drop 700 = tl at *
  have hm1 : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗
        ((sp - 8#64) ↦₆₄ v3)) ∗
      ((c ↦ₛ pm) ∗ ((c + 248#64) ↦ₛ cb) ∗ ((c + 696#64) ↦ₛ mid) ∗ ((c + 704#64) ↦ₛ ks) ∗
        ((c + 948#64) ↦ₛ tl) ∗ bytesIn ro kp key ∗ capRes pl cap ∗
        memRegion (sp - 32#64 - 4144#64) 4144 ∗ roData pl ∗ R) :=
    Satisfies.of_eq hm0 (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm1
  obtain ⟨o0, o1, o2, o3, hm2⟩ := hm1
  refine pro hE hp (hrun := hrun) (hCL := hCL) (hal := hal) (cap := cap)
    (G := (c ↦ₛ pm) ∗ ((c + 248#64) ↦ₛ cb) ∗ ((c + 696#64) ↦ₛ mid) ∗ ((c + 704#64) ↦ₛ ks) ∗
        ((c + 948#64) ↦ₛ tl) ∗ bytesIn ro kp key ∗ memRegion (sp - 32#64 - 4144#64) 4144 ∗
        roData pl ∗ R) (o0 := o0) (o1 := o1) (o2 := o2) (o3 := o3)
    (Satisfies.of_eq hm2 (by ac_rfl)) ?_
  intro r1 m1 h3 h0 h1 h2' h19 h20 h29 h30 hkept hCL1 hm3
  refine body ⟨pm, eb, ro, key, cap, R, s0, r, r1, sp, ps, v, m1, c, kp, ks, cb, mid, tl,
    hrun, hal, hr, hsp, hvv, ?_, ?_, hc, hk, h2, h3, ?_, h1, ?_, ?_, ?_, h29, h30, hkept, hCL1,
    lpm, lcb, lmid, lks, ltl, hkl, hkp, hc0, hcs, hreq, hrk, hrc, hrks, rC, hr16, hrs, hro, ?_⟩
  · rw [e0]; exact hc
  · rw [e1]; exact hk
  · rw [h0, hk]
  · rw [h2', hc]
  · rw [h19, hc]
  · rw [h20, hc]
  · exact Satisfies.of_eq hm3 (by simp only [Gtail]; ac_rfl)

end AesGcmAllProvInit

end
end

section
section
/-! # The key schedule call and the `CRYPTO_gcm128_init` call

From the `bl` of the key-schedule function (`aes_v8_set_encrypt_key` or `AES_set_encrypt_key`) to the
state after `CRYPTO_gcm128_init` returns, from the data `Bd` of the entry. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

variable {cpu : V2.Cpu}

theorem cfg_v8 {cap : BitVec 32} (hq : ReqAes cpu) (hcs : CapSound cpu cap) :
    CfgCpu cpu ⟨.v8, cap.getLsbD 5⟩ :=
  ⟨hq.1, fun _ => hq.2, fun h => hcs.2.2.1 h⟩

theorem cfg_c {cap : BitVec 32} (hq : BaseCpu cpu) (hcs : CapSound cpu cap) :
    CfgCpu cpu ⟨.c, cap.getLsbD 5⟩ :=
  ⟨hq, fun h => by simp at h, fun h => hcs.2.2.1 h⟩

theorem keyOk_len {impl : AesImpl} {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    ks.length = 244 := by
  cases impl
  · exact h.2.1
  · exact h.2.1

theorem key_le {key : List (BitVec 8)} (h : KeyLenOk key.length) : key.length ≤ 32 := by
  unfold KeyLenOk at h; omega

/-- The continuation of a key call and `CRYPTO_gcm128_init`. -/
def AfterGinit {pl : Placement} {ex : String → Option (State → State)} {req : V2.Cpu → Prop}
    (Rep : GcmRep) (impl : AesImpl) (b : Bd cpu pl ex req) (pc : Nat) (Q : State → Prop) : Prop :=
  ∀ (sb2 : State) (r2 : BitVec 5 → BitVec 64) (ps2 : PState) (m4 : Memory)
      (v2 : BitVec 5 → BitVec 128) (cb' ks' : List (BitVec 8)),
    sb2.status = .Running → r2 19#5 = b.c →
    (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r2 k = b.r k) → r2 29#5 = b.sp - 32#64 →
    (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (b.v k).truncate 64) →
    (P pl ex).CodeLoaded m4 → cb'.length = 448 → ks'.length = 244 → KeyOk impl b.key ks' →
    Rep ⟨impl, b.cap.getLsbD 5⟩ pl (b.c + 248#64) (b.c + 704#64) cb' (GcmAbs.keyed b.key) →
    (m4 ⊨ ((b.c + 248#64) ↦ₛ cb') ∗ ((b.c + 704#64) ↦ₛ ks') ∗ capRes pl b.cap ∗
      memRegion (b.sp - 32#64 - 4144#64) 4144 ∗ roData pl ∗
      (bytesIn b.ro b.kp b.key ∗ Gtail b.sp b.r b.c b.pm b.mid b.tl b.R)) →
    Reach cpu (P pl ex) (mkS sb2 (pl.base + BitVec.ofNat 64 pc) r2 (b.sp - 32#64) ps2 m4 v2) Q

theorem skchain_v8 {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {req : V2.Cpu → Prop} {Rep : GcmRep}
    (hsk : publicOk "aes_v8_set_encrypt_key" (onCpu ReqAes AesGcmDebian.setKeySpec))
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 Rep)) (hrq : ReqAes cpu)
    {F : Nat} {W : List (BitVec 32)} {ik oblk : Nat} (hc : Chain F W (ik + 1) "aes_v8_encrypt" oblk)
    (hbl : blChk (F + 4 * ik) "aes_v8_set_encrypt_key" = true) (hw : W[ik]? = some 0x94000000#32)
    (b : Bd cpu pl ex req) {Q : State → Prop}
    (hcont : AfterGinit Rep .v8 b (F + 4 * (ik + 1 + 5)) Q) :
    Reach cpu (P pl ex) (mkS b.s0 (pl.base + BitVec.ofNat 64 (F + 4 * ik)) b.r1 (b.sp - 32#64) b.ps
      b.m1 b.v) Q := by
  have hP := placeable hE
  have hal' : (b.sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub b.sp 32 rfl (by decide) b.hal
  refine bl_fn hP hc.sl (off := F + 4 * ik) (o := 0) (i := ik) (sym := "aes_v8_set_encrypt_key")
    hbl (by decide +kernel) hw rfl b.hrun b.hCL ?_
  have hm1 : b.m1 ⊨ memRegion (b.sp - 32#64 - 4144#64) 4144 ∗ (bytesIn b.ro b.kp b.key ∗
      ((b.c + 704#64) ↦ₛ b.ks) ∗ ((b.c + 248#64) ↦ₛ b.cb) ∗ capRes pl b.cap ∗ roData pl ∗
      Gtail b.sp b.r b.c b.pm b.mid b.tl b.R) := Satisfies.of_eq b.hm (by ac_rfl)
  have hm2 := sat_sep_mono hm1 (memRegion_split (b.sp - 32#64 - 4144#64) 4128 16 (by norm_num))
  rw [show b.sp - 32#64 - 4144#64 + BitVec.ofNat 64 4128 = b.sp - 32#64 - 16#64 by bv_omega] at hm2
  refine call_sk_v8 hE hsk (kp := b.kp) (c := b.c) (ro := b.ro) (key := b.key) (ks := b.ks)
    hrq (fnAddr_of (by decide +kernel)).symm ?_ ?_ ?_ b.hkp0 b.hc0 b.hkl b.lks b.hrun hal' b.hCL
    b.hrk b.hrks b.hr16 b.hro
    (F := memRegion (b.sp - 32#64 - 4144#64) 4128 ∗ ((b.c + 248#64) ↦ₛ b.cb) ∗ capRes pl b.cap ∗
      Gtail b.sp b.r b.c b.pm b.mid b.tl b.R)
    (Satisfies.of_eq hm2 (by ac_rfl)) ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact b.r1_0
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [b.r1_1]; exact bits_of b.h2 (key_le b.hkl)
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact b.r1_2
  intro sf ks' hRet hK hpost
  have hCL4 := hRet.code
  have run2 : sf.status = .Running := hRet.running
  have hm3 : sf.mem ⊨ (memRegion (b.sp - 32#64 - 4144#64) 4128 ∗
      memRegion (b.sp - 32#64 - 16#64) 16) ∗ (bytesIn b.ro b.kp b.key ∗
      ((b.c + 704#64) ↦ₛ ks') ∗ roData pl ∗ ((b.c + 248#64) ↦ₛ b.cb) ∗ capRes pl b.cap ∗
      Gtail b.sp b.r b.c b.pm b.mid b.tl b.R) := Satisfies.of_eq hpost (by ac_rfl)
  have hm4 := sat_sep_mono hm3 (memRegion_merge (b.sp - 32#64 - 4144#64) (b.sp - 32#64 - 16#64)
    4128 16 (by bv_omega) (by norm_num) (by norm_num))
  rw [← mkS_self sf, hRet.pc, hRet.sp]
  simp only [upd_apply, if_true, BitVec.reduceEq, if_false]
  rw [show F + 4 * ik + 4 = F + 4 * (ik + 1) by omega]
  generalize sf.mem = m4 at hm4 hCL4 ⊢
  generalize hr2 : sf.regs.regs = r2
  have k2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r2 k = b.r1 k := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [← hr2, hRet.kept k h1 h2]
    simp only [upd_apply, if_neg (ne 30#5 (by decide))]
  generalize hv2 : sf.vregs.regs = v2
  generalize hps2 : sf.pstate = ps2
  have kv2 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (b.v k).truncate 64 :=
    fun k h1 h2 => by rw [← hv2, hRet.vkept k h1 h2]
  refine chain1 hE hc (impl := .v8) rfl hinit (c := b.c) (key := b.key) (ks := ks') (cb := b.cb)
    (cap := b.cap) (r := b.r) (v := b.v) (G := bytesIn b.ro b.kp b.key ∗ Gtail b.sp b.r b.c b.pm b.mid b.tl b.R)
    hK (keyOk_len hK) b.lcb b.hcs (cfg_v8 hrq b.hcs) run2 hal' hCL4
    (by rw [k2 _ (by decide) (by decide)]; exact b.r1_19)
    (by rw [k2 _ (by decide) (by decide)]; exact b.r1_20)
    (fun k h1 h2 => by rw [k2 k (by omega) (by omega)]; exact b.kept k h1 h2)
    (fun k h1 h2 => kv2 k h1 h2) b.hrc b.hrks b.hrcap b.hrs b.hro
    (Satisfies.of_eq hm4 (by ac_rfl)) ?_
  intro sb2 r3 ps3 m5 v3 cb' hrun3 h19 hk3 h29 kv3 hCL5 lcb' hrep hm5
  refine hcont sb2 r3 ps3 m5 v3 cb' ks' hrun3 h19 hk3 (by rw [h29, k2 _ (by decide) (by decide)]; exact b.r1_29)
    kv3 hCL5 lcb' (keyOk_len hK) hK hrep hm5

theorem skchain_c {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {req : V2.Cpu → Prop} {Rep : GcmRep}
    (hsk : publicOk "AES_set_encrypt_key" (fun _ _ => setKeyCSpec 0))
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 Rep)) (hq : BaseCpu cpu)
    {F : Nat} {W : List (BitVec 32)} {ik oblk : Nat} (hc : Chain F W (ik + 1) "AES_encrypt" oblk)
    (hbl : blChk (F + 4 * ik) "AES_set_encrypt_key" = true) (hw : W[ik]? = some 0x94000000#32)
    (b : Bd cpu pl ex req) {Q : State → Prop}
    (hcont : AfterGinit Rep .c b (F + 4 * (ik + 1 + 5)) Q) :
    Reach cpu (P pl ex) (mkS b.s0 (pl.base + BitVec.ofNat 64 (F + 4 * ik)) b.r1 (b.sp - 32#64) b.ps
      b.m1 b.v) Q := by
  have hP := placeable hE
  have hal' : (b.sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub b.sp 32 rfl (by decide) b.hal
  refine bl_fn hP hc.sl (off := F + 4 * ik) (o := 68384) (i := ik) (sym := "AES_set_encrypt_key")
    hbl (by decide +kernel) hw rfl b.hrun b.hCL ?_
  refine call_sk_c hE hsk (kp := b.kp) (c := b.c) (ro := b.ro) (key := b.key) (ks := b.ks)
    (fnAddr_of (by decide +kernel)).symm ?_ ?_ ?_ b.hkp0 b.hc0 b.hkl b.lks b.hrun hal' b.hCL
    b.hrk b.hrks b.hro
    (F := ((b.c + 248#64) ↦ₛ b.cb) ∗ capRes pl b.cap ∗ memRegion (b.sp - 32#64 - 4144#64) 4144 ∗
      Gtail b.sp b.r b.c b.pm b.mid b.tl b.R)
    (Satisfies.of_eq b.hm (by ac_rfl)) ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact b.r1_0
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [b.r1_1]; exact bits_of b.h2 (key_le b.hkl)
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact b.r1_2
  intro sf ks' hRet hK hpost
  have hCL4 := hRet.code
  have run2 : sf.status = .Running := hRet.running
  rw [← mkS_self sf, hRet.pc, hRet.sp]
  simp only [upd_apply, if_true, BitVec.reduceEq, if_false]
  rw [show F + 4 * ik + 4 = F + 4 * (ik + 1) by omega]
  generalize sf.mem = m4 at hpost hCL4 ⊢
  generalize hr2 : sf.regs.regs = r2
  have k2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r2 k = b.r1 k := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [← hr2, hRet.kept k h1 h2]
    simp only [upd_apply, if_neg (ne 30#5 (by decide))]
  generalize hv2 : sf.vregs.regs = v2
  generalize hps2 : sf.pstate = ps2
  have kv2 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (b.v k).truncate 64 :=
    fun k h1 h2 => by rw [← hv2, hRet.vkept k h1 h2]
  refine chain1 hE hc (impl := .c) rfl hinit (c := b.c) (key := b.key) (ks := ks') (cb := b.cb)
    (cap := b.cap) (r := b.r) (v := b.v) (G := bytesIn b.ro b.kp b.key ∗ Gtail b.sp b.r b.c b.pm b.mid b.tl b.R)
    hK (keyOk_len hK) b.lcb b.hcs (cfg_c hq b.hcs) run2 hal' hCL4
    (by rw [k2 _ (by decide) (by decide)]; exact b.r1_19)
    (by rw [k2 _ (by decide) (by decide)]; exact b.r1_20)
    (fun k h1 h2 => by rw [k2 k (by omega) (by omega)]; exact b.kept k h1 h2)
    (fun k h1 h2 => kv2 k h1 h2) b.hrc b.hrks b.hrcap b.hrs b.hro
    (Satisfies.of_eq hpost (by ac_rfl)) ?_
  intro sb2 r3 ps3 m5 v3 cb' hrun3 h19 hk3 h29 kv3 hCL5 lcb' hrep hm5
  refine hcont sb2 r3 ps3 m5 v3 cb' ks' hrun3 h19 hk3 (by rw [h29, k2 _ (by decide) (by decide)]; exact b.r1_29)
    kv3 hCL5 lcb' (keyOk_len hK) hK hrep hm5

end AesGcmAllProvInit

end
end

section
section
/-! # From word 21 to the return

The CTR function is in `x2`; the three instructions of `Front` and then `fin_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

variable {cpu : V2.Cpu}

/-- The memory the front leaves alone. -/
def Grest (pl : Placement) (cap : BitVec 32) (c kp sp : BitVec 64) (r : BitVec 5 → BitVec 64)
    (ro : Bool) (key cb' ks' tl : List (BitVec 8)) (R : SepProp) : SepProp :=
  ((c + 248#64) ↦ₛ cb') ∗ ((c + 704#64) ↦ₛ ks') ∗ ((c + 948#64) ↦ₛ tl) ∗
    (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
      ((sp - 8#64) ↦₆₄ r 20#5)) ∗
    memRegion (sp - 32#64 - 4144#64) 4144 ∗ capRes pl cap ∗ bytesIn ro kp key ∗ roData pl ∗ R

section
variable {pl : Placement} {ex : String → Option (State → State)} {req : V2.Cpu → Prop} {Rep : GcmRep}

theorem tail_regs {r2 : BitVec 5 → BitVec 64} {b1 b0 : BitVec 64} {c : BitVec 64}
    {r : BitVec 5 → BitVec 64} (h19 : r2 19#5 = c)
    (kept : ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r2 k = r k) :
    (upd (upd r2 1#5 b1) 0#5 b0) 0#5 = b0 ∧ (upd (upd r2 1#5 b1) 0#5 b0) 1#5 = b1 ∧
      (upd (upd r2 1#5 b1) 0#5 b0) 19#5 = c ∧
      ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → (upd (upd r2 1#5 b1) 0#5 b0) k = r k := by
  refine ⟨by simp [upd_apply], by simp [upd_apply], by simp [upd_apply, h19], ?_⟩
  intro k h1 h2
  have n0 : k ≠ 0#5 := fun e => by subst e; simp at h1
  have n1 : k ≠ 1#5 := fun e => by subst e; simp at h1
  simp only [upd_apply, if_neg n0, if_neg n1]
  exact kept k h1 h2

theorem finish_b (hE : EnvOk pl ex) (b : Bd cpu pl ex req) {cfg : GcmCfg} {a : BitVec 64}
    {cb' ks' : List (BitVec 8)} {sb2 : State} {r2 : BitVec 5 → BitVec 64} {ps2 : PState}
    {m4 : Memory} {v2 : BitVec 5 → BitVec 128} (hrun : sb2.status = .Running)
    (h19 : r2 19#5 = b.c) (h2 : r2 2#5 = a)
    (kept : ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r2 k = b.r k)
    (kv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (b.v k).truncate 64)
    (hCL4 : (P pl ex).CodeLoaded m4) (lcb' : cb'.length = 448) (lks' : ks'.length = 244)
    (hcfg : CfgCpu cpu cfg)
    (hrep : Rep cfg pl (b.c + 248#64) (b.c + 704#64) cb' (GcmAbs.keyed b.key))
    (hK : KeyOk cfg.impl b.key ks')
    (hC : CtrFnOk cpu pl cfg.impl a ∨ (cfg.impl = .c ∧ a = 0#64))
    (hm : m4 ⊨ ((b.c + 248#64) ↦ₛ cb') ∗ ((b.c + 704#64) ↦ₛ ks') ∗ capRes pl b.cap ∗
      memRegion (b.sp - 32#64 - 4144#64) 4144 ∗ roData pl ∗
      (bytesIn b.ro b.kp b.key ∗ Gtail b.sp b.r b.c b.pm b.mid b.tl b.R)) :
    Reach cpu (P pl ex) (mkS sb2 (pl.base + BitVec.ofNat 64 (0xfa50 + 84)) r2 (b.sp - 32#64) ps2 m4
      v2) (Done pl (provInitkeySpec req 4176 (provRepOf Rep) cpu pl)
        (b.pm, b.eb, b.ro, b.key, b.cap) b.R b.s0) := by
  refine front_b hE frB hrun hCL4 b.lpm b.lmid h19 h2
    (G := Grest pl b.cap b.c b.kp b.sp b.r b.ro b.key cb' ks' b.tl b.R)
    (Satisfies.of_eq hm (by simp only [Gtail, Grest]; ac_rfl)) ?_
  intro m' hCL' hm'
  obtain ⟨t0, t1, t19, tk⟩ := tail_regs (b1 := (b.pm.getD 84 0).zeroExtend 64)
    (b0 := (1#16).zeroExtend 64) h19 kept
  exact fin_tail hE finB (Rep := Rep) (req := req) (pm := b.pm) (cb' := cb') (ks' := ks')
    (tl := b.tl) (key := b.key) (a := a) (c := b.c) (kp := b.kp) (ro := b.ro) (cap := b.cap)
    (cfg := cfg) (R := b.R) (r := b.r) (sp := b.sp) (v := b.v) (s0 := b.s0) (eb := b.eb)
    hrun hCL' (al16_sub b.sp 32 rfl (by decide) b.hal) b.lpm b.ltl lcb' lks' hcfg hrep hK hC b.hrr
    b.hsp b.hvv b.hx0 b.hx1 t0 t1 t19 tk kv
    (Satisfies.of_eq hm' (by simp only [Grest]; ac_rfl))

end

end AesGcmAllProvInit

end
end

section
section
/-! # `aes_gcm_initkey` from word 12

`tbnz w3, #2` (`ARMV8_AES`): `aes_v8_set_encrypt_key`, `aes_v8_encrypt`,
`aes_v8_ctr32_encrypt_blocks`; else `tbnz w3, #0` (`ARMV7_NEON`): `AES_set_encrypt_key`,
`AES_encrypt`, `ossl_bsaes_ctr32_encrypt_blocks`; else `AES_set_encrypt_key`, `AES_encrypt` and a
null CTR function. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

variable {cpu : V2.Cpu}

theorem chainB1 : Chain 0xfa50 WB 15 "AES_encrypt" 70080 :=
  ⟨slB,
    by decide,
    by decide,
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    gp_sl slB (i := 15) (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)⟩

theorem chainB2 : Chain 0xfa50 WB 36 "AES_encrypt" 70080 :=
  ⟨slB,
    by decide,
    by decide,
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    gp_sl slB (i := 36) (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)⟩

theorem chainB3 : Chain 0xfa50 WB 45 "aes_v8_encrypt" 672 :=
  ⟨slB,
    by decide,
    by decide,
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    gp_sl slB (i := 45) (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel),
    by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)⟩

/-- The GOT load of the CTR function and the jump back to word 21. -/
theorem tailB {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {req : V2.Cpu → Prop} {Rep : GcmRep} (b : Bd cpu pl ex req) {cfg : GcmCfg}
    {cb' ks' : List (BitVec 8)} {sb2 : State} {r2 : BitVec 5 → BitVec 64} {ps2 : PState}
    {m4 : Memory} {v2 : BitVec 5 → BitVec 128} (hrun : sb2.status = .Running)
    (h19 : r2 19#5 = b.c)
    (kept : ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r2 k = b.r k)
    (kv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (b.v k).truncate 64)
    (hCL4 : (P pl ex).CodeLoaded m4) (lcb' : cb'.length = 448) (lks' : ks'.length = 244)
    (hcfg : CfgCpu cpu cfg)
    (hrep : Rep cfg pl (b.c + 248#64) (b.c + 704#64) cb' (GcmAbs.keyed b.key))
    (hK : KeyOk cfg.impl b.key ks') {i o : Nat} {sym : String} {wb : BitVec 32} {boff : BitVec 64}
    (hc : gotChk (0xfa50 + 4 * i) sym = true) (hg : T.gotPairAt (0xfa50 + 4 * i) = true)
    (hsym : lookup sym opensslDebianAesGcmAllText.symbols = some o)
    (hmem : sym ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (hw1 : WB[i]? = some 0x90000002#32) (hw2 : WB[i + 1]? = some 0xf9400042#32)
    (hwb : WB[i + 2]? = some wb) (hnr : T.relocAt? (0xfa50 + 4 * (i + 2)) = none)
    (hd : decode wb = some (.b boff))
    (hbo : BitVec.ofNat 64 (0xfa50 + 4 * i + 8) + boff = BitVec.ofNat 64 (0xfa50 + 84))
    (hC : CtrFnOk cpu pl cfg.impl (pl.base + BitVec.ofNat 64 o) ∨
      (cfg.impl = .c ∧ pl.base + BitVec.ofNat 64 o = 0#64))
    (hm : m4 ⊨ ((b.c + 248#64) ↦ₛ cb') ∗ ((b.c + 704#64) ↦ₛ ks') ∗ capRes pl b.cap ∗
      memRegion (b.sp - 32#64 - 4144#64) 4144 ∗ roData pl ∗
      (bytesIn b.ro b.kp b.key ∗ Gtail b.sp b.r b.c b.pm b.mid b.tl b.R)) :
    Reach cpu (P pl ex) (mkS sb2 (pl.base + BitVec.ofNat 64 (0xfa50 + 4 * i)) r2 (b.sp - 32#64) ps2
      m4 v2) (Done pl (provInitkeySpec req 4176 (provRepOf Rep) cpu pl)
        (b.pm, b.eb, b.ro, b.key, b.cap) b.R b.s0) := by
  have hP := placeable hE
  refine got_fn hE slB (off := 0xfa50 + 4 * i) (o := o) (sym := sym) (i := i) (n := 2#5)
    (w1 := 0x90000002#32) (w2 := 0xf9400042#32) hc hg hsym hmem hw1 hw2 rfl (by decide) hrun hCL4 ?_
  refine stepI hrun hP hCL4 slB (by decide) (by decide) (i := i + 2) hwb (by omega) hnr hd ?_
  rw [ex_b, BitVec.add_assoc, hbo]
  refine finish_b hE b hrun (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact h19)
    (by simp [upd_apply]) ?_ kv hCL4 lcb' lks' hcfg hrep hK hC hm
  intro k h1 h2
  have : k ≠ 2#5 := fun e => by subst e; simp at h1
  simp only [upd_apply, if_neg this]
  exact kept k h1 h2

theorem body_B {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {Rep : GcmRep}
    (hsk : publicOk "aes_v8_set_encrypt_key" (onCpu ReqAes AesGcmDebian.setKeySpec))
    (hskc : publicOk "AES_set_encrypt_key" (fun _ _ => setKeyCSpec 0))
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 Rep)) (b : Bd cpu pl ex BaseCpu) :
    Reach cpu (P pl ex) (mkS b.s0 (pl.base + BitVec.ofNat 64 (0xfa50 + 48)) b.r1 (b.sp - 32#64) b.ps
      b.m1 b.v)
      (Done pl (provInitkeySpec BaseCpu 4176 (provRepOf Rep) cpu pl)
        (b.pm, b.eb, b.ro, b.key, b.cap) b.R b.s0) := by
  have hP := placeable hE
  have e2 : (b.r1 3#5).getLsbD 2 = b.cap.getLsbD 2 := by
    rw [b.r1_3]; simp [BitVec.getLsbD_setWidth]
  have e0 : (b.r1 3#5).getLsbD 0 = b.cap.getLsbD 0 := by
    rw [b.r1_3]; simp [BitVec.getLsbD_setWidth]
  -- tbnz w3, #2, +0x80
  refine stepI b.hrun hP b.hCL slB (by decide) (by decide) (i := 12) (w := 0x37100403#32)
    (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by omega) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))
    (ins := .tbz .W32 true (.gpr 3#5) 2 0x80#64) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) ?_
  rw [ex_tbnz' 3#5 (by decide) 2 0x80#64, e2]
  cases hb2 : b.cap.getLsbD 2
  · simp only [Bool.false_eq_true, if_false]
    rw [pcI, show 0xfa50 + 48 + 4 = 0xfa50 + 4 * 13 from rfl]
    -- tbnz w3, #0, +0x58
    refine stepI b.hrun hP b.hCL slB (by decide) (by decide) (i := 13) (w := 0x370002c3#32)
      (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by omega) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))
      (ins := .tbz .W32 true (.gpr 3#5) 0 0x58#64) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) ?_
    rw [ex_tbnz' 3#5 (by decide) 0 0x58#64, e0]
    cases hb0 : b.cap.getLsbD 0
    · -- neither: AES_set_encrypt_key, AES_encrypt, no CTR function
      simp only [Bool.false_eq_true, if_false]
      rw [pcI, show 0xfa50 + 4 * 13 + 4 = 0xfa50 + 4 * 14 from rfl]
      refine skchain_c hE hskc hinit b.hreq chainB1 (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) b ?_
      intro sb2 r2 ps2 m4 v2 cb' ks' hrun h19 hk29 h29 kv hCL4 lcb' lks' hK hrep hm
      refine stepI hrun hP hCL4 slB (by decide) (by decide) (i := 20) (w := 0xd2800002#32)
        (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by omega) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))
        (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) ?_
      rw [ex_movz64 2#5 (by decide), pcI]
      refine finish_b hE b (cfg := ⟨.c, b.cap.getLsbD 5⟩) (a := 0#64) hrun
        (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact h19) (by simp [upd_apply]) ?_
        kv hCL4 lcb' lks' (cfg_c b.hreq b.hcs) hrep hK (Or.inr ⟨rfl, rfl⟩) hm
      intro k h1 h2
      have : k ≠ 2#5 := fun e => by subst e; simp at h1
      simp only [upd_apply, if_neg this]
      exact hk29 k h1 h2
    · -- NEON: the C key schedule, the bit-sliced CTR function
      simp only [if_true]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (0xfa50 + 4 * 13) + 0x58#64 =
        BitVec.ofNat 64 (0xfa50 + 4 * 35) by decide]
      refine skchain_c hE hskc hinit b.hreq chainB2 (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) b ?_
      intro sb2 r2 ps2 m4 v2 cb' ks' hrun h19 hk29 h29 kv hCL4 lcb' lks' hK hrep hm
      exact tailB hE b (cfg := ⟨.c, b.cap.getLsbD 5⟩) (i := 41) (o := 76192)
        (sym := "ossl_bsaes_ctr32_encrypt_blocks") (wb := 0x17ffffea#32)
        (boff := 0xffffffffffffffa8#64) hrun h19 hk29 kv hCL4 lcb' lks'
        (cfg_c b.hreq b.hcs) hrep hK (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (gp_sl slB (i := 41) (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))
        (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))
        (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by decide)
        (Or.inl (fnAddr_of (off := 76192) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))).symm) hm
  · -- AES: the ARMv8 key schedule and CTR function
    simp only [if_true]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (0xfa50 + 48) + 0x80#64 =
      BitVec.ofNat 64 (0xfa50 + 4 * 44) by decide]
    have hrq : ReqAes cpu := ⟨b.hreq, b.hcs.2.1 hb2⟩
    refine skchain_v8 hE hsk hinit hrq chainB3 (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) b ?_
    intro sb2 r2 ps2 m4 v2 cb' ks' hrun h19 hk29 h29 kv hCL4 lcb' lks' hK hrep hm
    exact tailB hE b (cfg := ⟨.v8, b.cap.getLsbD 5⟩) (i := 50) (o := 7872)
      (sym := "aes_v8_ctr32_encrypt_blocks") (wb := 0x17ffffe1#32)
      (boff := 0xffffffffffffff84#64) hrun h19 hk29 kv hCL4 lcb' lks'
      (cfg_v8 hrq b.hcs) hrep hK (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (gp_sl slB (i := 50) (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))
      (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))
      (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel)) (by decide)
      (Or.inl (Or.inl (fnAddr_of (off := 7872) (by (first | (simp only [Nat.reduceAdd, Nat.reduceMul]; decide +kernel) | decide +kernel))).symm)) hm

end AesGcmAllProvInit

end
end

section
section
/-! # `aes_gcm_initkey` meets the provider's `initkey` contract on `BaseCpu` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B

theorem initkey_B (Rep : GcmRep) (h : GcmOk Rep) :
    internalOk "aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]"
      (provInitkeySpec BaseCpu 4176 (provRepOf Rep)) := by
  have hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 Rep) := h.2.2.1
  have hsk := AesGcmDebianAll.publicOk_aes_v8_set_encrypt_key.1
  have hskc := AesGcmDebianAll.publicOk_AES_set_encrypt_key.1
  refine internalOk_ofW 0xfa50 (by decide +kernel) (by decide +kernel) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpreW hal hCL
  exact ik_main hE proB (body_B hE hsk hskc hinit) x R s0 hpc hrun hpreW hal hCL

end AesGcmAllProvInit

alias AesGcmDebianAll.internalOk_aes_gcm_initkey_of_gcmOk_dev := AesGcmAllProvInit.initkey_B

end
end

section
open AesGcmDebianAll

theorem solution (Rep : GcmRep) (h : GcmOk Rep) :
    internalOk "aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]"
      (provInitkeySpec BaseCpu 4176 (provRepOf Rep)) := by
  apply AesGcmDebianAll.internalOk_aes_gcm_initkey_of_gcmOk_dev <;> assumption

end
