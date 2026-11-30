-- Prove2me | solution 1 for AesGcmDebian.internalOk_armv8_aes_gcm_initkey_nonNull_of_set_encrypt_key_gcm128_init
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T22:48:01.519374+00:00
-- url     : https://prove2.me/submissions/fca112c6-1024-4a4f-9350-8aaa3243e60d

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_ed.hex_32.Def_AesGcmDebian_InitkeyNonNull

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

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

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
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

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

end AesGcmFw
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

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

end AesGcmFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

def Reach (p : Program) (s : State) (Q : State → Prop) : Prop := ∃ sf, Steps p s sf ∧ Q sf

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

theorem Reach.done {p : Program} {s : State} {Q : State → Prop} (h : Q s) : Reach p s Q :=
  ⟨s, Steps.refl s, h⟩

theorem Reach.exec {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i)
    (h : Reach p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.step (Step.exec hrun hf) hst, hq⟩

theorem Reach.steps {p : Program} {s s' : State} {Q : State → Prop} (h1 : Steps p s s')
    (h : Reach p s' Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). -/
theorem Reach.mk {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q) :
    Reach p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf h

/-- One step, keeping track of the loaded code. -/
theorem Reach.mkC {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q) :
    Reach p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) :=
    Step.exec hrun hf
  exact Reach.exec hrun hf (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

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

end AesGcmFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmLib.program pl ex

abbrev T : CodeBlock := opensslDebianAesGcmText

theorem lib_text : opensslDebianAesGcmLib.text = opensslDebianAesGcmText := by
  unfold opensslDebianAesGcmLib; rfl

theorem text_code : opensslDebianAesGcmText.code = opensslDebianAesGcmPlacedCode := by
  unfold opensslDebianAesGcmText; rfl

theorem code_length : opensslDebianAesGcmPlacedCode.length = 66656 := by decide +kernel

theorem text_length : opensslDebianAesGcmLib.text.code.length = 66656 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmText.align = 32 := by unfold opensslDebianAesGcmText; rfl

theorem text_weak : opensslDebianAesGcmText.weakRefs = [] := by unfold opensslDebianAesGcmText; rfl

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
    (opensslDebianAesGcmLib.text.patched pl).length = 66656 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmLib.Placeable pl := h.1
theorem gotLocal {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    GotLocalRelaxed pl := h.2.1
theorem armcapUniform {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    ArmcapUniform pl := h.2.2.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    opensslDebianAesGcmText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat + 66656 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmText.externs) : 66656 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 66656) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 66656 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 66656 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmText.relocAt? off = none) :
    opensslDebianAesGcmText.patchedWord pl off = opensslDebianAesGcmText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : opensslDebianAesGcmText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmText.symbols = some off) :
    opensslDebianAesGcmLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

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

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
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

end AesGcmFw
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

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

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

theorem pageOf_add_lo (T : BitVec 64) : pageOf T + (T &&& 0xfff#64) = T := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (T &&& 0xfff#64).toNat = T.toNat % 4096 := by
    rw [BitVec.toNat_and]
    have : (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, pageOf_toNat, h2]
  have := T.isLt; omega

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

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 66656 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmPlacedCode from text_code, code_length] at this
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
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
    (hP : opensslDebianAesGcmLib.Placeable pl) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) (hd : gotDirect pl off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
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

/-- An unrelaxed GOT access puts the 8 bytes of the GOT slot (at `pl.ρ sym`) into `xN`. -/
theorem got_load {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) (hd : gotDirect pl off = false) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m) (hc : m.canRead (T.target pl r1) 8 = true)
    (h : Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (m.read64 (T.target pl r1))) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  obtain ⟨hn, _, s2, _, s4⟩ := got_site hP hCL h1 h2 hg hw1 hw2 hrd
  simp only [gotDirect, Bool.or_eq_false_iff] at hd
  obtain ⟨c1, c2⟩ := hd
  have e : pageOf (pl.base + BitVec.ofNat 64 off) +
      (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) = pageOf (T.target pl r1) := by
    rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
  have e2 : pageOf (T.target pl r1) + (T.target pl r1 &&& 0xfff#64) = T.target pl r1 :=
    pageOf_add_lo _
  refine Reach.mk hrun (s2 c1) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4, e]
  refine Reach.mk hrun (s4 c1 c2) ?_
  rw [ex_ldr64_gpr _ _ hn hn _ (by rw [upd_same, e2]; exact hc), upd_upd, upd_same, e2, pc4]
  exact h

end AesGcmFw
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

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian VerifiedLibraries.Musl

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)

theorem internalOk_of {α : Type} {name : String} {spec : Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmText.symbols.map Prod.fst)
    (h : ∀ (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach (P pl ex) s0 (Done pl (spec pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun pl ex hE => ?_⟩
  unfold subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R :=
    Satisfies.of_eq hpre (by simp only [withData, sepConj_assoc])
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost (by simp only [withData, sepConj_assoc])⟩⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) :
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
caller frame `F`: the callee runs and returns. -/
theorem call_entry {α : Type} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : subroutine_ok p tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach p sf Q) :
    Reach p (mkS sb tgt r sp ps m v) Q := by
  unfold subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hsteps hCL)
  exact hcont sf h1 h2

/-- A call to a function of the library through its `internalOk` judgment, at its entry: the
callee's precondition and the data objects, with caller frame `F`. -/
theorem call_internal {α : Type} {name : String} {spec : Placement → Spec α} (x : α)
    (hI : internalOk name spec) {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off : Nat} (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hpan : ∀ x s s', (spec pl).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec pl).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec pl).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.base + BitVec.ofNat 64 off)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ (spec pl).pre x (mkS sb tgt r sp ps m v) ∗
      opensslDebianAesGcmLib.dataInit pl ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (spec pl).post x (mkS sb tgt r sp ps m v) sf ∗
        opensslDebianAesGcmLib.dataInit pl ∗ F) → Reach (P pl ex) sf Q) :
    Reach (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI.2 pl ex hE
  rw [fnAddr_of hsym, ← htgt] at hOk
  refine call_entry (withData pl (spec pl)) x hOk hpan hexit hoom F hrun hal hCL
    (Satisfies.of_eq hpre (by simp only [withData, sepConj_assoc])) fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, sepConj_assoc]))

/-! ## Hooks -/

end AesGcmFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmFw
end

section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

end AesGcmFw
end

section
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmGoal

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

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

/-! ## The capability word -/

/-- What the code finds at the GOT access to `OPENSSL_armcap_P` at `off`. -/
theorem armcap_load {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {off : Nat} {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1)
    (h2 : T.relocAt? (off + 4) = some r2) (hg : T.gotPairAt off = true)
    (hoff : off ∈ armcapSites) (hsym : T.target pl r1 = pl.ρ "OPENSSL_armcap_P") {n : BitVec 5}
    {w1 w2 : BitVec 32} (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2)
    (hrd : w1.extractLsb' 0 5 = n) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} {cap : BitVec 32}
    {F : SepProp} (hrun : s0.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (hm : m ⊨ armcapRes pl cap ∗ F)
    (h : ∀ (a : BitVec 64) (A : SepProp), (m ⊨ A ∗ F) →
      (∀ (m' : Memory) (F' : SepProp), (m' ⊨ A ∗ F') →
        m'.canRead a 4 = true ∧ m'.read32 a = cap ∧ (m' ⊨ armcapRes pl cap ∗ F')) →
      Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8)) (upd r n a) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hP := placeable hE
  have huni : gotDirect pl off = gotDirect pl (armcapSites.headD 0) := armcapUniform hE off hoff
  have rd4 : ∀ (m : Memory) (a : BitVec 64) (F' : SepProp), (m ⊨ (a ↦ᵣ leBytes 4 cap) ∗ F') →
      m.canRead a 4 = true ∧ m.read32 a = cap := by
    intro m a F' hs
    have hR := readable_of_ro hs
    have l4 : (leBytes 4 cap).length = 4 := leBytes_length _ _
    refine ⟨?_, ?_⟩
    · have := canRead_slice hR 0 4 (by omega)
      simpa using this
    · have := read32_word hR 0 cap (by omega) (by rw [List.drop_zero, List.take_of_length_le (by omega)])
      simpa using this
  have hm0 := hm
  unfold armcapRes at hm
  cases hd : gotDirect pl (armcapSites.headD 0)
  · rw [if_neg (by rw [hd]; decide), sepExists_sepConj, sat_sepExists] at hm
    obtain ⟨a, hm⟩ := hm
    have hslot : (m ⊨ (pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 a) ∗ ((a ↦ᵣ leBytes 4 cap) ∗ F)) :=
      Satisfies.of_eq hm (by ac_rfl)
    have hR := readable_of_ro hslot
    have l8 : (bytesLE 8 a).length = 8 := by simp [bytesLE]
    have e8 : bytesLE 8 a = leBytes 8 a := rfl
    have c8 : m.canRead (T.target pl r1) 8 = true := by
      have := canRead_slice hR 0 8 (by omega)
      rw [hsym]; simpa using this
    have v8 : m.read64 (T.target pl r1) = a := by
      have := read64_word hR 0 a (by omega) (by rw [List.drop_zero, List.take_of_length_le (by omega), e8])
      rw [hsym]; simpa using this
    refine got_load hP h1 h2 hg (huni.trans hd) hw1 hw2 hrd hrun hCL c8 ?_
    rw [v8]
    refine h a ((pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 a) ∗ (a ↦ᵣ leBytes 4 cap))
      (Satisfies.of_eq hm (by ac_rfl)) fun m' F' hs => ?_
    have h2' := rd4 m' a ((pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 a) ∗ F')
      (Satisfies.of_eq hs (by ac_rfl))
    refine ⟨h2'.1, h2'.2, ?_⟩
    unfold armcapRes
    rw [if_neg (by rw [hd]; decide), sepExists_sepConj, sat_sepExists]
    exact ⟨a, hs⟩
  · rw [if_pos hd] at hm
    refine got_direct hP h1 h2 hg (huni.trans hd) hw1 hw2 hrd hrun hCL ?_
    rw [hsym]
    refine h _ (pl.ρ "OPENSSL_armcap_P" ↦ᵣ leBytes 4 cap) hm fun m' F' hs => ?_
    have h2' := rd4 m' _ F' hs
    refine ⟨h2'.1, h2'.2, ?_⟩
    unfold armcapRes
    rw [if_pos hd]
    exact hs

/-- A GOT access to a function of the block. -/
theorem got_fn {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {off o : Nat} {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1)
    (h2 : T.relocAt? (off + 4) = some r2) (hg : T.gotPairAt off = true)
    (hk : r1.kind = .adrGotPage) (ha : r1.addend = 0) (hx : lookup r1.sym T.symbols = some o)
    (hmem : r1.sym ∈ opensslDebianAesGcmText.symbols.map Prod.fst) {n : BitVec 5}
    {w1 w2 : BitVec 32} (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2)
    (hrd : w1.extractLsb' 0 5 = n) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hrun : s0.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (h : Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (pl.base + BitVec.ofNat 64 o)) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hd : gotDirect pl off = true := by
    have := gotLocal hE r1 (reloc_mem h1) hk hmem
    rwa [reloc_off h1] at this
  refine got_direct (placeable hE) h1 h2 hg hd hw1 hw2 hrd hrun hCL ?_
  rw [target_symbol rfl ha hx]; exact h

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

end AesGcmGoal

namespace AesGcmGoal

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_tbz' (t : BitVec 5) (ht : t ≠ 31#5) (b : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) b off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD b = false then pc + off else pc + 4#64) r sp ps m v := by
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

/-! ## One instruction of a slice, without relocation -/

theorem stepS {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = none) (hd : decode w = some ins)
    (h : Reach (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q :=
  Reach.mk hrun (fetch_slice hP hCL S i off hw hoff hr hd) h

/-! ## Relocation pairs, through the words -/

theorem gotPair_of {off : Nat} {r1 r2 : RelocEntry} {w1 w2 : BitVec 32}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2)
    (hc : (r1.kind == .adrGotPage && r2.kind == .ld64GotLo12Nc &&
      r1.sym == r2.sym && r1.addend == 0 && r2.addend == 0 &&
      isAdrpWord w1 && isLdr64UnsignedWord w2 &&
      (w1 &&& 0x1f#32) == (w2 &&& 0x1f#32) &&
      ((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32) &&
      (w1 &&& 0x1f#32) != 0x1f#32) = true) : T.gotPairAt off = true := by
  unfold CodeBlock.gotPairAt
  rw [h1, h2]; simp only [hw1, hw2]; exact hc

/-! ## A storing instruction, keeping the code loaded -/

theorem stepC {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = none) (hd : decode w = some ins)
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)).mem →
      Reach (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q :=
  Reach.mkC hrun hCL (fetch_slice hP hCL S i off hw hoff hr hd) h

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

/-- The engine opened: the `gcm128` context `cb`, the `ctr` pointer bytes `mid`, the `AES_KEY` `ks`
and the tail. -/
structure Eng (Rep : GcmRep) (pl : Placement) (ctx : BitVec 64) (st : GcmAbs)
    (cb mid ks tl : List (BitVec 8)) : Prop where
  lcb : cb.length = 448
  lmid : mid.length = 8
  lks : ks.length = 244
  ltl : tl.length = 12
  rep : Rep pl (ctx + 248#64) (ctx + 704#64) cb st
  sched : KeySchedOk st.key ks
  ctr : uAt 8 mid 0 = (opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks").toNat ∨
    uAt 8 mid 0 =
      (opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3").toNat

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

theorem eng_close {Rep : GcmRep} {pl : Placement} {ctx : BitVec 64} {st : GcmAbs}
    {cb mid ks tl : List (BitVec 8)} (h : Eng Rep pl ctx st cb mid ks tl) {m : Memory}
    {F : SepProp}
    (hs : m ⊨ ((ctx + 248#64) ↦ₛ cb) ∗ ((ctx + 696#64) ↦ₛ mid) ∗ ((ctx + 704#64) ↦ₛ ks) ∗
        ((ctx + 948#64) ↦ₛ tl) ∗ F) :
    m ⊨ provEng (provRepOf Rep) pl ctx st ∗ F := by
  obtain ⟨l1, l2, l3, l4, hR, hK, hC⟩ := h
  have hl : (cb ++ mid ++ ks ++ tl).length = 712 := by simp [l1, l2, l3, l4]
  have t1 : (cb ++ mid ++ ks ++ tl).take 448 = cb := by
    rw [List.append_assoc, List.append_assoc, List.take_left' l1]
  have d1 : (cb ++ mid ++ ks ++ tl).drop 448 = mid ++ (ks ++ tl) := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' l1]
  have t2 : ((cb ++ mid ++ ks ++ tl).drop 448).take 8 = mid := by rw [d1, List.take_left' l2]
  have d2 : (cb ++ mid ++ ks ++ tl).drop 456 = ks ++ tl := by
    rw [show 456 = 448 + 8 from rfl, ← List.drop_drop, d1, List.drop_left' l2]
  have t3 : ((cb ++ mid ++ ks ++ tl).drop 456).take 244 = ks := by rw [d2, List.take_left' l3]
  have d3 : (cb ++ mid ++ ks ++ tl).drop 700 = tl := by
    rw [show 700 = 456 + 244 from rfl, ← List.drop_drop, d2, List.drop_left' l3]
  unfold provEng
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb ++ mid ++ ks ++ tl, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  refine ⟨⟨hl, ?_, ?_, ?_⟩, ?_⟩
  · rw [t1]; exact hR
  · rw [t3]; exact hK
  · have e : uAt 8 (cb ++ mid ++ ks ++ tl) 448 = uAt 8 mid 0 := by
      apply uAt_congr
      intro k hk
      have : ((cb ++ mid ++ ks ++ tl).drop 448).take 8 = mid := t2
      conv_rhs => rw [← this]
      simp only [List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_take, if_pos hk,
        List.getElem?_drop]
    rw [e]; exact hC
  · rw [eng_split ctx _ hl, t1, t2, t3, d3]
    exact Satisfies.of_eq hs (by ac_rfl)

theorem add_sub_self' (a t : BitVec 64) : a + (t - a) = t := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

theorem uAt_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  simp only [uAt, unpack64, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
    Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-! ## The provider table in the data object -/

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

end AesGcmGoal
end

section
/-! # `armv8_aes_gcm_initkey` over `provRepOf Rep`

`initkey_core` is parametrised by what the call of `aes_v8_set_encrypt_key` achieves (`skSpec C`):
with non-null pointers it writes the schedule of the key; with a null one it writes nothing. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmGoal

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197

theorem sl_ik : Slice 0xf9a0 [0xd503233f#32, 0xa9be7bfd#32, 0x90000003#32, 0xf9400063#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0003f3#32, 0x910b0274#32, 0xb9400063#32, 0xaa0103e0#32, 0x531d7041#32, 0xaa1403e2#32, 0x368002e3#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32, 0xaa1403e1#32, 0x9103e260#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32, 0xf9015e62#32, 0x39415261#32, 0x52800020#32, 0x321e0021#32, 0x39015261#32, 0xa94153f3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32, 0xaa1403e1#32, 0x9103e260#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32, 0x17ffffea#32] := by
  unfold Slice; decide +kernel

/-- What a call of `aes_v8_set_encrypt_key(userKey, bits, key)` does under a side condition `C` on
`userKey`, `key`, the user key bytes, the key `k'` scheduled afterwards and the old bytes at `key`:
the bytes at `key` end up a schedule of `k'`. -/
def skSpec (C : BitVec 64 → BitVec 64 → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop) :
    Spec (Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (ro, uk, k', ks) =>
      ⌜KeyLenOk uk.length ∧ (s0.readReg32 .x1).toNat = 8 * uk.length ∧ ks.length = 244 ∧
          C (s0.readReg64 .x0) (s0.readReg64 .x2) uk k' ks⌝ ∗
        bytesIn ro (s0.readReg64 .x0) uk ∗ (s0.readReg64 .x2 ↦ₛ ks) ∗ stackFrame s0 16
  post g s0 _ :=
    match g with
    | (ro, uk, k', _) =>
      bytesIn ro (s0.readReg64 .x0) uk ∗
        (∃∗ ks' : List (BitVec 8), ⌜KeySchedOk k' ks'⌝ ∗ (s0.readReg64 .x2 ↦ₛ ks')) ∗
        stackFrame s0 16

/-- `initkey`'s contract with the side condition `C` and the key `k'` the engine ends up with. -/
def initCoreSpec (Rep : GcmRep)
    (C : BitVec 64 → BitVec 64 → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop)
    (pl : Placement) : Spec (List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) ×
      List (BitVec 8) × BitVec 32) where
  pre g s0 :=
    match g with
    | (pm, eb, ro, key, k', cap) =>
      ⌜pm.length = 88 ∧ eb.length = 712 ∧ KeyLenOk key.length ∧
          (s0.readReg64 .x2).toNat = key.length ∧ CapOk cap ∧
          C (s0.readReg64 .x1) (s0.readReg64 .x0 + 704#64) key k' ((eb.drop 456).take 244)⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ ((s0.readReg64 .x0 + 248#64) ↦ₛ eb) ∗
        bytesIn ro (s0.readReg64 .x1) key ∗ armcapRes pl cap ∗ stackFrame s0 4176
  post g s0 sf :=
    match g with
    | (pm, _, ro, key, k', cap) =>
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ setKeySet pm) ∗
        provEng (provRepOf Rep) pl (s0.readReg64 .x0) (GcmAbs.keyed k') ∗
        bytesIn ro (s0.readReg64 .x1) key ∗ armcapRes pl cap ∗ stackFrame s0 4176

/-- The common end of both paths: store the `ctr` routine, set `key_set`, return 1. -/
theorem finish_ok (Rep : GcmRep) (pl : Placement) (ex : String → Option (State → State))
    (hE : EnvOk pl ex) {pm cb' mid ks' tl key k' : List (BitVec 8)} {ro : Bool} {cap : BitVec 32}
    {R : SepProp} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    {s0 : State} {ps : PState} {a : BitVec 64} {sb : State} {m : Memory}
    {r2 : BitVec 5 → BitVec 64} {v2 : BitVec 5 → BitVec 128} {ps2 : PState} {m0 : Memory}
    {eb : List (BitVec 8)}
    {C : BitVec 64 → BitVec 64 → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop}
    (run : sb.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (hal' : (sp - 32#64) &&& 0b1111#64 = 0#64) (hpm : pm.length = 88) (lmid : mid.length = 8)
    (ltl : tl.length = 12) (lcb' : cb'.length = 448)
    (hrep : Rep pl (r 0#5 + 248#64) (r 0#5 + 704#64) cb' (GcmAbs.keyed k'))
    (hsched : KeySchedOk k' ks')
    (hctr : a.toNat = (opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks").toNat ∨
      a.toNat =
        (opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3").toNat)
    (kv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (v k).truncate 64)
    (h19 : r2 19#5 = r 0#5) (h2 : r2 2#5 = a)
    (kept : ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r2 k = r k)
    (hpost : m ⊨ (((r 0#5 + 248#64) ↦ₛ cb') ∗ ((r 0#5 + 704#64) ↦ₛ ks') ∗ armcapRes pl cap ∗
        stackFrameAt (sp - 32#64) 4144) ∗
      opensslDebianAesGcmLib.dataInit pl ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ (r 0#5 ↦ₛ pm) ∗
        ((r 0#5 + 696#64) ↦ₛ mid) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ bytesIn ro (r 1#5) key ∗ R) :
    Reach (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 0xf9f4) r2 (sp - 32#64) ps2 m v2)
      (Done pl (initCoreSpec Rep C pl)
        (pm, eb, ro, key, k', cap) R (mkS s0 (pl.base + BitVec.ofNat 64 0xf9a0) r sp ps m0 v)) := by
  have hP := placeable hE
  have a8 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a16 : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
  have a24 : sp - 16#64 + 8#64 = sp - 8#64 := by bv_omega
  generalize hFR : stackFrameAt (sp - 32#64) 4144 = FR at hpost
  generalize hCAP : armcapRes pl cap = CAP at hpost
  generalize hKEY : bytesIn ro (r 1#5) key = KEY at hpost
  generalize hD : opensslDebianAesGcmLib.dataInit pl = D at hpost
  have hmid : m ⊨ ((r 0#5 + 696#64) ↦ₛ mid) ∗ (((r 0#5 + 248#64) ↦ₛ cb') ∗
      ((r 0#5 + 704#64) ↦ₛ ks') ∗ CAP ∗ FR ∗ D ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
      ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
      (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ R) := Satisfies.of_eq hpost (by ac_rfl)
  clear hpost
  have hs := sat_write64' hmid 0 (by omega) a
  have es : splice mid 0 (unpack64 a) = unpack64 a := by
    unfold splice; simp [lmid]
  rw [es, show r 0#5 + 696#64 + BitVec.ofNat 64 0 = r 0#5 + 0x2b8#64 by simp] at hs
  refine stepC run hP hCL sl_ik 21 0xf9f4 0xf9015e62#32
    (.str .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0x2b8#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_str64_gpr 2#5 19#5 (by decide) (by decide) _ (by rw [h19]; exact hs.1), pc4, h19, h2]
  intro hCL5
  rw [mkS_mem] at hCL5
  have hq := hs.2
  clear hs
  generalize m.write64 (r 0#5 + 0x2b8#64) a = m5 at hq hCL5 ⊢
  have hpm5 : m5 ⊨ (r 0#5 ↦ₛ pm) ∗ (((r 0#5 + 696#64) ↦ₛ unpack64 a) ∗
      ((r 0#5 + 248#64) ↦ₛ cb') ∗ ((r 0#5 + 704#64) ↦ₛ ks') ∗ CAP ∗ FR ∗ D ∗
      ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
      ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ R) :=
    Satisfies.of_eq hq (by ac_rfl)
  have hR := readable_of_rw hpm5
  have c84 : m5.canRead (r 0#5 + 0x54#64) 1 = true := by
    have := canRead_slice hR 84 1 (by omega)
    simpa using this
  have v84 : m5.read8 (r 0#5 + 0x54#64) = pm.getD 84 0 := by
    have := read8_of hR 84 (by omega)
    rw [show (0x54#64 : BitVec 64) = BitVec.ofNat 64 84 from rfl, this,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine stepS run hP hCL5 sl_ik 22 0xf9f8 0x39415261#32
    (.ldr .W32 .B8 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x54#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldrb 1#5 19#5 (by decide) (by decide) _ (by rw [h19]; exact c84), pc4, h19, v84]
  refine stepS run hP hCL5 sl_ik 23 0xf9fc 0x52800020#32
    (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz32' 0#5 (by decide), pc4]
  refine stepS run hP hCL5 sl_ik 24 0xfa00 0x321e0021#32
    (.logicalImm .W32 .ORR (.gpr 1#5) (.gpr 1#5) 0x400000004#64) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_orr32_imm 1#5 1#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have hw := sat_bytes_write hpm5 84 (by omega) (pm.getD 84 0 ||| 4#8)
  rw [show r 0#5 + BitVec.ofNat 64 84 = r 0#5 + 0x54#64 from rfl] at hw
  have cw : m5.canWrite (r 0#5 + 0x54#64) 1 = true := by
    refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hpm5 (84 + i) (by omega)
    rw [show r 0#5 + 0x54#64 + BitVec.ofNat 64 i = r 0#5 + BitVec.ofNat 64 (84 + i) by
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
  refine stepC run hP hCL5 sl_ik 25 0xfa04 0x39015261#32
    (.str .B8 (.gpr 1#5) (.Offset (.gpr 19#5) 0x54#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_strb_off 1#5 19#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, h19]; exact cw), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h19, ev]
  intro hCL6
  rw [mkS_mem] at hCL6
  generalize m5.write8 (r 0#5 + 0x54#64) (pm.getD 84 0 ||| 4#8) = m6 at hw hCL6 ⊢
  generalize hpm' : pm.set 84 (pm.getD 84 0 ||| 4#8) = pm' at hw
  generalize hQ : ((r 0#5 ↦ₛ pm') ∗ ((r 0#5 + 696#64) ↦ₛ unpack64 a) ∗
      ((r 0#5 + 248#64) ↦ₛ cb') ∗ ((r 0#5 + 704#64) ↦ₛ ks') ∗ CAP ∗ FR ∗ D ∗
      ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ R) = Q
  have hm13 : m6 ⊨ ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
      ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ Q := by
    rw [← hQ]; exact Satisfies.of_eq hw (by ac_rfl)
  clear hw
  have g0 := sat64_read hm13
  have g1 := sat64_read (show m6 ⊨ ((sp - 8#64) ↦₆₄ r 20#5) ∗ (((sp - 16#64) ↦₆₄ r 19#5) ∗
    ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  have g2 := sat64_read (show m6 ⊨ ((sp - 32#64) ↦₆₄ r 29#5) ∗ (((sp - 16#64) ↦₆₄ r 19#5) ∗
    ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  have g3 := sat64_read (show m6 ⊨ ((sp - 24#64) ↦₆₄ r 30#5) ∗ (((sp - 16#64) ↦₆₄ r 19#5) ∗
    ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  refine stepS run hP hCL6 sl_ik 26 0xfa08 0xa94153f3#32
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact g0.2.1)
    (by rw [a16, a24]; exact g1.2.1), pc4, a16, a24, g0.1, g1.1]
  refine stepS run hP hCL6 sl_ik 27 0xfa0c 0xa8c27bfd#32
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' g2.2.1 (by rw [a8]; exact g3.2.1),
    pc4, a8, g2.1, g3.1, show sp - 32#64 + 32#64 = sp by bv_omega]
  refine stepS run hP hCL6 sl_ik 28 0xfa10 0xd50323bf#32
    (.hint 0x1d#7) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_hint, pc4]
  refine stepS run hP hCL6 sl_ik 29 0xfa14 0xd2800001#32
    (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 1#5 (by decide), pc4]
  refine stepS run hP hCL6 sl_ik 30 0xfa18 0xd2800002#32
    (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 2#5 (by decide), pc4]
  refine stepS run hP hCL6 sl_ik 31 0xfa1c 0xd2800003#32
    (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 3#5 (by decide), pc4]
  refine stepS run hP hCL6 sl_ik 32 0xfa20 0xd2800010#32
    (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 16#5 (by decide), pc4]
  refine stepS run hP hCL6 sl_ik 33 0xfa24 0xd2800011#32
    (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 17#5 (by decide), pc4]
  refine stepS run hP hCL6 sl_ik 34 0xfa28 0xd65f03c0#32
    (.ret (.gpr 30#5)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ret]
  refine Reach.done (done_of_mkS run ?_ rfl ?_ ?_ ?_)
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rfl
  · intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 → k ≠ j := fun j hj e => by subst e; omega
    have n30 : k ≠ 30#5 := fun e => by subst e; simp at h2
    show _ = r k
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
  · intro k h1 h2
    exact kv k h1 h2
  · dsimp only [initCoreSpec]
    rw [region_frame _ 4176 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, BitVec.reduceEq, if_false]
    rw [show setKeySet pm = pm' by rw [← hpm']; rfl, hCAP, hKEY, hD, sepConj_assoc, sat_pure_sep]
    refine ⟨by simp [mkS, State.readReg32, State.readReg64, RegFile.read, upd], ?_⟩
    have hfin : m6 ⊨ provEng (provRepOf Rep) pl (r 0#5) (GcmAbs.keyed k') ∗
        ((r 0#5 ↦ₛ pm') ∗ KEY ∗ CAP ∗ stackFrameAt sp 4176 ∗ D ∗ R) := by
      refine eng_close (Rep := Rep) (cb := cb') (mid := unpack64 a) (ks := ks') (tl := tl)
        ⟨lcb', unpack64_length a, hsched.2.1, ltl, hrep, hsched, by rw [uAt_unpack]; exact hctr⟩ ?_
      rw [frame_split sp 32 4144 4176 rfl rfl (by omega) rfl (by omega), frame32,
        show BitVec.ofNat 64 32 = 32#64 from rfl, hFR]
      have : m6 ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
          ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗
            ((sp - 8#64) ↦₆₄ v3)) ∗
          (((r 0#5 + 248#64) ↦ₛ cb') ∗ ((r 0#5 + 696#64) ↦ₛ unpack64 a) ∗
            ((r 0#5 + 704#64) ↦ₛ ks') ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ FR ∗
            (r 0#5 ↦ₛ pm') ∗ KEY ∗ CAP ∗ D ∗ R) := by
        simp only [sepExists_sepConj, sat_sepExists]
        refine ⟨r 29#5, r 30#5, r 19#5, r 20#5, ?_⟩
        rw [← hQ] at hm13
        exact Satisfies.of_eq hm13 (by ac_rfl)
      exact Satisfies.of_eq this (by ac_rfl)
    exact Satisfies.of_eq hfin (by ac_rfl)

theorem initkey_core (Rep : GcmRep)
    (C : BitVec 64 → BitVec 64 → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop)
    (hsk : internalOk "aes_v8_set_encrypt_key" (fun _ => skSpec C))
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec Rep)) :
    internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" (initCoreSpec Rep C) := by
  refine internalOk_of 0xf9a0 (by decide +kernel) (by decide +kernel)
    fun pl ex hE g R s0 hpc hrun hpre hal hCL => ?_
  obtain ⟨pm, eb, ro, key, k', cap⟩ := g
  have hP := placeable hE
  rw [← mkS_self s0, hpc]
  generalize hr : s0.regs.regs = r
  generalize hm : s0.mem = m
  rw [hm] at hpre hCL
  generalize hsp : s0.sp = sp at hal ⊢
  generalize hps : s0.pstate = ps
  generalize hvv : s0.vregs.regs = v
  change m ⊨ (⌜pm.length = 88 ∧ eb.length = 712 ∧ KeyLenOk key.length ∧
          (s0.readReg64 .x2).toNat = key.length ∧ CapOk cap ∧
          C (s0.readReg64 .x1) (s0.readReg64 .x0 + 704#64) key k' ((eb.drop 456).take 244)⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ ((s0.readReg64 .x0 + 248#64) ↦ₛ eb) ∗
        bytesIn ro (s0.readReg64 .x1) key ∗ armcapRes pl cap ∗ stackFrame s0 4176) ∗
      opensslDebianAesGcmLib.dataInit pl ∗ R at hpre
  rw [region_frame s0 4176 rfl (by omega) (by omega)] at hpre
  have e0 : s0.readReg64 .x0 = r 0#5 := by rw [← hr]; rfl
  have e1 : s0.readReg64 .x1 = r 1#5 := by rw [← hr]; rfl
  have e2 : s0.readReg64 .x2 = r 2#5 := by rw [← hr]; rfl
  rw [sepConj_assoc, sat_pure_sep, e0, e1, e2, hsp] at hpre
  obtain ⟨⟨hpm, heb, hkl, hx2, hcap, hC⟩, hpre⟩ := hpre
  rw [frame_split sp 32 4144 4176 rfl rfl (by omega) rfl (by omega), frame32,
    show BitVec.ofNat 64 32 = 32#64 from rfl, eng_split (r 0#5) eb heb] at hpre
  generalize hcb : eb.take 448 = cb at hpre
  generalize hmid : (eb.drop 448).take 8 = mid at hpre
  generalize hks : (eb.drop 456).take 244 = ks at hpre hC
  generalize htl : eb.drop 700 = tl at hpre
  have lcb : cb.length = 448 := by rw [← hcb]; simp; omega
  have lmid : mid.length = 8 := by rw [← hmid]; simp; omega
  have lks : ks.length = 244 := by rw [← hks]; simp; omega
  have ltl : tl.length = 12 := by rw [← htl]; simp; omega
  generalize hKEY : bytesIn ro (r 1#5) key = KEY at hpre
  generalize hCAP : armcapRes pl cap = CAP at hpre
  generalize hD : opensslDebianAesGcmLib.dataInit pl = D at hpre
  generalize hFR : stackFrameAt (sp - 32#64) 4144 = FR at hpre
  have hpre2 : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗ ((sp - 8#64) ↦₆₄ v3)) ∗
      (FR ∗ (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 704#64) ↦ₛ ks) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ CAP ∗ D ∗ R) :=
    Satisfies.of_eq hpre (by ac_rfl)
  clear hpre
  simp only [sepExists_sepConj, sat_sepExists] at hpre2
  obtain ⟨o0, o1, o2, o3, hm2⟩ := hpre2
  simp only [sepConj_assoc] at hm2
  have hal' : (sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub sp 32 rfl (by decide) hal
  have aneg : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have a8 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a16 : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
  have a24 : sp - 16#64 + 8#64 = sp - 8#64 := by bv_omega
  obtain ⟨cw0, cw1, hm3⟩ := two_write (show m ⊨ ((sp - 32#64) ↦₆₄ o0) ∗ ((sp - 24#64) ↦₆₄ o1) ∗ _ from hm2)
    (r 29#5) (r 30#5)
  refine stepS hrun hP hCL sl_ik 0 0xf9a0 0xd503233f#32
    (.hint 0x19#7) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_hint, pc4]
  refine stepC hrun hP hCL sl_ik 1 0xf9a4 0xa9be7bfd#32
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact cw0)
    (by rw [aneg, a8]; exact cw1), pc4, aneg, a8]
  intro hCL1
  rw [mkS_mem] at hCL1
  generalize (m.write64 (sp - 32#64) (r 29#5)).write64 (sp - 24#64) (r 30#5) = m1 at hm3 hCL1 ⊢
  -- the GOT load of `OPENSSL_armcap_P`
  have hCAP1 : m1 ⊨ armcapRes pl cap ∗ (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
      ((sp - 16#64) ↦₆₄ o2) ∗ ((sp - 8#64) ↦₆₄ o3) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
      ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
      ((r 0#5 + 704#64) ↦ₛ ks) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ D ∗ R) := by
    rw [hCAP]; exact Satisfies.of_eq hm3 (by ac_rfl)
  refine armcap_load hE (off := 0xf9a8)
    (r1 := { off := 0xf9a8, kind := .adrGotPage, sym := "OPENSSL_armcap_P" })
    (r2 := { off := 0xf9ac, kind := .ld64GotLo12Nc, sym := "OPENSSL_armcap_P" })
    (by decide +kernel) (by decide +kernel)
    (gotPair_of (r1 := { off := 0xf9a8, kind := .adrGotPage, sym := "OPENSSL_armcap_P" })
      (r2 := { off := 0xf9ac, kind := .ld64GotLo12Nc, sym := "OPENSSL_armcap_P" })
      (w1 := 0x90000003#32) (w2 := 0xf9400063#32) (by decide +kernel) (by decide +kernel)
      (wordAt_of_slice sl_ik 2 (by decide)) (wordAt_of_slice sl_ik 3 (by decide)) (by decide))
    (by decide +kernel)
    (target_extern rfl rfl (by decide +kernel))
    (n := 3#5) (w1 := 0x90000003#32) (w2 := 0xf9400063#32)
    (wordAt_of_slice sl_ik 2 (by decide)) (wordAt_of_slice sl_ik 3 (by decide))
    (by decide) hrun hCL1 hCAP1 fun ac AC hAC hACr => ?_
  rw [show 0xf9a8 + 8 = 0xf9b0 from rfl]
  refine stepS hrun hP hCL1 sl_ik 4 0xf9b0 0x910003fd#32
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4]
  simp only [show BitVec.zeroExtend 64 (0#12) = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨cw2, cw3, hm4⟩ := two_write (show m1 ⊨ ((sp - 16#64) ↦₆₄ o2) ∗ ((sp - 8#64) ↦₆₄ o3) ∗
      (AC ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
      ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
      ((r 0#5 + 704#64) ↦ₛ ks) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ D ∗ R)
      from Satisfies.of_eq hAC (by ac_rfl)) (r 19#5) (r 20#5)
  refine stepC hrun hP hCL1 sl_ik 5 0xf9b4 0xa90153f3#32
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact cw2)
    (by rw [a16, a24]; exact cw3), pc4, a16, a24]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hCL2
  rw [mkS_mem] at hCL2
  generalize (m1.write64 (sp - 16#64) (r 19#5)).write64 (sp - 8#64) (r 20#5) = m2 at hm4 hCL2 ⊢
  obtain ⟨hca2, hra2, hCAP2⟩ := hACr m2 (((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
      ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
      ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
      ((r 0#5 + 704#64) ↦ₛ ks) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ D ∗ R)
    (Satisfies.of_eq hm4 (by ac_rfl))
  rw [hCAP] at hCAP2
  clear hm4 hAC hACr hm2 hm3 hCAP1
  refine stepS hrun hP hCL2 sl_ik 6 0xf9b8 0xaa0003f3#32
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 19#5 0#5 (by decide) (by decide), pc4]
  refine stepS hrun hP hCL2 sl_ik 7 0xf9bc 0x910b0274#32
    (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 19#5) 0x2c0#12 false) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_add_imm 20#5 19#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true,
    show BitVec.zeroExtend 64 (704#12) = 704#64 from rfl]
  refine stepS hrun hP hCL2 sl_ik 8 0xf9c0 0xb9400063#32
    (.ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 3#5) 0#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldrw 3#5 3#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, BitVec.add_zero]; exact hca2), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, BitVec.add_zero, hra2]
  refine stepS hrun hP hCL2 sl_ik 9 0xf9c4 0xaa0103e0#32
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 0#5 1#5 (by decide) (by decide), pc4]
  refine stepS hrun hP hCL2 sl_ik 10 0xf9c8 0x531d7041#32
    (.bitfield .W32 .UBFM (.gpr 1#5) (.gpr 2#5) 29 28) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_lsl32_3 1#5 2#5 (by decide) (by decide), pc4]
  refine stepS hrun hP hCL2 sl_ik 11 0xf9cc 0xaa1403e2#32
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 2#5 20#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have hbits : ((r 2#5).truncate 32 <<< 3).toNat = 8 * key.length := by
    have : key.length ≤ 32 := by unfold KeyLenOk at hkl; omega
    simp only [BitVec.toNat_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hx2,
      Nat.shiftLeft_eq]
    omega
  refine stepS hrun hP hCL2 sl_ik 12 0xf9d0 0x368002e3#32
    (.tbz .W32 false (.gpr 3#5) 16 0x5c#64) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_tbz' 3#5 (by decide)]
  have h16 : (cap.zeroExtend 64).getLsbD 16 = cap.getLsbD 16 := by simp
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h16]
  cases hb : cap.getLsbD 16
  · rw [if_pos rfl, show pl.base + BitVec.ofNat 64 (0xf9d0 : Nat) + 0x5c#64 =
      pl.base + BitVec.ofNat 64 0xfa2c by rw [BitVec.add_assoc]; rfl]
    have hrel : T.relocAt? 0xfa2c = some { off := 0xfa2c, kind := .call26, sym := "aes_v8_set_encrypt_key" } := by
      decide +kernel
    refine Reach.mk hrun (fetch_bl hP hCL2 hrel rfl (by decide +kernel)
      (wordAt_of_slice sl_ik 35 (by decide))) ?_
    have htgt : T.target pl { off := 0xfa2c, kind := .call26, sym := "aes_v8_set_encrypt_key" } =
        pl.base + BitVec.ofNat 64 0 := target_symbol rfl rfl (by decide +kernel)
    rw [ex_bl, htgt, add_sub_self', pc4]
    rw [← hFR, frame_split (sp - 32#64) 16 4128 4144 rfl rfl (by omega) rfl (by omega), ← hKEY] at hCAP2
    refine call_internal (name := "aes_v8_set_encrypt_key")
      (spec := fun _ => skSpec C) (x := (ro, key, k', ks)) hsk hE (off := 0)
      (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (F := ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
        ((sp - 24#64) ↦₆₄ r 30#5) ∗ stackFrameAt (sp - 32#64 - BitVec.ofNat 64 16) 4128 ∗
        (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 948#64) ↦ₛ tl) ∗ CAP ∗ R)
      hrun hal' hCL2 ?_ ?_
    · dsimp only [skSpec]
      rw [region_frame _ 16 rfl (by omega) (by omega)]
      simp only [mkS_sp, mkS_readGpr, State.readReg32, upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨hkl, ?_, lks, hC⟩, ?_⟩
      · have : ((((r 2#5).truncate 32 <<< 3).zeroExtend 64).truncate 32) = (r 2#5).truncate 32 <<< 3 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [hi, show i < 64 by omega]
        rw [this]; exact hbits
      rw [hD]
      exact Satisfies.of_eq hCAP2 (by ac_rfl)
    intro sf hRet hpost
    dsimp only [skSpec] at hpost
    rw [region_frame _ 16 rfl (by omega) (by omega)] at hpost
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false] at hpost
    simp only [sepExists_sepConj, sepConj_assoc] at hpost
    rw [sepConj_comm, sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨ks', hpost⟩ := hpost
    have hpost' : sf.mem ⊨ ⌜KeySchedOk k' ks'⌝ ∗ (((r 0#5 + 704#64) ↦ₛ ks') ∗ bytesIn ro (r 1#5) key ∗
        stackFrameAt (sp - 32#64) 16 ∗
        opensslDebianAesGcmLib.dataInit pl ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
        stackFrameAt (sp - 32#64 - BitVec.ofNat 64 16) 4128 ∗
        (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 948#64) ↦ₛ tl) ∗ CAP ∗ R) := by
      exact Satisfies.of_eq hpost (by ac_rfl)
    clear hpost
    rw [sat_pure_sep] at hpost'
    obtain ⟨hsched, hpost⟩ := hpost'
    have hCL3 := hRet.code
    have run : sf.status = .Running := hRet.running
    rw [← mkS_self sf, hRet.pc, hRet.sp]
    simp only [upd_apply, if_true]
    generalize hm5 : sf.mem = m3 at hpost hCL3 ⊢
    generalize hr1 : sf.regs.regs = r1
    have k1 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r1 k =
        (if k = 20#5 then r 0#5 + 704#64 else if k = 19#5 then r 0#5
         else if k = 29#5 then sp - 32#64 else r k) := by
      intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [← hr1, hRet.kept k h1 h2]
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 3#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide))]
    have x19 : r1 19#5 = r 0#5 := by rw [k1 _ (by decide) (by decide)]; simp
    have x20 : r1 20#5 = r 0#5 + 704#64 := by rw [k1 _ (by decide) (by decide)]; simp
    generalize hv1 : sf.vregs.regs = v1
    have kv1 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v1 k).truncate 64 = (v k).truncate 64 :=
      fun k h1 h2 => by rw [← hv1]; exact hRet.vkept k h1 h2
    generalize sf.pstate = ps1
    refine got_fn hE (off := 0xfa30) (o := 672)
      (r1 := { off := 0xfa30, kind := .adrGotPage, sym := "aes_v8_encrypt" })
      (r2 := { off := 0xfa34, kind := .ld64GotLo12Nc, sym := "aes_v8_encrypt" })
      (by decide +kernel) (by decide +kernel)
      (gotPair_of (r1 := { off := 0xfa30, kind := .adrGotPage, sym := "aes_v8_encrypt" })
        (r2 := { off := 0xfa34, kind := .ld64GotLo12Nc, sym := "aes_v8_encrypt" })
        (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by decide +kernel) (by decide +kernel)
        (wordAt_of_slice sl_ik 36 (by decide)) (wordAt_of_slice sl_ik 37 (by decide)) (by decide))
      rfl rfl (by decide +kernel) (by decide +kernel) (n := 2#5) (w1 := 0x90000002#32) (w2 := 0xf9400042#32)
      (wordAt_of_slice sl_ik 36 (by decide)) (wordAt_of_slice sl_ik 37 (by decide))
      (by decide) run hCL3 ?_
    rw [show 0xfa30 + 8 = 0xfa38 from rfl]
    refine stepS run hP hCL3 sl_ik 38 0xfa38 0xaa1403e1#32
      (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
    rw [ex_mov 1#5 20#5 (by decide) (by decide), pc4]
    refine stepS run hP hCL3 sl_ik 39 0xfa3c 0x9103e260#32
      (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0xf8#12 false) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
    rw [ex_add_imm 0#5 19#5 (by decide) (by decide), pc4]
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, x19, x20,
      show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl]
    have hrel2 : T.relocAt? 0xfa40 = some { off := 0xfa40, kind := .call26, sym := "CRYPTO_gcm128_init" } := by
      decide +kernel
    refine Reach.mk run (fetch_bl hP hCL3 hrel2 rfl (by decide +kernel)
      (wordAt_of_slice sl_ik 40 (by decide))) ?_
    have htgt2 : T.target pl { off := 0xfa40, kind := .call26, sym := "CRYPTO_gcm128_init" } =
        pl.base + BitVec.ofNat 64 0xe620 := target_symbol rfl rfl (by decide +kernel)
    rw [ex_bl, htgt2, add_sub_self', pc4]
    have hjoin : m3 ⊨ stackFrameAt (sp - 32#64) 4144 ∗ (((r 0#5 + 704#64) ↦ₛ ks') ∗
        bytesIn ro (r 1#5) key ∗
        opensslDebianAesGcmLib.dataInit pl ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
        (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 948#64) ↦ₛ tl) ∗ CAP ∗ R) := by
      rw [frame_split (sp - 32#64) 16 4128 4144 rfl rfl (by omega) rfl (by omega)]
      exact Satisfies.of_eq hpost (by ac_rfl)
    clear hpost
    rw [← hCAP] at hjoin
    refine call_internal (name := "CRYPTO_gcm128_init")
      (x := (false, cb, k', ks', cap)) hinit.2 hE (off := 0xe620)
      (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (F := ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
        ((sp - 24#64) ↦₆₄ r 30#5) ∗ (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 948#64) ↦ₛ tl) ∗ bytesIn ro (r 1#5) key ∗ R)
      run hal' hCL3 ?_ ?_
    · dsimp only [gcmInitSpec]
      rw [region_frame _ 4144 rfl (by omega) (by omega)]
      simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false]
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨lcb, hsched, hcap, (fnAddr_of (by decide +kernel)).symm⟩, ?_⟩
      exact Satisfies.of_eq hjoin (by ac_rfl)
    intro sf2 hRet2 hpost
    dsimp only [gcmInitSpec] at hpost
    rw [region_frame _ 4144 rfl (by omega) (by omega)] at hpost
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false] at hpost
    unfold gcmCtx at hpost
    simp only [sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨cb', hpost⟩ := hpost
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost
    obtain ⟨⟨lcb', hrep'⟩, hpost⟩ := hpost
    have hCL4 := hRet2.code
    have run2 : sf2.status = .Running := hRet2.running
    rw [← mkS_self sf2, hRet2.pc, hRet2.sp]
    simp only [upd_apply, if_true]
    generalize hm7 : sf2.mem = m4 at hpost hCL4 ⊢
    generalize hr2 : sf2.regs.regs = r2
    have k2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r2 k = r1 k := by
      intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [← hr2, hRet2.kept k h1 h2]
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 2#5 (by decide)),
        if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide))]
    have y19 : r2 19#5 = r 0#5 := by rw [k2 _ (by decide) (by decide), x19]
    generalize hv2 : sf2.vregs.regs = v2
    have kv2 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (v k).truncate 64 :=
      fun k h1 h2 => by rw [← hv2, hRet2.vkept k h1 h2]; exact kv1 k h1 h2
    generalize sf2.pstate = ps2
    refine got_fn hE (off := 0xfa44) (o := 7872)
      (r1 := { off := 0xfa44, kind := .adrGotPage, sym := "aes_v8_ctr32_encrypt_blocks" })
      (r2 := { off := 0xfa48, kind := .ld64GotLo12Nc, sym := "aes_v8_ctr32_encrypt_blocks" })
      (by decide +kernel) (by decide +kernel)
      (gotPair_of (r1 := { off := 0xfa44, kind := .adrGotPage, sym := "aes_v8_ctr32_encrypt_blocks" })
        (r2 := { off := 0xfa48, kind := .ld64GotLo12Nc, sym := "aes_v8_ctr32_encrypt_blocks" })
        (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by decide +kernel) (by decide +kernel)
        (wordAt_of_slice sl_ik 41 (by decide)) (wordAt_of_slice sl_ik 42 (by decide)) (by decide))
      rfl rfl (by decide +kernel) (by decide +kernel) (n := 2#5) (w1 := 0x90000002#32) (w2 := 0xf9400042#32)
      (wordAt_of_slice sl_ik 41 (by decide)) (wordAt_of_slice sl_ik 42 (by decide))
      (by decide) run2 hCL4 ?_
    rw [show 0xfa44 + 8 = 0xfa4c from rfl]
    refine stepS run2 hP hCL4 sl_ik 43 0xfa4c 0x17ffffea#32
      (.b 0xffffffffffffffa8#64) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
    rw [ex_b, show pl.base + BitVec.ofNat 64 0xfa4c + 0xffffffffffffffa8#64 =
      pl.base + BitVec.ofNat 64 0xf9f4 by rw [BitVec.add_assoc]; rfl]
    have hrel3 : opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" = pl.base + BitVec.ofNat 64 7872 :=
      fnAddr_of (by decide +kernel)
    refine finish_ok Rep pl ex hE (pm := pm) (cb' := cb') (mid := mid) (ks' := ks') (tl := tl) (key := key)
      (k' := k') (ro := ro) (cap := cap) (R := R) (r := r) (sp := sp) (v := v) (s0 := s0) (ps := ps) (m0 := m) (C := C) (eb := eb)
      (a := pl.base + BitVec.ofNat 64 7872) (sb := sf2) (m := m4)
      (r2 := upd r2 2#5 (pl.base + BitVec.ofNat 64 7872)) (v2 := v2) (ps2 := ps2)
      run2 hCL4 hal' hpm lmid ltl lcb' hrep' hsched (by rw [hrel3]; simp) kv2
      (by simp [y19]) (by simp) (fun k h1 h2 => ?_)
      (Satisfies.of_eq hpost (by simp only [sepConj_assoc]))
    have n2 : k ≠ 2#5 := fun e => by subst e; simp at h1
    have n19 : k ≠ 19#5 := fun e => by subst e; simp at h1
    have n20 : k ≠ 20#5 := fun e => by subst e; simp at h1
    have n29 : k ≠ 29#5 := fun e => by subst e; simp at h2
    rw [upd_ne _ _ n2, k2 k (by omega) (by omega), k1 k (by omega) (by omega), if_neg n20, if_neg n19, if_neg n29]
  · rw [if_neg (by decide), pc4]
    have hrel : T.relocAt? 0xf9d4 = some { off := 0xf9d4, kind := .call26, sym := "aes_v8_set_encrypt_key" } := by
      decide +kernel
    refine Reach.mk hrun (fetch_bl hP hCL2 hrel rfl (by decide +kernel)
      (wordAt_of_slice sl_ik 13 (by decide))) ?_
    have htgt : T.target pl { off := 0xf9d4, kind := .call26, sym := "aes_v8_set_encrypt_key" } =
        pl.base + BitVec.ofNat 64 0 := target_symbol rfl rfl (by decide +kernel)
    rw [ex_bl, htgt, add_sub_self', pc4]
    rw [← hFR, frame_split (sp - 32#64) 16 4128 4144 rfl rfl (by omega) rfl (by omega), ← hKEY] at hCAP2
    refine call_internal (name := "aes_v8_set_encrypt_key")
      (spec := fun _ => skSpec C) (x := (ro, key, k', ks)) hsk hE (off := 0)
      (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (F := ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
        ((sp - 24#64) ↦₆₄ r 30#5) ∗ stackFrameAt (sp - 32#64 - BitVec.ofNat 64 16) 4128 ∗
        (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 948#64) ↦ₛ tl) ∗ CAP ∗ R)
      hrun hal' hCL2 ?_ ?_
    · dsimp only [skSpec]
      rw [region_frame _ 16 rfl (by omega) (by omega)]
      simp only [mkS_sp, mkS_readGpr, State.readReg32, upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨hkl, ?_, lks, hC⟩, ?_⟩
      · have : ((((r 2#5).truncate 32 <<< 3).zeroExtend 64).truncate 32) = (r 2#5).truncate 32 <<< 3 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [hi, show i < 64 by omega]
        rw [this]; exact hbits
      rw [hD]
      exact Satisfies.of_eq hCAP2 (by ac_rfl)
    intro sf hRet hpost
    dsimp only [skSpec] at hpost
    rw [region_frame _ 16 rfl (by omega) (by omega)] at hpost
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false] at hpost
    simp only [sepExists_sepConj, sepConj_assoc] at hpost
    rw [sepConj_comm, sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨ks', hpost⟩ := hpost
    have hpost' : sf.mem ⊨ ⌜KeySchedOk k' ks'⌝ ∗ (((r 0#5 + 704#64) ↦ₛ ks') ∗ bytesIn ro (r 1#5) key ∗
        stackFrameAt (sp - 32#64) 16 ∗
        opensslDebianAesGcmLib.dataInit pl ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
        stackFrameAt (sp - 32#64 - BitVec.ofNat 64 16) 4128 ∗
        (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 948#64) ↦ₛ tl) ∗ CAP ∗ R) := by
      exact Satisfies.of_eq hpost (by ac_rfl)
    clear hpost
    rw [sat_pure_sep] at hpost'
    obtain ⟨hsched, hpost⟩ := hpost'
    have hCL3 := hRet.code
    have run : sf.status = .Running := hRet.running
    rw [← mkS_self sf, hRet.pc, hRet.sp]
    simp only [upd_apply, if_true]
    generalize hm5 : sf.mem = m3 at hpost hCL3 ⊢
    generalize hr1 : sf.regs.regs = r1
    have k1 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r1 k =
        (if k = 20#5 then r 0#5 + 704#64 else if k = 19#5 then r 0#5
         else if k = 29#5 then sp - 32#64 else r k) := by
      intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [← hr1, hRet.kept k h1 h2]
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 3#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide))]
    have x19 : r1 19#5 = r 0#5 := by rw [k1 _ (by decide) (by decide)]; simp
    have x20 : r1 20#5 = r 0#5 + 704#64 := by rw [k1 _ (by decide) (by decide)]; simp
    generalize hv1 : sf.vregs.regs = v1
    have kv1 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v1 k).truncate 64 = (v k).truncate 64 :=
      fun k h1 h2 => by rw [← hv1]; exact hRet.vkept k h1 h2
    generalize sf.pstate = ps1
    refine got_fn hE (off := 0xf9d8) (o := 672)
      (r1 := { off := 0xf9d8, kind := .adrGotPage, sym := "aes_v8_encrypt" })
      (r2 := { off := 0xf9dc, kind := .ld64GotLo12Nc, sym := "aes_v8_encrypt" })
      (by decide +kernel) (by decide +kernel)
      (gotPair_of (r1 := { off := 0xf9d8, kind := .adrGotPage, sym := "aes_v8_encrypt" })
        (r2 := { off := 0xf9dc, kind := .ld64GotLo12Nc, sym := "aes_v8_encrypt" })
        (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by decide +kernel) (by decide +kernel)
        (wordAt_of_slice sl_ik 14 (by decide)) (wordAt_of_slice sl_ik 15 (by decide)) (by decide))
      rfl rfl (by decide +kernel) (by decide +kernel) (n := 2#5) (w1 := 0x90000002#32) (w2 := 0xf9400042#32)
      (wordAt_of_slice sl_ik 14 (by decide)) (wordAt_of_slice sl_ik 15 (by decide))
      (by decide) run hCL3 ?_
    rw [show 0xf9d8 + 8 = 0xf9e0 from rfl]
    refine stepS run hP hCL3 sl_ik 16 0xf9e0 0xaa1403e1#32
      (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
    rw [ex_mov 1#5 20#5 (by decide) (by decide), pc4]
    refine stepS run hP hCL3 sl_ik 17 0xf9e4 0x9103e260#32
      (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0xf8#12 false) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
    rw [ex_add_imm 0#5 19#5 (by decide) (by decide), pc4]
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, x19, x20,
      show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl]
    have hrel2 : T.relocAt? 0xf9e8 = some { off := 0xf9e8, kind := .call26, sym := "CRYPTO_gcm128_init" } := by
      decide +kernel
    refine Reach.mk run (fetch_bl hP hCL3 hrel2 rfl (by decide +kernel)
      (wordAt_of_slice sl_ik 18 (by decide))) ?_
    have htgt2 : T.target pl { off := 0xf9e8, kind := .call26, sym := "CRYPTO_gcm128_init" } =
        pl.base + BitVec.ofNat 64 0xe620 := target_symbol rfl rfl (by decide +kernel)
    rw [ex_bl, htgt2, add_sub_self', pc4]
    have hjoin : m3 ⊨ stackFrameAt (sp - 32#64) 4144 ∗ (((r 0#5 + 704#64) ↦ₛ ks') ∗
        bytesIn ro (r 1#5) key ∗
        opensslDebianAesGcmLib.dataInit pl ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
        (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 948#64) ↦ₛ tl) ∗ CAP ∗ R) := by
      rw [frame_split (sp - 32#64) 16 4128 4144 rfl rfl (by omega) rfl (by omega)]
      exact Satisfies.of_eq hpost (by ac_rfl)
    clear hpost
    rw [← hCAP] at hjoin
    refine call_internal (name := "CRYPTO_gcm128_init")
      (x := (false, cb, k', ks', cap)) hinit.2 hE (off := 0xe620)
      (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (F := ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
        ((sp - 24#64) ↦₆₄ r 30#5) ∗ (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 948#64) ↦ₛ tl) ∗ bytesIn ro (r 1#5) key ∗ R)
      run hal' hCL3 ?_ ?_
    · dsimp only [gcmInitSpec]
      rw [region_frame _ 4144 rfl (by omega) (by omega)]
      simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false]
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨lcb, hsched, hcap, (fnAddr_of (by decide +kernel)).symm⟩, ?_⟩
      exact Satisfies.of_eq hjoin (by ac_rfl)
    intro sf2 hRet2 hpost
    dsimp only [gcmInitSpec] at hpost
    rw [region_frame _ 4144 rfl (by omega) (by omega)] at hpost
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false] at hpost
    unfold gcmCtx at hpost
    simp only [sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨cb', hpost⟩ := hpost
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost
    obtain ⟨⟨lcb', hrep'⟩, hpost⟩ := hpost
    have hCL4 := hRet2.code
    have run2 : sf2.status = .Running := hRet2.running
    rw [← mkS_self sf2, hRet2.pc, hRet2.sp]
    simp only [upd_apply, if_true]
    generalize hm7 : sf2.mem = m4 at hpost hCL4 ⊢
    generalize hr2 : sf2.regs.regs = r2
    have k2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r2 k = r1 k := by
      intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [← hr2, hRet2.kept k h1 h2]
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 2#5 (by decide)),
        if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide))]
    have y19 : r2 19#5 = r 0#5 := by rw [k2 _ (by decide) (by decide), x19]
    generalize hv2 : sf2.vregs.regs = v2
    have kv2 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (v k).truncate 64 :=
      fun k h1 h2 => by rw [← hv2, hRet2.vkept k h1 h2]; exact kv1 k h1 h2
    generalize sf2.pstate = ps2
    refine got_fn hE (off := 0xf9ec) (o := 5248)
      (r1 := { off := 0xf9ec, kind := .adrGotPage, sym := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" })
      (r2 := { off := 0xf9f0, kind := .ld64GotLo12Nc, sym := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" })
      (by decide +kernel) (by decide +kernel)
      (gotPair_of (r1 := { off := 0xf9ec, kind := .adrGotPage, sym := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" })
        (r2 := { off := 0xf9f0, kind := .ld64GotLo12Nc, sym := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" })
        (w1 := 0x90000002#32) (w2 := 0xf9400042#32) (by decide +kernel) (by decide +kernel)
        (wordAt_of_slice sl_ik 19 (by decide)) (wordAt_of_slice sl_ik 20 (by decide)) (by decide))
      rfl rfl (by decide +kernel) (by decide +kernel) (n := 2#5) (w1 := 0x90000002#32) (w2 := 0xf9400042#32)
      (wordAt_of_slice sl_ik 19 (by decide)) (wordAt_of_slice sl_ik 20 (by decide))
      (by decide) run2 hCL4 ?_
    rw [show 0xf9ec + 8 = 0xf9f4 from rfl]
    have hrel3 : opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" = pl.base + BitVec.ofNat 64 5248 :=
      fnAddr_of (by decide +kernel)
    refine finish_ok Rep pl ex hE (pm := pm) (cb' := cb') (mid := mid) (ks' := ks') (tl := tl) (key := key)
      (k' := k') (ro := ro) (cap := cap) (R := R) (r := r) (sp := sp) (v := v) (s0 := s0) (ps := ps) (m0 := m) (C := C) (eb := eb)
      (a := pl.base + BitVec.ofNat 64 5248) (sb := sf2) (m := m4)
      (r2 := upd r2 2#5 (pl.base + BitVec.ofNat 64 5248)) (v2 := v2) (ps2 := ps2)
      run2 hCL4 hal' hpm lmid ltl lcb' hrep' hsched (by rw [hrel3]; simp) kv2
      (by simp [y19]) (by simp) (fun k h1 h2 => ?_)
      (Satisfies.of_eq hpost (by simp only [sepConj_assoc]))
    have n2 : k ≠ 2#5 := fun e => by subst e; simp at h1
    have n19 : k ≠ 19#5 := fun e => by subst e; simp at h1
    have n20 : k ≠ 20#5 := fun e => by subst e; simp at h1
    have n29 : k ≠ 29#5 := fun e => by subst e; simp at h2
    rw [upd_ne _ _ n2, k2 k (by omega) (by omega), k1 k (by omega) (by omega), if_neg n20, if_neg n19, if_neg n29]

end AesGcmGoal
end

section
/-! # The provider table `armv8_aes_gcm`, with a non-null key in `initkey` -/

set_option autoImplicit false

namespace AesGcmGoal

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

/-- A judgment follows from one for another contract: weaker precondition, stronger
postcondition (with a pure fact of the entry state carried over), no panics or exits. -/
theorem internalOk_conseq {α β : Type} {name : String} {A : Placement → Spec α}
    {B : Placement → Spec β} (f : β → α) (φ : β → State → Prop) (h : internalOk name A)
    (hpan : ∀ pl x s s', (A pl).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ pl x c s s', (A pl).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ pl x s s', (A pl).onOom x s s' = ⌜False⌝)
    (hpre : ∀ pl x s0 R (m : Memory), (m ⊨ (B pl).pre x s0 ∗ R) →
      φ x s0 ∧ (m ⊨ (A pl).pre (f x) s0 ∗ R))
    (hpost : ∀ pl x s0 sf R (m : Memory), φ x s0 → (m ⊨ (A pl).post (f x) s0 sf ∗ R) →
      m ⊨ (B pl).post x s0 sf ∗ R) :
    internalOk name B := by
  refine ⟨h.1, fun pl ex hE => ?_⟩
  have hA := h.2 pl ex hE
  unfold subroutine_ok at hA ⊢
  intro x R s0 hpc hrun hp hal
  have hp' : s0.mem ⊨ (B pl).pre x s0 ∗ (opensslDebianAesGcmLib.dataInit pl ∗ R) :=
    Satisfies.of_eq hp (by simp only [withData, sepConj_assoc])
  obtain ⟨hφ, hpA⟩ := hpre pl x s0 _ _ hp'
  have hA' := hA (f x) R s0 hpc hrun
    (Satisfies.of_eq hpA (by simp only [withData, sepConj_assoc])) hal
  unfold reaches_outcome at hA' ⊢
  intro hCL
  obtain ⟨sf, hst, hout⟩ := hA' hCL
  refine ⟨sf, hst, ?_⟩
  rcases hout with ⟨hr, hcc, hq⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  · refine Or.inl ⟨hr, hcc, ?_⟩
    have hq' : sf.mem ⊨ (A pl).post (f x) s0 sf ∗ (opensslDebianAesGcmLib.dataInit pl ∗ R) :=
      Satisfies.of_eq hq (by simp only [withData, sepConj_assoc])
    exact Satisfies.of_eq (hpost pl x s0 sf _ _ hφ hq') (by simp only [withData, sepConj_assoc])
  · change sf.mem ⊨ (A pl).onPanic (f x) s0 sf ∗ R at hpanc
    rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · change sf.mem ⊨ (A pl).onExit (f x) code s0 sf ∗ R at hex
    rw [hexit] at hex; exact (sat_false hex).elim
  · change sf.mem ⊨ (A pl).onOom (f x) s0 sf ∗ R at hoomc
    rw [hoom] at hoomc; exact (sat_false hoomc).elim

/-- The side condition of the contract with non-null pointers. -/
def nonNull (userKey sched : BitVec 64) (uk k' _ks : List (BitVec 8)) : Prop :=
  userKey ≠ 0 ∧ sched ≠ 0 ∧ k' = uk

theorem skSpec_nonNull (h : publicOk "aes_v8_set_encrypt_key" (fun _ => setKeySpec)) :
    internalOk "aes_v8_set_encrypt_key" (fun _ => skSpec nonNull) := by
  refine internalOk_conseq (A := fun _ => setKeySpec)
    (f := fun g : Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) =>
      (g.1, g.2.1, g.2.2.2))
    (φ := fun g _ => g.2.2.1 = g.2.1) h.2 (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) ?_ ?_
  · rintro pl ⟨ro, uk, k', ks⟩ s0 R m hm
    dsimp only [skSpec] at hm
    rw [sepConj_assoc, sat_pure_sep] at hm
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hm⟩ := hm
    refine ⟨h6, ?_⟩
    dsimp only [setKeySpec]
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨⟨h1, h2, h3, h4, h5⟩, hm⟩
  · rintro pl ⟨ro, uk, k', ks⟩ s0 sf R m hk hm
    obtain rfl : k' = uk := hk
    dsimp only [setKeySpec] at hm
    rw [sepConj_assoc, sat_pure_sep] at hm
    exact hm.2

theorem initkeyNonNull_ok (Rep : GcmRep)
    (hsk : publicOk "aes_v8_set_encrypt_key" (fun _ => setKeySpec))
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec Rep)) :
    internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]"
      (provInitkeyNonNullSpec (provRepOf Rep)) := by
  refine internalOk_conseq (A := initCoreSpec Rep nonNull)
    (f := fun g : List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 32 =>
      (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.1, g.2.2.2.2))
    (φ := fun _ _ => True) (initkey_core Rep nonNull (skSpec_nonNull hsk) hinit)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_
  · rintro pl ⟨pm, eb, ro, key, cap⟩ s0 R m hm
    refine ⟨trivial, ?_⟩
    dsimp only [provInitkeyNonNullSpec, provInitkeySpec] at hm
    rw [sepConj_assoc, sat_pure_sep] at hm
    obtain ⟨⟨h1, h2⟩, hm⟩ := hm
    rw [sepConj_assoc, sat_pure_sep] at hm
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, hm⟩ := hm
    dsimp only [initCoreSpec]
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨⟨a1, a2, a3, a4, a5, h1, h2, rfl⟩, hm⟩
  · rintro pl ⟨pm, eb, ro, key, cap⟩ s0 sf R m _ hm
    exact hm


end AesGcmGoal
end

open AesGcmDebian Arm64 Arm64.Obj in
theorem solution (Rep : GcmRep)
    (hsk : publicOk "aes_v8_set_encrypt_key" (fun _ => setKeySpec))
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec Rep)) :
    internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]"
      (provInitkeyNonNullSpec (provRepOf Rep)) :=
  AesGcmGoal.initkeyNonNull_ok Rep hsk hinit
