-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_aes_v8_ctr32_encrypt_blocks
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:24:30.906445+00:00
-- url     : https://prove2.me/submissions/ba500557-4540-480d-9313-263a1f1b3d63

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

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

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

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
/-! The capabilities this proof assumes of the CPU, as an instance, so that the gate of every executed
instruction is discharged from `CpuHas`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw

class HasBits (cpu : Arm64.V2.Cpu) : Prop where
  h : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu

/-- The gate of an `aese`/`aesmc` of any registers, under `HasBits`. -/
theorem gate_aes {cpu : Arm64.V2.Cpu} [HasBits cpu] (op : AesOp) (d k : BitVec 5) :
    Gate cpu (.aes op d k) := by
  refine Gate.of_has HasBits.h (fun b hb => ?_) (fun rt h => by cases h)
  simp only [V2.baseReqs, V2.fpsimd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto

end AesGcmDebianAll.Ctr32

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

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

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

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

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

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `AESE`, `AESD`, `AESMC`, `AESIMC`. -/
theorem ex_aes (op : AesOp) (d n : BitVec 5) :
    execInstWithSvc svc (.aes op d n) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (evalAesOp op (v d) (v n))) := by
  simp [execInstWithSvc]

/-- `EOR Vd.16B, Vn.16B, Vm.16B`. -/
theorem ex_veor (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ^^^ v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ld1_1 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_2 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 32 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 2 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_1_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_2_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 32 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 2 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 32#64)) sp ps m
        (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_st1_1 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 1 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

theorem ex_st1_1_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

end exec

end AesGcmAllFw

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw

/-- Byte `j` (little-endian) of `v`. -/
abbrev byte {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

theorem read32_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 4) :
    byte (m.read32 a) j = m.read8 (a + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [byte, BitVec.getLsbD_extractLsb', Memory.read32, BitVec.getLsbD_append]
  interval_cases j <;> interval_cases i <;> simp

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
end

section
section
/-! # CTR mode: `GCTR` block by block, and the counter word in a vector register

Shared by the two `aes_v8_ctr32_encrypt_blocks*` proofs. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebian.Ctr

open AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

/-- Output block `i`: the input block XORed with the encrypted counter `inc32^i(icb)`. -/
def outBlk (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (i : Nat) :
    List (BitVec 8) :=
  xorBytes ((x.drop (16 * i)).take 16) (encrypt key (bytesOfBlock (incN i icb)))

/-- The first `n` output blocks. -/
def out (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat) :
    List (BitVec 8) :=
  (List.range n).flatMap (outBlk key icb x)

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

/-- `REV` on a 32-bit register: the bytes reversed. -/
def bswap32 (w : BitVec 32) : BitVec 32 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8

theorem bswap32_bswap32 (w : BitVec 32) : bswap32 (bswap32 w) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bswap32
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> rfl

/-- `v` with its top 32-bit lane replaced by `w` (`INS V.S[3], Wn`). -/
def setTop (v : BitVec 128) (w : BitVec 32) : BitVec 128 := w ++ v.extractLsb' 0 96

/-- The counter register: the IV block `v` with the byte-reversed counter word `k` on top. -/
def ctrReg (v : BitVec 128) (k : BitVec 32) : BitVec 128 := setTop v (bswap32 k)

/-- The big-endian counter word of the IV block held in `v`. -/
def ctr0 (v : BitVec 128) : BitVec 32 := bswap32 (v.extractLsb' 96 32)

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

open AesGcmPort in
/-- The register's bytes are the counter block advanced `i` times. -/
theorem leBytes_ctrReg (v : BitVec 128) (ivb : List (BitVec 8)) (hl : ivb.length = 16)
    (hv : leBytes 16 v = ivb) (i : Nat) :
    leBytes 16 (ctrReg v (ctr0 v + BitVec.ofNat 32 i)) =
      bytesOfBlock (incN i (blockOfBytes ivb)) := by
  have hb : ∀ j, j < 16 → (blockOfBytes ivb).extractLsb' (8 * j) 8 =
      v.extractLsb' (8 * (15 - j)) 8 := by
    intro j hj
    rw [show (blockOfBytes ivb).extractLsb' (8 * j) 8 = byte (blockOfBytes ivb) j from rfl,
      blockOfBytes_byte ivb hl j hj]
    subst hv
    simp [leBytes]
  have hbit : ∀ k, k < 128 → (blockOfBytes ivb).getLsbD k =
      v.getLsbD (8 * (15 - k / 8) + k % 8) := by
    intro k hk
    have := congrArg (fun x => x.getLsbD (k % 8)) (hb (k / 8) (by omega))
    simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt k (by decide : 0 < 8), decide_true,
      Bool.true_and, show 8 * (k / 8) + k % 8 = k by omega] at this
    exact this
  have c0 : (blockOfBytes ivb).extractLsb' 0 32 = ctr0 v := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, hbit k (by omega)]
    unfold ctr0 bswap32
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    interval_cases k <;> rfl
  rw [incN_split, c0]
  apply List.ext_getElem (by simp [leBytes, bytesOfBlock])
  intro j h1 h2
  have hj : j < 16 := by simpa [leBytes] using h1
  simp only [leBytes, bytesOfBlock, List.getElem_map, List.getElem_range]
  unfold ctrReg setTop
  generalize ctr0 v + BitVec.ofNat 32 i = w
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h : j < 12
  · have a : 8 * j + k < 96 := by omega
    have b : ¬ 8 * (15 - j) + k < 32 := by omega
    have c : 8 * (15 - j) + k - 32 < 96 := by omega
    simp only [a, b, c, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add,
      cond_true, cond_false, if_true, if_false]
    rw [hbit _ (by omega)]
    congr 1; omega
  · have a : ¬ 8 * j + k < 96 := by omega
    have b : 8 * (15 - j) + k < 32 := by omega
    simp only [a, b, if_true, if_false, cond_true, cond_false, decide_true, decide_false]
    have e : 8 * j + k - 96 = 8 * (j - 12) + k := by omega
    have e2 : 8 * (15 - j) + k = 8 * (3 - (j - 12)) + k := by omega
    rw [e, e2]
    unfold bswap32
    have : j - 12 < 4 := by omega
    generalize j - 12 = q at this ⊢
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    interval_cases q <;> interval_cases k <;> rfl

end AesGcmDebian.Ctr

end
end

section
section
/-! # Instruction lemmas of `aes_v8_ctr32_encrypt_blocks` not in the shared files -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Ctr
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- A `W` register value. -/
abbrev w32 (a : BitVec 32) : BitVec 64 := a.zeroExtend 64

theorem tr_w32 (a : BitVec 32) : (w32 a).truncate 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [w32, BitVec.truncate_eq_setWidth, hi, show i < 64 by omega]

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_subs32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS (.gpr d) (.gpr d) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d ((AddWithCarry32 ((r d).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).1.zeroExtend 64))
        sp (AddWithCarry32 ((r d).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd]

theorem ex_ldr_post_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead sp 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 sp)) (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrw (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr a) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (w32 (m.read32 (r n + off)))) sp ps m v := by
  simp [execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hc, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg, w32]

theorem ex_subw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 ((r n).truncate 32 - (imm.zeroExtend 64).truncate 32)))
        sp ps m v := by
  have key : ∀ x y : BitVec 32, (AddWithCarry32 x (~~~y) true).1 = x - y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_sub, BitVec.toNat_not]
    have := y.isLt; have := x.isLt
    omega
  rw [← key]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, hn, w32]

theorem ex_addw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 ((r n).truncate 32 + (imm.zeroExtend 64).truncate 32)))
        sp ps m v := by
  have key : ∀ x y : BitVec 32, (AddWithCarry32 x y false).1 = x + y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_add, Nat.add_comm]
  rw [← key]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, hn, w32]

theorem ex_movw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 ((r n).truncate 32))) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg,
    State.readReg32, shiftVal, shift32, hd, hn, w32]

theorem ex_cselz (c : CondCode) (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then 0#64 else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hk, h]

theorem ex_rev32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 (bswap32 ((r n).truncate 32)))) sp ps m v := by
  have key : ∀ x : BitVec 64, ((rev32_64 x).truncate 32) = bswap32 (x.truncate 32) := by
    intro x
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold rev32_64 bswap32
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    interval_cases i <;> simp
  have e : bswap32 ((r n).truncate 32) =
      (rev32_64 (((r n).truncate 32).zeroExtend 64)).truncate 32 := by
    rw [key]; exact (congrArg bswap32 (tr_w32 _)).symm
  rw [e]
  simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, hn, w32]

/-- `MOV Vd.16B, Vn.16B`. -/
theorem ex_vmov (d n : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 n 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n)) := by
  have e : v n ||| v n = v n := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  rw [← mkS_advancePC, ← mkS_writeV]
  exact congrArg (fun x => ((mkS s0 pc r sp ps m v).writeVReg128 d x).advancePC) e

/-- `INS Vd.S[3], Wn`. -/
theorem ex_ins3 (n d : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.simdInsDup true false 0x1c#5 0x3#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (setTop (v d) ((r n).truncate 32))) := by
  have key : ∀ (o : BitVec 128) (x : BitVec 64),
      (o &&& ~~~(((1#128 <<< 32) - 1#128) <<< (3 * 32))) |||
        ((x.zeroExtend 128) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32) =
      setTop o (x.truncate 32) := by
    intro o x
    unfold setTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  rw [← mkS_advancePC, ← mkS_writeV, ← key]
  have h : Reg.fromZRBits n = .gpr n := by simp [Reg.fromZRBits, hn]
  simp [execInstWithSvc, h, hn]

theorem ex_ld1_1_postr (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) true k t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + r k)) sp ps m (upd v t (m.read128 (r n))) := by
  have e : (k == 31#5) = false := by simpa using hk
  have h : Reg.fromZRBits k = .gpr k := by simp [Reg.fromZRBits, hk]
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hk, hc, h]

theorem ex_subs64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr d) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r d - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r d) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd]

theorem ex_adds64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADDS (.gpr d) (.gpr d) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r d + imm.zeroExtend 64)) sp
        (AddWithCarry64 (r d) (imm.zeroExtend 64) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

end exec

/-! ## Flags -/

theorem cc_cmp (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, c_eq]
  by_cases h : y.toNat ≤ x.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem cs_cmp (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, c_eq]

theorem ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : x.toNat ≤ y.toNat
    · rw [decide_eq_false h, decide_eq_true h2, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_false h2, decide_eq_true (by omega)]; rfl

theorem eq_cmp (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, res_eq]

/-- `ADDS`' zero flag. -/
theorem eq_adds : ∀ k < 3,
    ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 k - 3#64) 3#64 false).2 = decide (k = 0) := by
  decide +kernel

/-- The round counter: `subs w6, w6, #2; b.gt`. -/
theorem subs_w : ∀ c ∈ [2, 4, 6, 8],
    (AddWithCarry32 (BitVec.ofNat 32 c) (~~~(2#32)) true).1 = BitVec.ofNat 32 (c - 2) ∧
    ConditionHolds .GT (AddWithCarry32 (BitVec.ofNat 32 c) (~~~(2#32)) true).2 = decide (2 < c) := by
  decide +kernel

end AesGcmDebianAll.Ctr32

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

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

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
end

section
section
/-! Code slice and fetch lemmas of `aes_v8_ctr32_encrypt_blocks` (generated). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

def words : List (BitVec 32) := [
0xd503245f#32,
  0xa9bf7bfd#32,
  0x910003fd#32,
  0xb940f065#32,
  0xb9400c88#32,
  0x4c407880#32,
  0x4c40a870#32,
  0x510010a5#32,
  0xd280020c#32,
  0xf100085f#32,
  0x8b051067#32,
  0x510008a5#32,
  0x4cdfa8f4#32,
  0x4cdfa8f6#32,
  0x4c4078e7#32,
  0x91008067#32,
  0x2a0503e6#32,
  0x9a8c33ec#32,
  0x5ac00908#32,
  0x4ea01c01#32,
  0x1100050a#32,
  0x4ea01c12#32,
  0x11000908#32,
  0x4ea01c06#32,
  0x5ac0094a#32,
  0x4e1c1d41#32,
  0x54001dc9#32,
  0x5ac0090c#32,
  0xd1000c42#32,
  0x4e1c1d92#32,
  0xf100805f#32,
  0x540012a3#32,
  0x1100050d#32,
  0x1100090e#32,
  0x4ea01c18#32,
  0x5ac009ad#32,
  0x4ea01c19#32,
  0x5ac009ce#32,
  0x4e1c1db8#32,
  0xd1000842#32,
  0x4e1c1dd9#32,
  0x11000908#32,
  0x14000002#32,
  0xd503201f#32,
  0x4e284a00#32,
  0x4e286800#32,
  0x4e284a01#32,
  0x4e286821#32,
  0x4e284a12#32,
  0x4e286a52#32,
  0x4e284a18#32,
  0x4e286b18#32,
  0x4e284a19#32,
  0x4e286b39#32,
  0x4cdf78f0#32,
  0x710008c6#32,
  0x4e284a20#32,
  0x4e286800#32,
  0x4e284a21#32,
  0x4e286821#32,
  0x4e284a32#32,
  0x4e286a52#32,
  0x4e284a38#32,
  0x4e286b18#32,
  0x4e284a39#32,
  0x4e286b39#32,
  0x4cdf78f1#32,
  0x54fffd2c#32,
  0xaa0303e7#32,
  0x4e284a00#32,
  0x4e286800#32,
  0x4e284a01#32,
  0x4e286821#32,
  0x4e284a12#32,
  0x4e286a52#32,
  0x4e284a18#32,
  0x4e286b18#32,
  0x4e284a19#32,
  0x4e286b39#32,
  0x4cdf78f0#32,
  0x4e284a20#32,
  0x4e286800#32,
  0x4e284a21#32,
  0x4e286821#32,
  0x4e284a32#32,
  0x4e286a52#32,
  0x4e284a38#32,
  0x4e286b18#32,
  0x4e284a39#32,
  0x4e286b39#32,
  0x4cdf78f1#32,
  0x4e284a80#32,
  0x4e286800#32,
  0x11000509#32,
  0x1100090a#32,
  0x4e284a81#32,
  0x4e286821#32,
  0x11000d0c#32,
  0x1100110d#32,
  0x4e284a92#32,
  0x4e286a52#32,
  0x1100150e#32,
  0x5ac00929#32,
  0x4e284a98#32,
  0x4e286b18#32,
  0x5ac0094a#32,
  0x5ac0098c#32,
  0x4e284a99#32,
  0x4e286b39#32,
  0x5ac009ad#32,
  0x5ac009ce#32,
  0x4e284aa0#32,
  0x4e286800#32,
  0x4e284aa1#32,
  0x4e286821#32,
  0x4e284ab2#32,
  0x4e286a52#32,
  0x4e284ab8#32,
  0x4e286b18#32,
  0x4e284ab9#32,
  0x4e286b39#32,
  0x4e284ac0#32,
  0x4e286800#32,
  0x4cdf7002#32,
  0x4e284ac1#32,
  0x4e286821#32,
  0x4cdf7003#32,
  0x4e284ad2#32,
  0x4e286a52#32,
  0x4cdf7013#32,
  0x4e284ad8#32,
  0x4e286b18#32,
  0x4cdf701a#32,
  0x4e284ad9#32,
  0x4e286b39#32,
  0x4cdf701b#32,
  0x4e284ae0#32,
  0x6e271c42#32,
  0x4e284ae1#32,
  0x6e271c63#32,
  0x4e284af2#32,
  0x6e271e73#32,
  0x4e284af8#32,
  0x6e271f5a#32,
  0x4e284af9#32,
  0x6e271f7b#32,
  0x6e201c42#32,
  0x4ea61cc0#32,
  0x6e211c63#32,
  0x4ea61cc1#32,
  0x6e321e73#32,
  0x4ea61cd2#32,
  0x6e381f5a#32,
  0x4ea61cd8#32,
  0x6e391f7b#32,
  0x4ea61cd9#32,
  0x4c9f7022#32,
  0x4e1c1d20#32,
  0x4c9f7023#32,
  0x4e1c1d41#32,
  0x4c9f7033#32,
  0x4e1c1d92#32,
  0x4c9f703a#32,
  0x4e1c1db8#32,
  0x4c9f703b#32,
  0x4e1c1dd9#32,
  0x2a0503e6#32,
  0xb40011a2#32,
  0x11001508#32,
  0xf1001442#32,
  0x54fff042#32,
  0x91001442#32,
  0x51001508#32,
  0xf100085f#32,
  0xd280020c#32,
  0x9a8c33ec#32,
  0x54000b09#32,
  0xd1000c42#32,
  0x11000d08#32,
  0x14000001#32,
  0x4e284a00#32,
  0x4e286800#32,
  0x4e284a01#32,
  0x4e286821#32,
  0x4e284a12#32,
  0x4e286a52#32,
  0x4cdf78f0#32,
  0x710008c6#32,
  0x4e284a20#32,
  0x4e286800#32,
  0x4e284a21#32,
  0x4e286821#32,
  0x4e284a32#32,
  0x4e286a52#32,
  0x4cdf78f1#32,
  0x54fffe2c#32,
  0x4e284a00#32,
  0x4e286804#32,
  0x4e284a01#32,
  0x4e286825#32,
  0x4cdf7002#32,
  0x4ea61cc0#32,
  0x4e284a12#32,
  0x4e286a52#32,
  0x4cdf7003#32,
  0x4ea61cc1#32,
  0x4e284a24#32,
  0x4e286884#32,
  0x4e284a25#32,
  0x4e2868a5#32,
  0x4cdf7013#32,
  0xaa0303e7#32,
  0x4e284a32#32,
  0x4e286a51#32,
  0x4ea61cd2#32,
  0x11000509#32,
  0x4e284a84#32,
  0x4e286884#32,
  0x4e284a85#32,
  0x4e2868a5#32,
  0x6e271c42#32,
  0x1100090a#32,
  0x4e284a91#32,
  0x4e286a31#32,
  0x6e271c63#32,
  0x11000d08#32,
  0x4e284aa4#32,
  0x4e286884#32,
  0x4e284aa5#32,
  0x4e2868a5#32,
  0x6e271e73#32,
  0x5ac00929#32,
  0x4e284ab1#32,
  0x4e286a31#32,
  0x4e1c1d20#32,
  0x5ac0094a#32,
  0x4e284ac4#32,
  0x4e286884#32,
  0x4e284ac5#32,
  0x4e2868a5#32,
  0x4e1c1d41#32,
  0x5ac0090c#32,
  0x4e284ad1#32,
  0x4e286a31#32,
  0x4e1c1d92#32,
  0xf1000c42#32,
  0x4e284ae4#32,
  0x4e284ae5#32,
  0x4e284af1#32,
  0x6e241c42#32,
  0x4cdf78f0#32,
  0x4c9f7022#32,
  0x6e251c63#32,
  0x2a0503e6#32,
  0x4c9f7023#32,
  0x6e311e73#32,
  0x4cdf78f1#32,
  0x4c9f7033#32,
  0x54fff642#32,
  0xb1000c42#32,
  0x54000600#32,
  0xf100045f#32,
  0xd280020c#32,
  0x9a8c03ec#32,
  0x4e284a00#32,
  0x4e286800#32,
  0x4e284a01#32,
  0x4e286821#32,
  0x4cdf78f0#32,
  0x710008c6#32,
  0x4e284a20#32,
  0x4e286800#32,
  0x4e284a21#32,
  0x4e286821#32,
  0x4cdf78f1#32,
  0x54fffeac#32,
  0x4e284a00#32,
  0x4e286800#32,
  0x4e284a01#32,
  0x4e286821#32,
  0x4e284a20#32,
  0x4e286800#32,
  0x4e284a21#32,
  0x4e286821#32,
  0x4ccc7002#32,
  0x4e284a80#32,
  0x4e286800#32,
  0x4e284a81#32,
  0x4e286821#32,
  0x4c407003#32,
  0x4e284aa0#32,
  0x4e286800#32,
  0x4e284aa1#32,
  0x4e286821#32,
  0x6e271c42#32,
  0x4e284ac0#32,
  0x4e286800#32,
  0x4e284ac1#32,
  0x4e286821#32,
  0x6e271c63#32,
  0x4e284ae0#32,
  0x4e284ae1#32,
  0xf100045f#32,
  0x6e201c42#32,
  0x6e211c63#32,
  0x4c9f7022#32,
  0x54000040#32,
  0x4c007023#32,
  0xf84107fd#32,
  0xd65f03c0#32,
  0xd503201f#32,
  0xd503201f#32]

theorem sl : Slice 7872 words := by
  unfold Slice words; decide +kernel

theorem nr0 : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < 7872 ∨ 7872 + 1248 ≤ r.off)) = true := by
  unfold opensslDebianAesGcmAllText; decide +kernel

theorem f7872 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7872) = some (Arm64.Instr.hint 0x22#7) :=
  fetch_slice hP hCL sl 0 7872 (w := 0xd503245f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7876 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7876) = some (Arm64.Instr.stp   (Arm64.RegWidth.W64)   (Arm64.Reg.gpr 0x1d#5)   (Arm64.Reg.gpr 0x1e#5)   (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xfffffffffffffff0#64)) :=
  fetch_slice hP hCL sl 1 7876 (w := 0xa9bf7bfd#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7880 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7880) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fetch_slice hP hCL sl 2 7880 (w := 0x910003fd#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7884 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7884) = some (Arm64.Instr.ldr   (Arm64.RegWidth.W32)   (Arm64.MemWidth.W32)   false   (Arm64.Reg.gpr 0x05#5)   (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000f0#64)) :=
  fetch_slice hP hCL sl 3 7884 (w := 0xb940f065#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7888 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7888) = some (Arm64.Instr.ldr   (Arm64.RegWidth.W32)   (Arm64.MemWidth.W32)   false   (Arm64.Reg.gpr 0x08#5)   (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x000000000000000c#64)) :=
  fetch_slice hP hCL sl 4 7888 (w := 0xb9400c88#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7892 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7892) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x04#5) false 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 5 7892 (w := 0x4c407880#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7896 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7896) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 2 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl 6 7896 (w := 0x4c40a870#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7900 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7900) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUB)   (Arm64.Reg.gpr 0x05#5)   (Arm64.Reg.gpr 0x05#5)   0x004#12   false) :=
  fetch_slice hP hCL sl 7 7900 (w := 0x510010a5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7904 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7904) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0010#16 0) :=
  fetch_slice hP hCL sl 8 7904 (w := 0xd280020c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7908 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7908) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x002#12 false) :=
  fetch_slice hP hCL sl 9 7908 (w := 0xf100085f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7912 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7912) = some (Arm64.Instr.addSubShift   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x07#5)   (Arm64.Reg.gpr 0x03#5)   (Arm64.Reg.gpr 0x05#5)   (Arm64.ShiftType.LSL)   4) :=
  fetch_slice hP hCL sl 10 7912 (w := 0x8b051067#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7916 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7916) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUB)   (Arm64.Reg.gpr 0x05#5)   (Arm64.Reg.gpr 0x05#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 11 7916 (w := 0x510008a5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7920 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7920) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 2 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x14#5) :=
  fetch_slice hP hCL sl 12 7920 (w := 0x4cdfa8f4#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7924 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7924) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 2 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x16#5) :=
  fetch_slice hP hCL sl 13 7924 (w := 0x4cdfa8f6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7928 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7928) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) false 0x00#5 0x07#5) :=
  fetch_slice hP hCL sl 14 7928 (w := 0x4c4078e7#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7932 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7932) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x07#5)   (Arm64.Reg.gpr 0x03#5)   0x020#12   false) :=
  fetch_slice hP hCL sl 15 7932 (w := 0x91008067#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7936 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7936) = some (Arm64.Instr.logicalShift   (Arm64.RegWidth.W32)   (Arm64.LogicalOp.ORR)   (Arm64.Reg.gpr 0x06#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x05#5)   (Arm64.ShiftType.LSL)   0) :=
  fetch_slice hP hCL sl 16 7936 (w := 0x2a0503e6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7940 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7940) = some (Arm64.Instr.condSelect   (Arm64.RegWidth.W64)   (Arm64.CondSelectOp.CSEL)   (Arm64.Reg.gpr 0x0c#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x0c#5)   (Arm64.CondCode.CC)) :=
  fetch_slice hP hCL sl 17 7940 (w := 0x9a8c33ec#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7944 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7944) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5)) :=
  fetch_slice hP hCL sl 18 7944 (w := 0x5ac00908#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7948 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7948) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl 19 7948 (w := 0x4ea01c01#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7952 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7952) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x0a#5)   (Arm64.Reg.gpr 0x08#5)   0x001#12   false) :=
  fetch_slice hP hCL sl 20 7952 (w := 0x1100050a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7956 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7956) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl 21 7956 (w := 0x4ea01c12#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7960 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7960) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x08#5)   (Arm64.Reg.gpr 0x08#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 22 7960 (w := 0x11000908#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7964 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7964) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x06#5) :=
  fetch_slice hP hCL sl 23 7964 (w := 0x4ea01c06#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7968 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7968) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5)) :=
  fetch_slice hP hCL sl 24 7968 (w := 0x5ac0094a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7972 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7972) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0a#5 0x01#5) :=
  fetch_slice hP hCL sl 25 7972 (w := 0x4e1c1d41#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7976 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7976) = some (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x00000000000003b8#64) :=
  fetch_slice hP hCL sl 26 7976 (w := 0x54001dc9#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7980 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7980) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x08#5)) :=
  fetch_slice hP hCL sl 27 7980 (w := 0x5ac0090c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7984 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7984) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.SUB)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x003#12   false) :=
  fetch_slice hP hCL sl 28 7984 (w := 0xd1000c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7988 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7988) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0c#5 0x12#5) :=
  fetch_slice hP hCL sl 29 7988 (w := 0x4e1c1d92#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7992 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7992) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x020#12 false) :=
  fetch_slice hP hCL sl 30 7992 (w := 0xf100805f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f7996 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7996) = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000254#64) :=
  fetch_slice hP hCL sl 31 7996 (w := 0x540012a3#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8000 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8000) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x0d#5)   (Arm64.Reg.gpr 0x08#5)   0x001#12   false) :=
  fetch_slice hP hCL sl 32 8000 (w := 0x1100050d#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8004 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8004) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x0e#5)   (Arm64.Reg.gpr 0x08#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 33 8004 (w := 0x1100090e#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8008 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8008) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x18#5) :=
  fetch_slice hP hCL sl 34 8008 (w := 0x4ea01c18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8012 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8012) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fetch_slice hP hCL sl 35 8012 (w := 0x5ac009ad#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8016 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8016) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x19#5) :=
  fetch_slice hP hCL sl 36 8016 (w := 0x4ea01c19#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8020 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8020) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5)) :=
  fetch_slice hP hCL sl 37 8020 (w := 0x5ac009ce#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8024 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8024) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0d#5 0x18#5) :=
  fetch_slice hP hCL sl 38 8024 (w := 0x4e1c1db8#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8028 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8028) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.SUB)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 39 8028 (w := 0xd1000842#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8032 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8032) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0e#5 0x19#5) :=
  fetch_slice hP hCL sl 40 8032 (w := 0x4e1c1dd9#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8036 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8036) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x08#5)   (Arm64.Reg.gpr 0x08#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 41 8036 (w := 0x11000908#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8040 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8040) = some (Arm64.Instr.b 0x0000000000000008#64) :=
  fetch_slice hP hCL sl 42 8040 (w := 0x14000002#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8048 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8048) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl 44 8048 (w := 0x4e284a00#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8052 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8052) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 45 8052 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8056 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8056) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x10#5) :=
  fetch_slice hP hCL sl 46 8056 (w := 0x4e284a01#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8060 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8060) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 47 8060 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8064 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8064) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x10#5) :=
  fetch_slice hP hCL sl 48 8064 (w := 0x4e284a12#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8068 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8068) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 49 8068 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8072 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8072) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x10#5) :=
  fetch_slice hP hCL sl 50 8072 (w := 0x4e284a18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8076 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8076) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fetch_slice hP hCL sl 51 8076 (w := 0x4e286b18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8080 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8080) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x10#5) :=
  fetch_slice hP hCL sl 52 8080 (w := 0x4e284a19#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8084 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8084) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fetch_slice hP hCL sl 53 8084 (w := 0x4e286b39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8088 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8088) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x10#5) :=
  fetch_slice hP hCL sl 54 8088 (w := 0x4cdf78f0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8092 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8092) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUBS)   (Arm64.Reg.gpr 0x06#5)   (Arm64.Reg.gpr 0x06#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 55 8092 (w := 0x710008c6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8096 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8096) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl 56 8096 (w := 0x4e284a20#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8100 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8100) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 57 8100 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8104 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8104) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x11#5) :=
  fetch_slice hP hCL sl 58 8104 (w := 0x4e284a21#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8108 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8108) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 59 8108 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8112 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8112) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x11#5) :=
  fetch_slice hP hCL sl 60 8112 (w := 0x4e284a32#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8116 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8116) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 61 8116 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8120 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8120) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x11#5) :=
  fetch_slice hP hCL sl 62 8120 (w := 0x4e284a38#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8124 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8124) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fetch_slice hP hCL sl 63 8124 (w := 0x4e286b18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8128 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8128) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x11#5) :=
  fetch_slice hP hCL sl 64 8128 (w := 0x4e284a39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8132 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8132) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fetch_slice hP hCL sl 65 8132 (w := 0x4e286b39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8136 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8136) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x11#5) :=
  fetch_slice hP hCL sl 66 8136 (w := 0x4cdf78f1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8140 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8140) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0xffffffffffffffa4#64) :=
  fetch_slice hP hCL sl 67 8140 (w := 0x54fffd2c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8144 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8144) = some (Arm64.Instr.logicalShift   (Arm64.RegWidth.W64)   (Arm64.LogicalOp.ORR)   (Arm64.Reg.gpr 0x07#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x03#5)   (Arm64.ShiftType.LSL)   0) :=
  fetch_slice hP hCL sl 68 8144 (w := 0xaa0303e7#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8148 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8148) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl 69 8148 (w := 0x4e284a00#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8152 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8152) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 70 8152 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8156 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8156) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x10#5) :=
  fetch_slice hP hCL sl 71 8156 (w := 0x4e284a01#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8160 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8160) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 72 8160 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8164 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8164) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x10#5) :=
  fetch_slice hP hCL sl 73 8164 (w := 0x4e284a12#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8168 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8168) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 74 8168 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8172 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8172) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x10#5) :=
  fetch_slice hP hCL sl 75 8172 (w := 0x4e284a18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8176 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8176) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fetch_slice hP hCL sl 76 8176 (w := 0x4e286b18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8180 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8180) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x10#5) :=
  fetch_slice hP hCL sl 77 8180 (w := 0x4e284a19#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8184 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8184) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fetch_slice hP hCL sl 78 8184 (w := 0x4e286b39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8188 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8188) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x10#5) :=
  fetch_slice hP hCL sl 79 8188 (w := 0x4cdf78f0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8192 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8192) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl 80 8192 (w := 0x4e284a20#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8196 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8196) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 81 8196 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8200 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8200) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x11#5) :=
  fetch_slice hP hCL sl 82 8200 (w := 0x4e284a21#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8204 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8204) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 83 8204 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8208 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8208) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x11#5) :=
  fetch_slice hP hCL sl 84 8208 (w := 0x4e284a32#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8212 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8212) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 85 8212 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8216 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8216) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x11#5) :=
  fetch_slice hP hCL sl 86 8216 (w := 0x4e284a38#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8220 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8220) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fetch_slice hP hCL sl 87 8220 (w := 0x4e286b18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8224 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8224) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x11#5) :=
  fetch_slice hP hCL sl 88 8224 (w := 0x4e284a39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8228 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8228) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fetch_slice hP hCL sl 89 8228 (w := 0x4e286b39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8232 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8232) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x11#5) :=
  fetch_slice hP hCL sl 90 8232 (w := 0x4cdf78f1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8236 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8236) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) :=
  fetch_slice hP hCL sl 91 8236 (w := 0x4e284a80#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8240 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8240) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 92 8240 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8244 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8244) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x09#5)   (Arm64.Reg.gpr 0x08#5)   0x001#12   false) :=
  fetch_slice hP hCL sl 93 8244 (w := 0x11000509#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8248 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8248) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x0a#5)   (Arm64.Reg.gpr 0x08#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 94 8248 (w := 0x1100090a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8252 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8252) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) :=
  fetch_slice hP hCL sl 95 8252 (w := 0x4e284a81#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8256 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8256) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 96 8256 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8260 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8260) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x0c#5)   (Arm64.Reg.gpr 0x08#5)   0x003#12   false) :=
  fetch_slice hP hCL sl 97 8260 (w := 0x11000d0c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8264 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8264) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x0d#5)   (Arm64.Reg.gpr 0x08#5)   0x004#12   false) :=
  fetch_slice hP hCL sl 98 8264 (w := 0x1100110d#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8268 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8268) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x14#5) :=
  fetch_slice hP hCL sl 99 8268 (w := 0x4e284a92#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8272 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8272) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 100 8272 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8276 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8276) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x0e#5)   (Arm64.Reg.gpr 0x08#5)   0x005#12   false) :=
  fetch_slice hP hCL sl 101 8276 (w := 0x1100150e#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8280 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8280) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5)) :=
  fetch_slice hP hCL sl 102 8280 (w := 0x5ac00929#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8284 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8284) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x14#5) :=
  fetch_slice hP hCL sl 103 8284 (w := 0x4e284a98#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8288 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8288) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fetch_slice hP hCL sl 104 8288 (w := 0x4e286b18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8292 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8292) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5)) :=
  fetch_slice hP hCL sl 105 8292 (w := 0x5ac0094a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8296 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8296) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5)) :=
  fetch_slice hP hCL sl 106 8296 (w := 0x5ac0098c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8300 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8300) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x14#5) :=
  fetch_slice hP hCL sl 107 8300 (w := 0x4e284a99#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8304 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8304) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fetch_slice hP hCL sl 108 8304 (w := 0x4e286b39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8308 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8308) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fetch_slice hP hCL sl 109 8308 (w := 0x5ac009ad#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8312 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8312) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5)) :=
  fetch_slice hP hCL sl 110 8312 (w := 0x5ac009ce#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8316 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8316) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) :=
  fetch_slice hP hCL sl 111 8316 (w := 0x4e284aa0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8320 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8320) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 112 8320 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8324 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8324) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) :=
  fetch_slice hP hCL sl 113 8324 (w := 0x4e284aa1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8328 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8328) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 114 8328 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8332 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8332) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x15#5) :=
  fetch_slice hP hCL sl 115 8332 (w := 0x4e284ab2#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8336 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8336) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 116 8336 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8340 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8340) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x15#5) :=
  fetch_slice hP hCL sl 117 8340 (w := 0x4e284ab8#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8344 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8344) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fetch_slice hP hCL sl 118 8344 (w := 0x4e286b18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8348 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8348) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x15#5) :=
  fetch_slice hP hCL sl 119 8348 (w := 0x4e284ab9#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8352 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8352) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fetch_slice hP hCL sl 120 8352 (w := 0x4e286b39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8356 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8356) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) :=
  fetch_slice hP hCL sl 121 8356 (w := 0x4e284ac0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8360 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8360) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 122 8360 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8364 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8364) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x02#5) :=
  fetch_slice hP hCL sl 123 8364 (w := 0x4cdf7002#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8368 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8368) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) :=
  fetch_slice hP hCL sl 124 8368 (w := 0x4e284ac1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8372 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8372) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 125 8372 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8376 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8376) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 126 8376 (w := 0x4cdf7003#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8380 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8380) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x16#5) :=
  fetch_slice hP hCL sl 127 8380 (w := 0x4e284ad2#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8384 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8384) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 128 8384 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8388 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8388) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x13#5) :=
  fetch_slice hP hCL sl 129 8388 (w := 0x4cdf7013#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8392 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8392) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x16#5) :=
  fetch_slice hP hCL sl 130 8392 (w := 0x4e284ad8#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8396 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8396) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fetch_slice hP hCL sl 131 8396 (w := 0x4e286b18#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8400 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8400) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x1a#5) :=
  fetch_slice hP hCL sl 132 8400 (w := 0x4cdf701a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8404 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8404) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x16#5) :=
  fetch_slice hP hCL sl 133 8404 (w := 0x4e284ad9#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8408 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8408) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fetch_slice hP hCL sl 134 8408 (w := 0x4e286b39#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8412 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8412) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x1b#5) :=
  fetch_slice hP hCL sl 135 8412 (w := 0x4cdf701b#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8416 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8416) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) :=
  fetch_slice hP hCL sl 136 8416 (w := 0x4e284ae0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8420 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8420) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl 137 8420 (w := 0x6e271c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8424 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8424) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) :=
  fetch_slice hP hCL sl 138 8424 (w := 0x4e284ae1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8428 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8428) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 139 8428 (w := 0x6e271c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8432 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8432) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x17#5) :=
  fetch_slice hP hCL sl 140 8432 (w := 0x4e284af2#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8436 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8436) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl 141 8436 (w := 0x6e271e73#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8440 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8440) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x17#5) :=
  fetch_slice hP hCL sl 142 8440 (w := 0x4e284af8#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8444 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8444) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1a#5 0x1a#5) :=
  fetch_slice hP hCL sl 143 8444 (w := 0x6e271f5a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8448 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8448) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x17#5) :=
  fetch_slice hP hCL sl 144 8448 (w := 0x4e284af9#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8452 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8452) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1b#5 0x1b#5) :=
  fetch_slice hP hCL sl 145 8452 (w := 0x6e271f7b#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8456 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8456) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl 146 8456 (w := 0x6e201c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8460 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8460) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x00#5) :=
  fetch_slice hP hCL sl 147 8460 (w := 0x4ea61cc0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8464 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8464) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 148 8464 (w := 0x6e211c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8468 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8468) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x01#5) :=
  fetch_slice hP hCL sl 149 8468 (w := 0x4ea61cc1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8472 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8472) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl 150 8472 (w := 0x6e321e73#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8476 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8476) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x12#5) :=
  fetch_slice hP hCL sl 151 8476 (w := 0x4ea61cd2#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8480 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8480) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x1a#5 0x1a#5) :=
  fetch_slice hP hCL sl 152 8480 (w := 0x6e381f5a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8484 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8484) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x18#5) :=
  fetch_slice hP hCL sl 153 8484 (w := 0x4ea61cd8#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8488 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8488) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x1b#5 0x1b#5) :=
  fetch_slice hP hCL sl 154 8488 (w := 0x6e391f7b#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8492 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8492) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x19#5) :=
  fetch_slice hP hCL sl 155 8492 (w := 0x4ea61cd9#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8496 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8496) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x02#5) :=
  fetch_slice hP hCL sl 156 8496 (w := 0x4c9f7022#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8500 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8500) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x09#5 0x00#5) :=
  fetch_slice hP hCL sl 157 8500 (w := 0x4e1c1d20#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8504 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8504) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 158 8504 (w := 0x4c9f7023#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8508 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8508) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0a#5 0x01#5) :=
  fetch_slice hP hCL sl 159 8508 (w := 0x4e1c1d41#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8512 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8512) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x13#5) :=
  fetch_slice hP hCL sl 160 8512 (w := 0x4c9f7033#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8516 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8516) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0c#5 0x12#5) :=
  fetch_slice hP hCL sl 161 8516 (w := 0x4e1c1d92#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8520 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8520) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x1a#5) :=
  fetch_slice hP hCL sl 162 8520 (w := 0x4c9f703a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8524 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8524) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0d#5 0x18#5) :=
  fetch_slice hP hCL sl 163 8524 (w := 0x4e1c1db8#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8528 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8528) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x1b#5) :=
  fetch_slice hP hCL sl 164 8528 (w := 0x4c9f703b#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8532 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8532) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0e#5 0x19#5) :=
  fetch_slice hP hCL sl 165 8532 (w := 0x4e1c1dd9#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8536 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8536) = some (Arm64.Instr.logicalShift   (Arm64.RegWidth.W32)   (Arm64.LogicalOp.ORR)   (Arm64.Reg.gpr 0x06#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x05#5)   (Arm64.ShiftType.LSL)   0) :=
  fetch_slice hP hCL sl 166 8536 (w := 0x2a0503e6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8540 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8540) = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) 0x0000000000000234#64) :=
  fetch_slice hP hCL sl 167 8540 (w := 0xb40011a2#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8544 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8544) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x08#5)   (Arm64.Reg.gpr 0x08#5)   0x005#12   false) :=
  fetch_slice hP hCL sl 168 8544 (w := 0x11001508#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8548 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8548) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.SUBS)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x005#12   false) :=
  fetch_slice hP hCL sl 169 8548 (w := 0xf1001442#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8552 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8552) = some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0xfffffffffffffe08#64) :=
  fetch_slice hP hCL sl 170 8552 (w := 0x54fff042#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8556 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8556) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x005#12   false) :=
  fetch_slice hP hCL sl 171 8556 (w := 0x91001442#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8560 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8560) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUB)   (Arm64.Reg.gpr 0x08#5)   (Arm64.Reg.gpr 0x08#5)   0x005#12   false) :=
  fetch_slice hP hCL sl 172 8560 (w := 0x51001508#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8564 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8564) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x002#12 false) :=
  fetch_slice hP hCL sl 173 8564 (w := 0xf100085f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8568 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8568) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0010#16 0) :=
  fetch_slice hP hCL sl 174 8568 (w := 0xd280020c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8572 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8572) = some (Arm64.Instr.condSelect   (Arm64.RegWidth.W64)   (Arm64.CondSelectOp.CSEL)   (Arm64.Reg.gpr 0x0c#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x0c#5)   (Arm64.CondCode.CC)) :=
  fetch_slice hP hCL sl 175 8572 (w := 0x9a8c33ec#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8576 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8576) = some (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000160#64) :=
  fetch_slice hP hCL sl 176 8576 (w := 0x54000b09#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8580 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8580) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.SUB)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x003#12   false) :=
  fetch_slice hP hCL sl 177 8580 (w := 0xd1000c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8584 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8584) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x08#5)   (Arm64.Reg.gpr 0x08#5)   0x003#12   false) :=
  fetch_slice hP hCL sl 178 8584 (w := 0x11000d08#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8588 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8588) = some (Arm64.Instr.b 0x0000000000000004#64) :=
  fetch_slice hP hCL sl 179 8588 (w := 0x14000001#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8592 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8592) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl 180 8592 (w := 0x4e284a00#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8596 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8596) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 181 8596 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8600 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8600) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x10#5) :=
  fetch_slice hP hCL sl 182 8600 (w := 0x4e284a01#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8604 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8604) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 183 8604 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8608 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8608) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x10#5) :=
  fetch_slice hP hCL sl 184 8608 (w := 0x4e284a12#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8612 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8612) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 185 8612 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8616 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8616) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x10#5) :=
  fetch_slice hP hCL sl 186 8616 (w := 0x4cdf78f0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8620 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8620) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUBS)   (Arm64.Reg.gpr 0x06#5)   (Arm64.Reg.gpr 0x06#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 187 8620 (w := 0x710008c6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8624 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8624) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl 188 8624 (w := 0x4e284a20#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8628 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8628) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 189 8628 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8632 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8632) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x11#5) :=
  fetch_slice hP hCL sl 190 8632 (w := 0x4e284a21#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8636 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8636) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 191 8636 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8640 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8640) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x11#5) :=
  fetch_slice hP hCL sl 192 8640 (w := 0x4e284a32#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8644 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8644) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 193 8644 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8648 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8648) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x11#5) :=
  fetch_slice hP hCL sl 194 8648 (w := 0x4cdf78f1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8652 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8652) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0xffffffffffffffc4#64) :=
  fetch_slice hP hCL sl 195 8652 (w := 0x54fffe2c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8656 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8656) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl 196 8656 (w := 0x4e284a00#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8660 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8660) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x00#5) :=
  fetch_slice hP hCL sl 197 8660 (w := 0x4e286804#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8664 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8664) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x10#5) :=
  fetch_slice hP hCL sl 198 8664 (w := 0x4e284a01#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8668 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8668) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x01#5) :=
  fetch_slice hP hCL sl 199 8668 (w := 0x4e286825#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8672 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8672) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x02#5) :=
  fetch_slice hP hCL sl 200 8672 (w := 0x4cdf7002#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8676 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8676) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x00#5) :=
  fetch_slice hP hCL sl 201 8676 (w := 0x4ea61cc0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8680 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8680) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x10#5) :=
  fetch_slice hP hCL sl 202 8680 (w := 0x4e284a12#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8684 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8684) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 203 8684 (w := 0x4e286a52#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8688 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8688) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 204 8688 (w := 0x4cdf7003#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8692 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8692) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x01#5) :=
  fetch_slice hP hCL sl 205 8692 (w := 0x4ea61cc1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8696 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8696) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x11#5) :=
  fetch_slice hP hCL sl 206 8696 (w := 0x4e284a24#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8700 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8700) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 207 8700 (w := 0x4e286884#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8704 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8704) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x11#5) :=
  fetch_slice hP hCL sl 208 8704 (w := 0x4e284a25#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8708 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8708) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl 209 8708 (w := 0x4e2868a5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8712 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8712) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x13#5) :=
  fetch_slice hP hCL sl 210 8712 (w := 0x4cdf7013#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8716 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8716) = some (Arm64.Instr.logicalShift   (Arm64.RegWidth.W64)   (Arm64.LogicalOp.ORR)   (Arm64.Reg.gpr 0x07#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x03#5)   (Arm64.ShiftType.LSL)   0) :=
  fetch_slice hP hCL sl 211 8716 (w := 0xaa0303e7#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8720 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8720) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x12#5 0x11#5) :=
  fetch_slice hP hCL sl 212 8720 (w := 0x4e284a32#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8724 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8724) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x11#5 0x12#5) :=
  fetch_slice hP hCL sl 213 8724 (w := 0x4e286a51#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8728 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8728) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x12#5) :=
  fetch_slice hP hCL sl 214 8728 (w := 0x4ea61cd2#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8732 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8732) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x09#5)   (Arm64.Reg.gpr 0x08#5)   0x001#12   false) :=
  fetch_slice hP hCL sl 215 8732 (w := 0x11000509#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8736 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8736) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x14#5) :=
  fetch_slice hP hCL sl 216 8736 (w := 0x4e284a84#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8740 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8740) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 217 8740 (w := 0x4e286884#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8744 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8744) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x14#5) :=
  fetch_slice hP hCL sl 218 8744 (w := 0x4e284a85#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8748 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8748) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl 219 8748 (w := 0x4e2868a5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8752 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8752) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl 220 8752 (w := 0x6e271c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8756 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8756) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x0a#5)   (Arm64.Reg.gpr 0x08#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 221 8756 (w := 0x1100090a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8760 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8760) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x11#5 0x14#5) :=
  fetch_slice hP hCL sl 222 8760 (w := 0x4e284a91#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8764 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8764) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl 223 8764 (w := 0x4e286a31#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8768 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8768) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 224 8768 (w := 0x6e271c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8772 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8772) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x08#5)   (Arm64.Reg.gpr 0x08#5)   0x003#12   false) :=
  fetch_slice hP hCL sl 225 8772 (w := 0x11000d08#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8776 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8776) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x15#5) :=
  fetch_slice hP hCL sl 226 8776 (w := 0x4e284aa4#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8780 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8780) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 227 8780 (w := 0x4e286884#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8784 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8784) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x15#5) :=
  fetch_slice hP hCL sl 228 8784 (w := 0x4e284aa5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8788 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8788) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl 229 8788 (w := 0x4e2868a5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8792 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8792) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl 230 8792 (w := 0x6e271e73#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8796 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8796) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5)) :=
  fetch_slice hP hCL sl 231 8796 (w := 0x5ac00929#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8800 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8800) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x11#5 0x15#5) :=
  fetch_slice hP hCL sl 232 8800 (w := 0x4e284ab1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8804 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8804) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl 233 8804 (w := 0x4e286a31#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8808 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8808) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x09#5 0x00#5) :=
  fetch_slice hP hCL sl 234 8808 (w := 0x4e1c1d20#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8812 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8812) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5)) :=
  fetch_slice hP hCL sl 235 8812 (w := 0x5ac0094a#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8816 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8816) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x16#5) :=
  fetch_slice hP hCL sl 236 8816 (w := 0x4e284ac4#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8820 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8820) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 237 8820 (w := 0x4e286884#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8824 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8824) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x16#5) :=
  fetch_slice hP hCL sl 238 8824 (w := 0x4e284ac5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8828 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8828) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl 239 8828 (w := 0x4e2868a5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8832 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8832) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0a#5 0x01#5) :=
  fetch_slice hP hCL sl 240 8832 (w := 0x4e1c1d41#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8836 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8836) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x08#5)) :=
  fetch_slice hP hCL sl 241 8836 (w := 0x5ac0090c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8840 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8840) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x11#5 0x16#5) :=
  fetch_slice hP hCL sl 242 8840 (w := 0x4e284ad1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8844 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8844) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl 243 8844 (w := 0x4e286a31#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8848 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8848) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0c#5 0x12#5) :=
  fetch_slice hP hCL sl 244 8848 (w := 0x4e1c1d92#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8852 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8852) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.SUBS)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x003#12   false) :=
  fetch_slice hP hCL sl 245 8852 (w := 0xf1000c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8856 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8856) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x17#5) :=
  fetch_slice hP hCL sl 246 8856 (w := 0x4e284ae4#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8860 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8860) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x17#5) :=
  fetch_slice hP hCL sl 247 8860 (w := 0x4e284ae5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8864 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8864) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x11#5 0x17#5) :=
  fetch_slice hP hCL sl 248 8864 (w := 0x4e284af1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8868 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8868) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl 249 8868 (w := 0x6e241c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8872 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8872) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x10#5) :=
  fetch_slice hP hCL sl 250 8872 (w := 0x4cdf78f0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8876 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8876) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x02#5) :=
  fetch_slice hP hCL sl 251 8876 (w := 0x4c9f7022#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8880 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8880) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 252 8880 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8884 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8884) = some (Arm64.Instr.logicalShift   (Arm64.RegWidth.W32)   (Arm64.LogicalOp.ORR)   (Arm64.Reg.gpr 0x06#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x05#5)   (Arm64.ShiftType.LSL)   0) :=
  fetch_slice hP hCL sl 253 8884 (w := 0x2a0503e6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8888 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8888) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 254 8888 (w := 0x4c9f7023#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8892 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8892) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl 255 8892 (w := 0x6e311e73#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8896 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8896) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x11#5) :=
  fetch_slice hP hCL sl 256 8896 (w := 0x4cdf78f1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8900 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8900) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x13#5) :=
  fetch_slice hP hCL sl 257 8900 (w := 0x4c9f7033#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8904 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8904) = some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0xfffffffffffffec8#64) :=
  fetch_slice hP hCL sl 258 8904 (w := 0x54fff642#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8908 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8908) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.ADDS)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x003#12   false) :=
  fetch_slice hP hCL sl 259 8908 (w := 0xb1000c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8912 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8912) = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000000c0#64) :=
  fetch_slice hP hCL sl 260 8912 (w := 0x54000600#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8916 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8916) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x001#12 false) :=
  fetch_slice hP hCL sl 261 8916 (w := 0xf100045f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8920 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8920) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0010#16 0) :=
  fetch_slice hP hCL sl 262 8920 (w := 0xd280020c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8924 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8924) = some (Arm64.Instr.condSelect   (Arm64.RegWidth.W64)   (Arm64.CondSelectOp.CSEL)   (Arm64.Reg.gpr 0x0c#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x0c#5)   (Arm64.CondCode.EQ)) :=
  fetch_slice hP hCL sl 263 8924 (w := 0x9a8c03ec#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8928 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8928) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl 264 8928 (w := 0x4e284a00#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8932 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8932) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 265 8932 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8936 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8936) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x10#5) :=
  fetch_slice hP hCL sl 266 8936 (w := 0x4e284a01#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8940 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8940) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 267 8940 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8944 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8944) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x10#5) :=
  fetch_slice hP hCL sl 268 8944 (w := 0x4cdf78f0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8948 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8948) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUBS)   (Arm64.Reg.gpr 0x06#5)   (Arm64.Reg.gpr 0x06#5)   0x002#12   false) :=
  fetch_slice hP hCL sl 269 8948 (w := 0x710008c6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8952 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8952) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl 270 8952 (w := 0x4e284a20#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8956 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8956) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 271 8956 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8960 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8960) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x11#5) :=
  fetch_slice hP hCL sl 272 8960 (w := 0x4e284a21#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8964 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8964) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 273 8964 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8968 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8968) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x11#5) :=
  fetch_slice hP hCL sl 274 8968 (w := 0x4cdf78f1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8972 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8972) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0xffffffffffffffd4#64) :=
  fetch_slice hP hCL sl 275 8972 (w := 0x54fffeac#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8976 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8976) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl 276 8976 (w := 0x4e284a00#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8980 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8980) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 277 8980 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8984 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8984) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x10#5) :=
  fetch_slice hP hCL sl 278 8984 (w := 0x4e284a01#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8988 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8988) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 279 8988 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8992 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8992) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl 280 8992 (w := 0x4e284a20#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8996 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8996) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 281 8996 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9000 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9000) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x11#5) :=
  fetch_slice hP hCL sl 282 9000 (w := 0x4e284a21#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9004 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9004) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 283 9004 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9008 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9008) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x0c#5 0x02#5) :=
  fetch_slice hP hCL sl 284 9008 (w := 0x4ccc7002#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9012 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9012) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) :=
  fetch_slice hP hCL sl 285 9012 (w := 0x4e284a80#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9016 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9016) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 286 9016 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9020 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9020) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) :=
  fetch_slice hP hCL sl 287 9020 (w := 0x4e284a81#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9024 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9024) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 288 9024 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9028 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9028) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x03#5) :=
  fetch_slice hP hCL sl 289 9028 (w := 0x4c407003#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9032 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9032) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) :=
  fetch_slice hP hCL sl 290 9032 (w := 0x4e284aa0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9036 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9036) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 291 9036 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9040 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9040) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) :=
  fetch_slice hP hCL sl 292 9040 (w := 0x4e284aa1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9044 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9044) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 293 9044 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9048 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9048) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl 294 9048 (w := 0x6e271c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9052 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9052) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) :=
  fetch_slice hP hCL sl 295 9052 (w := 0x4e284ac0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9056 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9056) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 296 9056 (w := 0x4e286800#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9060 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9060) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) :=
  fetch_slice hP hCL sl 297 9060 (w := 0x4e284ac1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9064 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9064) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 298 9064 (w := 0x4e286821#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9068 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9068) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 299 9068 (w := 0x6e271c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9072 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9072) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) :=
  fetch_slice hP hCL sl 300 9072 (w := 0x4e284ae0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9076 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9076) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) :=
  fetch_slice hP hCL sl 301 9076 (w := 0x4e284ae1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9080 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9080) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x001#12 false) :=
  fetch_slice hP hCL sl 302 9080 (w := 0xf100045f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9084 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9084) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl 303 9084 (w := 0x6e201c42#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9088 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9088) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 304 9088 (w := 0x6e211c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9092 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9092) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x02#5) :=
  fetch_slice hP hCL sl 305 9092 (w := 0x4c9f7022#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9096 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9096) = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000008#64) :=
  fetch_slice hP hCL sl 306 9096 (w := 0x54000040#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9100 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9100) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x03#5) :=
  fetch_slice hP hCL sl 307 9100 (w := 0x4c007023#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9104 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9104) = some (Arm64.Instr.ldr   (Arm64.RegWidth.W64)   (Arm64.MemWidth.X64)   false   (Arm64.Reg.gpr 0x1d#5)   (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fetch_slice hP hCL sl 308 9104 (w := 0xf84107fd#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f9108 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9108) = some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fetch_slice hP hCL sl 309 9108 (w := 0xd65f03c0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

end AesGcmDebianAll.Ctr32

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

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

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

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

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

theorem internalOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R := by
    have h1 : s0.mem ⊨ (UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl)) ∗ R := hpre
    have h2 := sat_sep_mono h1 (show UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ⊢
      ((spec cpu pl).pre x s0 ∗ roData pl) from
        SepProp.entails_iff.mpr fun _ hh => hh.1)
    exact Satisfies.of_eq h2 (by simp only [sepConj_assoc])
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩

theorem publicOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    publicOk name spec :=
  ⟨hexp, internalOk_of off hsym hmem h⟩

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

/-! ## Hooks -/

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
/-! # The AES bridge: `AESE`/`AESMC` of the semantics against FIPS 197 on byte lists

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebian.M2

open Arm64 AesGcmDebian Fips197 AesGcmPort

theorem sbox_table : ∀ y < 256,
    BitVec.ofNat 8 (aesSBoxTable[y]!).toNat = sbox (BitVec.ofNat 8 y) := by decide +kernel

theorem gfMul2_table : ∀ y < 256,
    BitVec.ofNat 8 (gfMul 2 (UInt8.ofNat y)).toNat = xtimes (BitVec.ofNat 8 y) := by decide +kernel

theorem gfMul3_table : ∀ y < 256,
    BitVec.ofNat 8 (gfMul 3 (UInt8.ofNat y)).toNat = xtimes (BitVec.ofNat 8 y) ^^^ BitVec.ofNat 8 y := by
  decide +kernel

theorem extract_or {w : Nat} (a b : BitVec w) (s n : Nat) :
    (a ||| b).extractLsb' s n = a.extractLsb' s n ||| b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem extract_xor {w : Nat} (a b : BitVec w) (s n : Nat) :
    (a ^^^ b).extractLsb' s n = a.extractLsb' s n ^^^ b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem testBit_ge8 {x : Nat} (hx : x < 256) {k : Nat} (hk : 8 ≤ k) : x.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by
    calc 256 = 2 ^ 8 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk))

/-- One byte out of a shifted small value. -/
theorem byte_ofNat_shift (x : Nat) (hx : x < 256) (s j : Nat) (hs : s % 8 = 0) (hs2 : s < 128)
    (hj : j < 16) :
    (BitVec.ofNat 128 x <<< s).extractLsb' (8 * j) 8 = if s = 8 * j then BitVec.ofNat 8 x else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  by_cases h : s = 8 * j
  · subst h
    rw [if_pos rfl, BitVec.getLsbD_ofNat]
    simp [show 8 * j + i < 128 by omega, show i < 128 by omega, hi]
  · rw [if_neg h]
    simp only [BitVec.getLsbD_zero]
    by_cases h2 : 8 * j + i < s
    · simp [h2]
    · have : 8 ≤ 8 * j + i - s := by omega
      simp [h2, testBit_ge8 hx this]

theorem ofNat_byte {w : Nat} (v : BitVec w) (s : Nat) :
    BitVec.ofNat 8 ((v.toNat >>> s) % 256) = v.extractLsb' s 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem ofNat_byte_xor {w : Nat} (a b : BitVec w) (s : Nat) :
    BitVec.ofNat 8 (((a.toNat ^^^ b.toNat) >>> s) % 256) = (a ^^^ b).extractLsb' s 8 := by
  rw [← ofNat_byte]; simp


theorem byteP_ofNat_shift (x : Nat) (hx : x < 256) (s p : Nat) (hs : s % 8 = 0) (hs2 : s < 128)
    (hp : p % 8 = 0) (hp2 : p < 128) :
    (BitVec.ofNat 128 x <<< s).extractLsb' p 8 = if s = p then BitVec.ofNat 8 x else 0#8 := by
  have := byte_ofNat_shift x hx s (p / 8) hs hs2 (by omega)
  rwa [show 8 * (p / 8) = p by omega] at this

theorem byteP_ofNat (x : Nat) (hx : x < 256) (p : Nat) (hp : p % 8 = 0) (hp2 : p < 128) :
    (BitVec.ofNat 128 x).extractLsb' p 8 = if 0 = p then BitVec.ofNat 8 x else 0#8 := by
  have := byteP_ofNat_shift x hx 0 p (by decide) (by decide) hp hp2
  simpa using this

theorem u8_lt (u : UInt8) : u.toNat < 256 := u.toNat_lt

theorem mod256_lt (x : Nat) : x % 256 < 256 := Nat.mod_lt _ (by decide)

theorem ofNat_byte_xor0 {w : Nat} (a b : BitVec w) :
    BitVec.ofNat 8 ((a.toNat ^^^ b.toNat) % 256) = (a ^^^ b).extractLsb' 0 8 := by
  have := ofNat_byte_xor a b 0
  simpa using this

/-- `AESE`'s byte permutation (ShiftRows). -/
def aesePerm (j : Nat) : Nat := [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11].getD j 0

set_option maxHeartbeats 4000000 in
theorem aese_byte (d n : BitVec 128) : ∀ j, j < 16 →
    (evalAesOp .AESE d n).extractLsb' (8 * j) 8 = sbox ((d ^^^ n).extractLsb' (8 * aesePerm j) 8) := by
  simp [evalAesOp, List.range']
  intro j hj
  interval_cases j <;>
  · simp (disch := first | decide | apply u8_lt | apply mod256_lt) only [extract_or, byteP_ofNat_shift,
      byteP_ofNat]
    simp only [Nat.reduceMul, Nat.reduceEqDiff, if_true, if_false, BitVec.or_zero, BitVec.zero_or,
      aesePerm, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, OfNat.ofNat_ne_zero,
      Nat.zero_add]
    simp (disch := apply mod256_lt) only [sbox_table, ofNat_byte_xor, ofNat_byte_xor0]


theorem xor_shl {w : Nat} (a b : BitVec w) (s : Nat) : (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; cases decide (i < s) <;> simp

theorem ofNat_byte0 {w : Nat} (v : BitVec w) : BitVec.ofNat 8 (v.toNat % 256) = v.extractLsb' 0 8 := by
  have := ofNat_byte v 0
  simpa using this

/-- Byte `j` of `AESMC n` (`MixColumns`), in the semantics' XOR order. -/
def mcByte (n : BitVec 128) (j : Nat) : BitVec 8 :=
  let b (k : Nat) : BitVec 8 := n.extractLsb' (8 * (4 * (j / 4) + k)) 8
  match j % 4 with
  | 0 => xtimes (b 0) ^^^ (xtimes (b 1) ^^^ b 1) ^^^ b 2 ^^^ b 3
  | 1 => b 0 ^^^ xtimes (b 1) ^^^ (xtimes (b 2) ^^^ b 2) ^^^ b 3
  | 2 => b 0 ^^^ b 1 ^^^ xtimes (b 2) ^^^ (xtimes (b 3) ^^^ b 3)
  | _ => (xtimes (b 0) ^^^ b 0) ^^^ b 1 ^^^ b 2 ^^^ xtimes (b 3)

set_option maxHeartbeats 4000000 in
theorem aesmc_byte (d n : BitVec 128) : ∀ j, j < 16 →
    (evalAesOp .AESMC d n).extractLsb' (8 * j) 8 = mcByte n j := by
  simp [evalAesOp, List.range']
  intro j hj
  interval_cases j <;>
  · simp (disch := first | decide | apply u8_lt | apply mod256_lt) only [extract_or, extract_xor, xor_shl,
      byteP_ofNat_shift, byteP_ofNat]
    simp only [Nat.reduceMul, Nat.reduceEqDiff, if_true, if_false, BitVec.or_zero, BitVec.zero_or,
      BitVec.xor_zero, BitVec.zero_xor, ite_true, ite_false, OfNat.ofNat_ne_zero, Nat.zero_add]
    simp (disch := apply mod256_lt) only [gfMul2_table, gfMul3_table, ofNat_byte, ofNat_byte0]
    simp [mcByte]


/-! ## On byte lists -/

/-- The 16 bytes of a vector register, in memory order. -/
abbrev L16 (v : BitVec 128) : List (BitVec 8) := leBytes 16 v

theorem L16_length (v : BitVec 128) : (L16 v).length = 16 := by simp [leBytes]

theorem L16_xor (a b : BitVec 128) : L16 (a ^^^ b) = xorBytes (L16 a) (L16 b) := by
  apply List.ext_getElem (by simp [leBytes, xorBytes])
  intro j h1 h2
  simp [leBytes, xorBytes, extract_xor]

theorem L16_aese (d n : BitVec 128) :
    L16 (evalAesOp .AESE d n) = shiftRows (subBytes (xorBytes (L16 d) (L16 n))) := by
  apply List.ext_getElem (by simp [leBytes, shiftRows])
  intro j h1 h2
  simp only [L16, leBytes, List.length_map, List.length_range] at h1
  simp only [L16, leBytes, List.getElem_map, List.getElem_range, shiftRows]
  rw [aese_byte d n j h1]
  interval_cases j <;> simp [aesePerm, subBytes, xorBytes, extract_xor]

theorem L16_aesmc (d n : BitVec 128) : L16 (evalAesOp .AESMC d n) = mixColumns (L16 n) := by
  apply List.ext_getElem (by simp [leBytes, mixColumns])
  intro j h1 h2
  simp only [L16, leBytes, List.length_map, List.length_range] at h1
  simp only [L16, leBytes, List.getElem_map, List.getElem_range, mixColumns]
  rw [aesmc_byte d n j h1]
  interval_cases j <;> simp [mcByte] <;> ac_rfl

/-- One full AES round on the register: `AESMC (AESE s k)`. -/
theorem L16_round (s k : BitVec 128) :
    L16 (evalAesOp .AESMC (evalAesOp .AESE s k) (evalAesOp .AESE s k)) =
      mixColumns (shiftRows (subBytes (xorBytes (L16 s) (L16 k)))) := by
  rw [L16_aesmc, L16_aese]


/-! ## The cipher -/

/-- The register `v2` after `j` full rounds (`AESE` then `AESMC` with round key `K i`). -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => evalAesOp .AESMC (evalAesOp .AESE (wst K p j) (K j)) (evalAesOp .AESE (wst K p j) (K j))

theorem cipher_eq (inp ek : List (BitVec 8)) (nr : Nat) (hnr : 1 ≤ nr) (K : Nat → BitVec 128)
    (p : BitVec 128) (hp : L16 p = inp) (hK : ∀ j, j ≤ nr → L16 (K j) = (ek.drop (16 * j)).take 16) :
    L16 (evalAesOp .AESE (wst K p (nr - 1)) (K (nr - 1)) ^^^ K nr) = cipher inp nr ek := by
  have inv : ∀ j, j ≤ nr - 1 →
      (List.range j).foldl (fun s j => xorBytes (mixColumns (shiftRows (subBytes s)))
        ((ek.drop (16 * (j + 1))).take 16)) (xorBytes inp ((ek.drop (16 * 0)).take 16)) =
      xorBytes (L16 (wst K p j)) (L16 (K j)) := by
    intro j
    induction j with
    | zero => intro; simp only [List.range_zero, List.foldl_nil, wst]; rw [hp, hK 0 (by omega)]
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), wst,
        L16_round, hK (j + 1) (by omega)]
  unfold cipher
  simp only
  rw [inv (nr - 1) le_rfl, L16_xor, L16_aese, hK nr le_rfl]

end AesGcmDebian.M2

end
end

section
section
/-! # Data of a run, the memory invariant, and the value of each output block -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]
open AesGcmDebian.Ctr AesGcmDebian.M2

/-- `Placeable`, wrapped so the kernel need not unfold the library to type a structure field. -/
def Plc (pl : Placement) : Prop := opensslDebianAesGcmAllLib.Placeable pl

/-- Two registers with the same bytes are equal. -/
theorem eq_of_L16 {a b : BitVec 128} (h : L16 a = L16 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := List.getElem_of_eq h (show i / 8 < (L16 a).length by simp [leBytes]; omega)
  simp only [L16, leBytes, List.getElem_map, List.getElem_range] at this
  have e := congrArg (fun x => x.getLsbD (i % 8)) this
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 8),
    show 8 * (i / 8) + i % 8 = i by omega] using e

/-- The 16 bytes read from inside readable bytes. -/
theorem L16_read128_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    L16 (m.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  apply List.ext_getElem (by simp [leBytes]; omega)
  intro j h1 h2
  have hj : j < 16 := by simpa [leBytes] using h1
  simp only [L16, leBytes, List.getElem_map, List.getElem_range, List.getElem_take,
    List.getElem_drop]
  exact read128_of h off hn j hj

theorem add16 (a : BitVec 64) (j : Nat) :
    a + BitVec.ofNat 64 (16 * j) + 16#64 = a + BitVec.ofNat 64 (16 * (j + 1)) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; congr 2

/-- The fixed data of a run. -/
structure Ctx where
  pl : Placement
  ex : String → Option (State → State)
  s0 : State
  hP : Plc pl
  hrun : s0.status = .Running
  /-- input, output, key schedule addresses -/
  I : BitVec 64
  O : BitVec 64
  K : BitVec 64
  key : List (BitVec 8)
  ks : List (BitVec 8)
  x : List (BitVec 8)
  /-- the initial contents of the output buffer -/
  buf : List (BitVec 8)
  /-- the counter block, as a register -/
  V : BitVec 128
  /-- number of blocks -/
  n : Nat
  J : SepProp
  Rest : SepProp
  hkl : KeyLenOk key.length
  hksl : ks.length = 244
  hek : ks.take (16 * (rounds key.length + 1)) = expandedKey key
  hxl : x.length = 16 * n
  hn : n ≤ 2 ^ 32
  hbl : buf.length = x.length
  hIn : ∀ (m : Memory) (y : List (BitVec 8)), (m ⊨ (O ↦ₛ y) ∗ J ∗ Rest) →
    ∀ off, y.drop off = buf.drop off → Readable m (I + BitVec.ofNat 64 off) (x.drop off)
  hKs : ∀ (m : Memory) (y : List (BitVec 8)), (m ⊨ (O ↦ₛ y) ∗ J ∗ Rest) → Readable m K ks
  hKs0 : Readable s0.mem K ks

namespace Ctx

variable (c : Ctx)

def Nr : Nat := rounds c.key.length

theorem nr_cases : c.Nr = 10 ∨ c.Nr = 12 ∨ c.Nr = 14 := by
  have := c.hkl; unfold KeyLenOk at this; unfold Nr rounds; omega

/-- Round key `j`. -/
def Kv (j : Nat) : BitVec 128 := c.s0.mem.read128 (c.K + BitVec.ofNat 64 (16 * j))

/-- Counter block `i` as a register. -/
def p (i : Nat) : BitVec 128 := ctrReg c.V (ctr0 c.V + BitVec.ofNat 32 i)

/-- The state of counter block `i` after `Nr - 1` rounds and the last `AESE`. -/
def E (i : Nat) : BitVec 128 :=
  evalAesOp .AESE (wst c.Kv (c.p i) (c.Nr - 1)) (c.Kv (c.Nr - 1))

def icb : BitVec 128 := blockOfBytes (L16 c.V)

/-- The output buffer after `k` blocks. -/
def y (k : Nat) : List (BitVec 8) := out c.key c.icb c.x k ++ c.buf.drop (16 * k)

/-- The memory after `k` blocks. -/
def Mem (m : Memory) (k : Nat) : Prop := m ⊨ (c.O ↦ₛ c.y k) ∗ c.J ∗ c.Rest

theorem Kv_bytes {m : Memory} (h : Readable m c.K c.ks) (j : Nat) (hj : j ≤ c.Nr) :
    m.canRead (c.K + BitVec.ofNat 64 (16 * j)) 16 = true ∧
    m.read128 (c.K + BitVec.ofNat 64 (16 * j)) = c.Kv j ∧
    L16 (c.Kv j) = ((expandedKey c.key).drop (16 * j)).take 16 := by
  have hN := c.nr_cases
  have hl := c.hksl
  have hb : 16 * j + 16 ≤ c.ks.length := by omega
  have a := L16_read128_at h (16 * j) hb
  have b := L16_read128_at c.hKs0 (16 * j) hb
  refine ⟨canRead_slice h _ _ hb, eq_of_L16 (a.trans b.symm), ?_⟩
  refine b.trans ?_
  have e : expandedKey c.key = c.ks.take (16 * (c.Nr + 1)) := c.hek.symm
  rw [e, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- The `j`-th round key, from a memory satisfying the invariant. -/
theorem key_read {m : Memory} {k : Nat} (h : c.Mem m k) (j : Nat) (hj : j ≤ c.Nr) (a : BitVec 64)
    (ha : a = c.K + BitVec.ofNat 64 (16 * j)) :
    m.canRead a 16 = true ∧ m.read128 a = c.Kv j := by
  subst ha
  have := c.Kv_bytes (c.hKs m _ h) j hj
  exact ⟨this.1, this.2.1⟩

theorem cipher_E (i : Nat) :
    L16 (c.E i ^^^ c.Kv c.Nr) = encrypt c.key (L16 (c.p i)) := by
  have hN := c.nr_cases
  rw [encrypt]
  unfold E
  exact cipher_eq _ (expandedKey c.key) c.Nr (by omega) c.Kv (c.p i) rfl
    fun j hj => (c.Kv_bytes c.hKs0 j hj).2.2

theorem p_bytes (i : Nat) : L16 (c.p i) = bytesOfBlock (incN i c.icb) :=
  leBytes_ctrReg c.V (L16 c.V) (L16_length _) rfl i

theorem outBlk_len (i : Nat) (hi : i < c.n) : (outBlk c.key c.icb c.x i).length = 16 := by
  have hx := c.hxl
  have e : (encrypt c.key (bytesOfBlock (incN i c.icb))).length = 16 := by
    rw [← p_bytes, ← cipher_E, L16_length]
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

/-- Input block `i` is readable while at most `i` blocks have been written, and the value read,
XORed with the last round key and the encrypted counter, is output block `i`. -/
theorem input {m : Memory} {k : Nat} (h : c.Mem m k) (i : Nat) (hk : k ≤ i) (hi : i < c.n)
    (a : BitVec 64) (ha : a = c.I + BitVec.ofNat 64 (16 * i)) :
    m.canRead a 16 = true ∧
    L16 ((m.read128 a ^^^ c.Kv c.Nr) ^^^ c.E i) = outBlk c.key c.icb c.x i := by
  subst ha
  have hx := c.hxl
  have hr := c.hIn m _ h (16 * i) (c.y_drop k _ (by omega) (by omega))
  have hb : 0 + 16 ≤ (c.x.drop (16 * i)).length := by rw [List.length_drop]; omega
  have z : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b => BitVec.add_zero _
  refine ⟨by simpa only [z] using canRead_slice hr 0 16 hb, ?_⟩
  have l : L16 (m.read128 (c.I + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0)) =
      ((c.x.drop (16 * i)).drop 0).take 16 := L16_read128_at hr 0 hb
  rw [z, List.drop_zero] at l
  rw [BitVec.xor_assoc, L16_xor, l, BitVec.xor_comm (c.Kv c.Nr), cipher_E, p_bytes]
  rfl

theorem store {m : Memory} {k : Nat} (h : c.Mem m k) (hk : k < c.n) (w : BitVec 128)
    (hw : L16 w = outBlk c.key c.icb c.x k) (a : BitVec 64)
    (ha : a = c.O + BitVec.ofNat 64 (16 * k)) :
    m.canWrite a 16 = true ∧ c.Mem (m.write128 a w) (k + 1) := by
  subst ha
  have hx := c.hxl
  have hb := c.hbl
  have hl := c.y_len k (by omega)
  have s := sat_write128 h (16 * k) (by omega) w
  refine ⟨s.1, ?_⟩
  have e : splice (c.y k) (16 * k) (leBytes 16 w) = c.y (k + 1) := by
    have l1 : (out c.key c.icb c.x k).length = 16 * k := c.out_len k (by omega)
    unfold splice
    rw [show leBytes 16 w = outBlk c.key c.icb c.x k from hw, c.outBlk_len k hk,
      c.y_drop k _ (by omega) (by omega)]
    unfold y
    rw [out_succ, List.take_left' l1, show 16 * k + 16 = 16 * (k + 1) by omega]
  unfold Mem
  rw [← e]
  exact s.2

end Ctx

/-- The registers that stay fixed through the loops. -/
structure Fix (c : Ctx) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) : Prop where
  x3 : r 3#5 = c.K
  x5 : r 5#5 = w32 (BitVec.ofNat 32 (c.Nr - 6))
  x30 : r 30#5 = c.s0.regs.regs 30#5
  high : ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 29#5 → r i = c.s0.regs.regs i
  vhigh : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 → v i = c.s0.vregs.regs i
  v6 : v 6#5 = c.V
  v7 : v 7#5 = c.Kv c.Nr
  v20 : v 20#5 = c.Kv (c.Nr - 4)
  v21 : v 21#5 = c.Kv (c.Nr - 3)
  v22 : v 22#5 = c.Kv (c.Nr - 2)
  v23 : v 23#5 = c.Kv (c.Nr - 1)

/-- The general registers the loops write. -/
def gprs : List (BitVec 5) := [0#5, 1#5, 2#5, 6#5, 7#5, 8#5, 9#5, 10#5, 12#5, 13#5, 14#5]
/-- The vector registers the loops write. -/
def vecs : List (BitVec 5) :=
  [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 16#5, 17#5, 18#5, 19#5, 24#5, 25#5, 26#5, 27#5]

theorem Fix.congr {c : Ctx} {r r' : BitVec 5 → BitVec 64} {v v' : BitVec 5 → BitVec 128}
    (h : Fix c r v) (hr : ∀ i, i ∉ gprs → r' i = r i) (hv : ∀ i, i ∉ vecs → v' i = v i) :
    Fix c r' v' := by
  have g : ∀ i : BitVec 5, 19 ≤ i.toNat → i ∉ gprs := by
    intro i hi hm
    simp only [gprs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hi
  have w : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 → i ∉ vecs := by
    intro i hi hi' hm
    simp only [vecs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at hi hi'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr _ (by decide), h.x3]
  · rw [hr _ (by decide), h.x5]
  · rw [hr _ (by decide), h.x30]
  · intro i hi h29; rw [hr _ (g i hi)]; exact h.high i hi h29
  · intro i hi hi'; rw [hv _ (w i hi hi')]; exact h.vhigh i hi hi'
  · rw [hv _ (by decide), h.v6]
  · rw [hv _ (by decide), h.v7]
  · rw [hv _ (by decide), h.v20]
  · rw [hv _ (by decide), h.v21]
  · rw [hv _ (by decide), h.v22]
  · rw [hv _ (by decide), h.v23]

theorem Fix.updr {c : Ctx} {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128}
    (h : Fix c r v) (k : BitVec 5) (a : BitVec 64) (hk : k ∈ gprs) : Fix c (upd r k a) v :=
  h.congr (fun _ hi => upd_ne _ _ fun e => hi (e ▸ hk)) (fun _ _ => rfl)

theorem Fix.updv {c : Ctx} {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128}
    (h : Fix c r v) (k : BitVec 5) (a : BitVec 128) (hk : k ∈ vecs) : Fix c r (upd v k a) :=
  h.congr (fun _ _ => rfl) (fun _ hi => upd_ne _ _ fun e => hi (e ▸ hk))

/-- The state at offset 1232 (`ldr x29, [sp], #16; ret`), all blocks written. -/
def AtExit (cpu : Arm64.V2.Cpu) (c : Ctx) (sp : BitVec 64) (Goal : State → Prop) : Prop :=
  ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128),
    Fix c r v → c.Mem m c.n → (P c.pl c.ex).CodeLoaded m →
    Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 9104) r sp ps m v) Goal

end AesGcmDebianAll.Ctr32

end
end

section
section
/-! # The three round loops (two rounds per pass, on 5, 3 or 2 counter blocks) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.M2
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]


/-- One full round: `AESE` then `AESMC`. -/
def rnd (s k : BitVec 128) : BitVec 128 :=
  evalAesOp .AESMC (evalAesOp .AESE s k) (evalAesOp .AESE s k)

theorem wst_succ (K : Nat → BitVec 128) (p : BitVec 128) (j : Nat) :
    wst K p (j + 1) = rnd (wst K p j) (K j) := rfl

theorem upd_upd (v : BitVec 5 → BitVec 128) (d : BitVec 5) (a b : BitVec 128) :
    upd (upd v d a) d b = upd v d b := by
  funext i; simp only [upd]; split <;> rfl

/-- `AESMC` does not read its destination. -/
theorem aesmc_irrel (d n : BitVec 128) : evalAesOp .AESMC d n = evalAesOp .AESMC n n :=
  eq_of_L16 ((L16_aesmc d n).trans (L16_aesmc n n).symm)

theorem aesmc_rnd (d s k : BitVec 128) :
    evalAesOp .AESMC d (evalAesOp .AESE s k) = rnd s k := aesmc_irrel _ _

theorem back (b : BitVec 64) (a t : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 a + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 a + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

/-- The pair `aese vd, vk; aesmc vd, vd`. -/
theorem pair {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {d k : BitVec 5} (hrun : s0.status = .Running)
    (f1 : p.fetchMem m pc = some (.aes .AESE d k))
    (f2 : p.fetchMem m (pc + 4#64) = some (.aes .AESMC d d))
    (h : Reach cpu p (mkS s0 (pc + 4#64 + 4#64) r sp ps m (upd v d (rnd (v d) (v k)))) Q) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  refine Reach.mk hrun f1 ?_ (gate_aes _ _ _)
  rw [ex_aes]
  refine Reach.mk hrun f2 ?_ (gate_aes _ _ _)
  rw [ex_aes, upd_same, upd_upd]
  exact h

theorem pair' {p : Program} {s0 : State} {base : BitVec 64} {a : Nat} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {d k : BitVec 5} (hrun : s0.status = .Running)
    (f1 : p.fetchMem m (base + BitVec.ofNat 64 a) = some (.aes .AESE d k))
    (f2 : p.fetchMem m (base + BitVec.ofNat 64 (a + 4)) = some (.aes .AESMC d d))
    (h : Reach cpu p (mkS s0 (base + BitVec.ofNat 64 (a + 4 + 4)) r sp ps m
      (upd v d (rnd (v d) (v k)))) Q) :
    Reach cpu p (mkS s0 (base + BitVec.ofNat 64 a) r sp ps m v) Q :=
  pair hrun f1 (by rw [pc4]; exact f2) (by rw [pc4 base a, pc4 base (a + 4)]; exact h)

set_option maxHeartbeats 4000000 in
/-- The round loop on 5 blocks, at offset 8048. -/
theorem rounds5 (c : Ctx) (p0 : BitVec 128) (p1 : BitVec 128) (p2 : BitVec 128) (p3 : BitVec 128) (p4 : BitVec 128) (km : Nat)
    (q : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), 1 ≤ q → c.Nr - 6 = 2 * j + 2 * q → c.Mem m km →
      (P c.pl c.ex).CodeLoaded m →
      r 6#5 = w32 (BitVec.ofNat 32 (2 * q)) → r 7#5 = c.K + BitVec.ofNat 64 (16 * (2 * j + 2)) →
      v 16#5 = c.Kv (2 * j) → v 17#5 = c.Kv (2 * j + 1) → ∀ (h0 : v 0#5 = wst c.Kv p0 (2 * j)) (h1 : v 1#5 = wst c.Kv p1 (2 * j)) (h2 : v 18#5 = wst c.Kv p2 (2 * j)) (h3 : v 24#5 = wst c.Kv p3 (2 * j)) (h4 : v 25#5 = wst c.Kv p4 (2 * j)) (Goal : State → Prop),
      (∀ r' ps' v', v' 0#5 = wst c.Kv p0 (c.Nr - 6) → v' 1#5 = wst c.Kv p1 (c.Nr - 6) → v' 18#5 = wst c.Kv p2 (c.Nr - 6) → v' 24#5 = wst c.Kv p3 (c.Nr - 6) → v' 25#5 = wst c.Kv p4 (c.Nr - 6) →
        v' 16#5 = c.Kv (c.Nr - 6) → v' 17#5 = c.Kv (c.Nr - 5) →
        (∀ i : BitVec 5, i ≠ 6#5 → i ≠ 7#5 → r' i = r i) →
        (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 18#5 → i ≠ 24#5 → i ≠ 25#5 → i ≠ 16#5 → i ≠ 17#5 → v' i = v i) →
        Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8144) r' sp ps' m v') Goal) →
      Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8048) r sp ps m v) Goal := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  induction q with
  | zero => intros; omega
  | succ q ih =>
    intro j r sp ps m v _ hN hm hCL h6 h7 h16 h17 h0 h1 h2 h3 h4 Goal cont
    have hrun := c.hrun
    have hP := c.hP
    have hN3 := c.nr_cases
    have k1 := c.key_read hm (2 * j + 2) (by omega) _ rfl
    have k2 := c.key_read hm (2 * j + 2 + 1) (by omega) _ rfl
    refine pair' hrun (f8048 hP hCL) (f8052 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8056 hP hCL) (f8060 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8064 hP hCL) (f8068 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8072 hP hCL) (f8076 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8080 hP hCL) (f8084 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine Reach.mk hrun (f8088 hP hCL) ?_
    rw [ex_ld1_1_post _ _ _ (by decide) (by rw [h7]; exact k1.1), pc4, h7, k1.2, add16]
    refine Reach.mk hrun (f8092 hP hCL) ?_
    rw [ex_subs32 6#5 (by decide), pc4]
    have e6 : (BitVec.truncate 32 (upd r 7#5 (c.K + BitVec.ofNat 64 (16 * (2 * j + 2 + 1))) 6#5)) =
        BitVec.ofNat 32 (2 * (q + 1)) := by
      rw [upd_ne _ _ (by decide), h6]; exact tr_w32 _
    have e2 : BitVec.truncate 32 (BitVec.zeroExtend 64 2#12) = 2#32 := by decide
    have s := subs_w (2 * (q + 1)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [e6, e2, s.1]
    refine pair' hrun (f8096 hP hCL) (f8100 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8104 hP hCL) (f8108 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8112 hP hCL) (f8116 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8120 hP hCL) (f8124 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8128 hP hCL) (f8132 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine Reach.mk hrun (f8136 hP hCL) ?_
    rw [ex_ld1_1_post _ _ _ (by decide) (by
      rw [upd_ne _ _ (by decide), upd_same]; exact k2.1), pc4]
    simp (disch := decide) only [upd_ne, upd_same]
    rw [k2.2, add16]
    refine Reach.mk hrun (f8140 hP hCL) ?_
    rw [ex_bcond, s.2]
    by_cases hq : 1 ≤ q
    · rw [decide_eq_true (by omega : 2 < 2 * (q + 1)), if_pos rfl,
        back _ _ 8048 _ (by decide)]
      refine ih (j + 1) _ sp _ m _ hq (by omega) hm hCL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Goal ?_
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * (q + 1) - 2 = 2 * q by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 + 1 + 1 = 2 * (j + 1) + 2 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 = 2 * (j + 1) by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h0, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h1, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h2, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h3, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h4, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · intro r' ps' v' a0 a1 a2 a3 a4 b1 b2 br bv
        refine cont r' ps' v' a0 a1 a2 a3 a4 b1 b2 (fun i n6 n7 => ?_)
          (fun i n0 n1 n2 n3 n4 n16 n17 => ?_)
        · rw [br i n6 n7]; simp only [upd_ne _ _ n6, upd_ne _ _ n7]
        · rw [bv i n0 n1 n2 n3 n4 n16 n17]
          simp only [upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n2, upd_ne _ _ n3, upd_ne _ _ n4, upd_ne _ _ n16, upd_ne _ _ n17]
    · have q0 : q = 0 := by omega
      subst q0
      rw [decide_eq_false (by omega : ¬ 2 < 2 * (0 + 1)), if_neg (by decide), pc4]
      refine cont _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun i n6 n7 => ?_)
        (fun i n0 n1 n2 n3 n4 n16 n17 => ?_)
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h0, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h1, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h2, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h3, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h4, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show c.Nr - 6 = 2 * j + 2 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show c.Nr - 5 = 2 * j + 2 + 1 by omega]
      · simp only [upd_ne _ _ n6, upd_ne _ _ n7]
      · simp only [upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n2, upd_ne _ _ n3, upd_ne _ _ n4, upd_ne _ _ n16, upd_ne _ _ n17]

set_option maxHeartbeats 4000000 in
/-- The round loop on 3 blocks, at offset 8592. -/
theorem rounds3 (c : Ctx) (p0 : BitVec 128) (p1 : BitVec 128) (p2 : BitVec 128) (km : Nat)
    (q : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), 1 ≤ q → c.Nr - 6 = 2 * j + 2 * q → c.Mem m km →
      (P c.pl c.ex).CodeLoaded m →
      r 6#5 = w32 (BitVec.ofNat 32 (2 * q)) → r 7#5 = c.K + BitVec.ofNat 64 (16 * (2 * j + 2)) →
      v 16#5 = c.Kv (2 * j) → v 17#5 = c.Kv (2 * j + 1) → ∀ (h0 : v 0#5 = wst c.Kv p0 (2 * j)) (h1 : v 1#5 = wst c.Kv p1 (2 * j)) (h2 : v 18#5 = wst c.Kv p2 (2 * j)) (Goal : State → Prop),
      (∀ r' ps' v', v' 0#5 = wst c.Kv p0 (c.Nr - 6) → v' 1#5 = wst c.Kv p1 (c.Nr - 6) → v' 18#5 = wst c.Kv p2 (c.Nr - 6) →
        v' 16#5 = c.Kv (c.Nr - 6) → v' 17#5 = c.Kv (c.Nr - 5) →
        (∀ i : BitVec 5, i ≠ 6#5 → i ≠ 7#5 → r' i = r i) →
        (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 18#5 → i ≠ 16#5 → i ≠ 17#5 → v' i = v i) →
        Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8656) r' sp ps' m v') Goal) →
      Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8592) r sp ps m v) Goal := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  induction q with
  | zero => intros; omega
  | succ q ih =>
    intro j r sp ps m v _ hN hm hCL h6 h7 h16 h17 h0 h1 h2 Goal cont
    have hrun := c.hrun
    have hP := c.hP
    have hN3 := c.nr_cases
    have k1 := c.key_read hm (2 * j + 2) (by omega) _ rfl
    have k2 := c.key_read hm (2 * j + 2 + 1) (by omega) _ rfl
    refine pair' hrun (f8592 hP hCL) (f8596 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8600 hP hCL) (f8604 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8608 hP hCL) (f8612 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine Reach.mk hrun (f8616 hP hCL) ?_
    rw [ex_ld1_1_post _ _ _ (by decide) (by rw [h7]; exact k1.1), pc4, h7, k1.2, add16]
    refine Reach.mk hrun (f8620 hP hCL) ?_
    rw [ex_subs32 6#5 (by decide), pc4]
    have e6 : (BitVec.truncate 32 (upd r 7#5 (c.K + BitVec.ofNat 64 (16 * (2 * j + 2 + 1))) 6#5)) =
        BitVec.ofNat 32 (2 * (q + 1)) := by
      rw [upd_ne _ _ (by decide), h6]; exact tr_w32 _
    have e2 : BitVec.truncate 32 (BitVec.zeroExtend 64 2#12) = 2#32 := by decide
    have s := subs_w (2 * (q + 1)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [e6, e2, s.1]
    refine pair' hrun (f8624 hP hCL) (f8628 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8632 hP hCL) (f8636 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8640 hP hCL) (f8644 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine Reach.mk hrun (f8648 hP hCL) ?_
    rw [ex_ld1_1_post _ _ _ (by decide) (by
      rw [upd_ne _ _ (by decide), upd_same]; exact k2.1), pc4]
    simp (disch := decide) only [upd_ne, upd_same]
    rw [k2.2, add16]
    refine Reach.mk hrun (f8652 hP hCL) ?_
    rw [ex_bcond, s.2]
    by_cases hq : 1 ≤ q
    · rw [decide_eq_true (by omega : 2 < 2 * (q + 1)), if_pos rfl,
        back _ _ 8592 _ (by decide)]
      refine ih (j + 1) _ sp _ m _ hq (by omega) hm hCL ?_ ?_ ?_ ?_ ?_ ?_ ?_ Goal ?_
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * (q + 1) - 2 = 2 * q by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 + 1 + 1 = 2 * (j + 1) + 2 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 = 2 * (j + 1) by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h0, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h1, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h2, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · intro r' ps' v' a0 a1 a2 b1 b2 br bv
        refine cont r' ps' v' a0 a1 a2 b1 b2 (fun i n6 n7 => ?_)
          (fun i n0 n1 n2 n16 n17 => ?_)
        · rw [br i n6 n7]; simp only [upd_ne _ _ n6, upd_ne _ _ n7]
        · rw [bv i n0 n1 n2 n16 n17]
          simp only [upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n2, upd_ne _ _ n16, upd_ne _ _ n17]
    · have q0 : q = 0 := by omega
      subst q0
      rw [decide_eq_false (by omega : ¬ 2 < 2 * (0 + 1)), if_neg (by decide), pc4]
      refine cont _ _ _ ?_ ?_ ?_ ?_ ?_ (fun i n6 n7 => ?_)
        (fun i n0 n1 n2 n16 n17 => ?_)
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h0, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h1, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h2, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show c.Nr - 6 = 2 * j + 2 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show c.Nr - 5 = 2 * j + 2 + 1 by omega]
      · simp only [upd_ne _ _ n6, upd_ne _ _ n7]
      · simp only [upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n2, upd_ne _ _ n16, upd_ne _ _ n17]

set_option maxHeartbeats 4000000 in
/-- The round loop on 2 blocks, at offset 8928. -/
theorem rounds2 (c : Ctx) (p0 : BitVec 128) (p1 : BitVec 128) (km : Nat)
    (q : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), 1 ≤ q → c.Nr - 6 = 2 * j + 2 * q → c.Mem m km →
      (P c.pl c.ex).CodeLoaded m →
      r 6#5 = w32 (BitVec.ofNat 32 (2 * q)) → r 7#5 = c.K + BitVec.ofNat 64 (16 * (2 * j + 2)) →
      v 16#5 = c.Kv (2 * j) → v 17#5 = c.Kv (2 * j + 1) → ∀ (h0 : v 0#5 = wst c.Kv p0 (2 * j)) (h1 : v 1#5 = wst c.Kv p1 (2 * j)) (Goal : State → Prop),
      (∀ r' ps' v', v' 0#5 = wst c.Kv p0 (c.Nr - 6) → v' 1#5 = wst c.Kv p1 (c.Nr - 6) →
        v' 16#5 = c.Kv (c.Nr - 6) → v' 17#5 = c.Kv (c.Nr - 5) →
        (∀ i : BitVec 5, i ≠ 6#5 → i ≠ 7#5 → r' i = r i) →
        (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 16#5 → i ≠ 17#5 → v' i = v i) →
        Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8976) r' sp ps' m v') Goal) →
      Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8928) r sp ps m v) Goal := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  induction q with
  | zero => intros; omega
  | succ q ih =>
    intro j r sp ps m v _ hN hm hCL h6 h7 h16 h17 h0 h1 Goal cont
    have hrun := c.hrun
    have hP := c.hP
    have hN3 := c.nr_cases
    have k1 := c.key_read hm (2 * j + 2) (by omega) _ rfl
    have k2 := c.key_read hm (2 * j + 2 + 1) (by omega) _ rfl
    refine pair' hrun (f8928 hP hCL) (f8932 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8936 hP hCL) (f8940 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine Reach.mk hrun (f8944 hP hCL) ?_
    rw [ex_ld1_1_post _ _ _ (by decide) (by rw [h7]; exact k1.1), pc4, h7, k1.2, add16]
    refine Reach.mk hrun (f8948 hP hCL) ?_
    rw [ex_subs32 6#5 (by decide), pc4]
    have e6 : (BitVec.truncate 32 (upd r 7#5 (c.K + BitVec.ofNat 64 (16 * (2 * j + 2 + 1))) 6#5)) =
        BitVec.ofNat 32 (2 * (q + 1)) := by
      rw [upd_ne _ _ (by decide), h6]; exact tr_w32 _
    have e2 : BitVec.truncate 32 (BitVec.zeroExtend 64 2#12) = 2#32 := by decide
    have s := subs_w (2 * (q + 1)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [e6, e2, s.1]
    refine pair' hrun (f8952 hP hCL) (f8956 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine pair' hrun (f8960 hP hCL) (f8964 hP hCL) ?_
    try simp (disch := decide) only [upd_ne, upd_same]
    refine Reach.mk hrun (f8968 hP hCL) ?_
    rw [ex_ld1_1_post _ _ _ (by decide) (by
      rw [upd_ne _ _ (by decide), upd_same]; exact k2.1), pc4]
    simp (disch := decide) only [upd_ne, upd_same]
    rw [k2.2, add16]
    refine Reach.mk hrun (f8972 hP hCL) ?_
    rw [ex_bcond, s.2]
    by_cases hq : 1 ≤ q
    · rw [decide_eq_true (by omega : 2 < 2 * (q + 1)), if_pos rfl,
        back _ _ 8928 _ (by decide)]
      refine ih (j + 1) _ sp _ m _ hq (by omega) hm hCL ?_ ?_ ?_ ?_ ?_ ?_ Goal ?_
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * (q + 1) - 2 = 2 * q by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 + 1 + 1 = 2 * (j + 1) + 2 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 = 2 * (j + 1) by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h0, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h1, h16, h17, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · intro r' ps' v' a0 a1 b1 b2 br bv
        refine cont r' ps' v' a0 a1 b1 b2 (fun i n6 n7 => ?_)
          (fun i n0 n1 n16 n17 => ?_)
        · rw [br i n6 n7]; simp only [upd_ne _ _ n6, upd_ne _ _ n7]
        · rw [bv i n0 n1 n16 n17]
          simp only [upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n16, upd_ne _ _ n17]
    · have q0 : q = 0 := by omega
      subst q0
      rw [decide_eq_false (by omega : ¬ 2 < 2 * (0 + 1)), if_neg (by decide), pc4]
      refine cont _ _ _ ?_ ?_ ?_ ?_ (fun i n6 n7 => ?_)
        (fun i n0 n1 n16 n17 => ?_)
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h0, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [h1, h16, h17, show c.Nr - 6 = 2 * j + 1 + 1 by omega, wst_succ, wst_succ]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show c.Nr - 6 = 2 * j + 2 by omega]
      · simp (disch := decide) only [upd_ne, upd_same]
        rw [show c.Nr - 5 = 2 * j + 2 + 1 by omega]
      · simp only [upd_ne _ _ n6, upd_ne _ _ n7]
      · simp only [upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n16, upd_ne _ _ n17]

end AesGcmDebianAll.Ctr32

end
end

section
section
/-! # The last one or two blocks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.M2
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- The five rounds after the round loop, the last one without `AESMC`. -/
theorem E_tail (c : Ctx) (i : Nat) :
    evalAesOp .AESE (rnd (rnd (rnd (rnd (rnd (wst c.Kv (c.p i) (c.Nr - 6)) (c.Kv (c.Nr - 6)))
      (c.Kv (c.Nr - 5))) (c.Kv (c.Nr - 4))) (c.Kv (c.Nr - 3))) (c.Kv (c.Nr - 2)))
      (c.Kv (c.Nr - 1)) = c.E i := by
  have h := c.nr_cases
  unfold Ctx.E
  rw [show c.Nr - 1 = (c.Nr - 6) + 1 + 1 + 1 + 1 + 1 by omega,
    show c.Nr - 5 = (c.Nr - 6) + 1 by omega, show c.Nr - 4 = (c.Nr - 6) + 1 + 1 by omega,
    show c.Nr - 3 = (c.Nr - 6) + 1 + 1 + 1 by omega,
    show c.Nr - 2 = (c.Nr - 6) + 1 + 1 + 1 + 1 by omega]
  rfl

set_option maxHeartbeats 4000000 in
/-- Offset 1056: one or two blocks left. -/
theorem tail (c : Ctx) (sp : BitVec 64) (Goal : State → Prop) (hexit : AtExit cpu c sp Goal)
    (k t : Nat) (ht : t = 1 ∨ t = 2) (hn : c.n = k + t)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hf : Fix c r v) (hm : c.Mem m k) (hCL : (P c.pl c.ex).CodeLoaded m)
    (h0 : r 0#5 = c.I + BitVec.ofNat 64 (16 * k)) (h1 : r 1#5 = c.O + BitVec.ofNat 64 (16 * k))
    (h2 : r 2#5 = BitVec.ofNat 64 t) (h12 : r 12#5 = BitVec.ofNat 64 (16 * (t - 1)))
    (h6 : r 6#5 = w32 (BitVec.ofNat 32 (c.Nr - 6))) (h7 : r 7#5 = c.K + BitVec.ofNat 64 (16 * 2))
    (v0 : v 0#5 = c.p k) (v1 : v 1#5 = c.p (k + 1))
    (v16 : v 16#5 = c.Kv 0) (v17 : v 17#5 = c.Kv 1) :
    Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8928) r sp ps m v) Goal := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  have hrun := c.hrun
  have hP := c.hP
  have hN := c.nr_cases
  refine rounds2 c (c.p k) (c.p (k + 1)) k ((c.Nr - 6) / 2) 0 r sp ps m v (by omega) (by omega) hm hCL
    (by rw [h6]; congr 2; omega) h7 v16 v17 v0 v1 Goal ?_
  intro r' ps' v' a0 a1 a16 a17 br bv
  have hf' : Fix c r' v' := hf.congr
    (fun i hi => br i (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide)))
    (fun i hi => bv i (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide))
      (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide)))
  have g0 : r' 0#5 = c.I + BitVec.ofNat 64 (16 * k) := by rw [br _ (by decide) (by decide), h0]
  have g1 : r' 1#5 = c.O + BitVec.ofNat 64 (16 * k) := by rw [br _ (by decide) (by decide), h1]
  have g2 : r' 2#5 = BitVec.ofNat 64 t := by rw [br _ (by decide) (by decide), h2]
  have g12 : r' 12#5 = BitVec.ofNat 64 (16 * (t - 1)) := by rw [br _ (by decide) (by decide), h12]
  have k7 := hf'.v7
  have k20 := hf'.v20
  have k21 := hf'.v21
  have k22 := hf'.v22
  have k23 := hf'.v23
  have i0 := c.input hm k le_rfl (by omega) _ rfl
  have i1 := c.input hm (k + (t - 1)) (by omega) (by omega)
    (c.I + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (16 * (t - 1)))
    (by rw [add_add_ofNat, Nat.mul_add])
  refine pair' hrun (f8976 hP hCL) (f8980 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, a0, a1, a16, a17]
  refine pair' hrun (f8984 hP hCL) (f8988 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, a0, a1, a16, a17]
  refine pair' hrun (f8992 hP hCL) (f8996 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, a0, a1, a16, a17]
  refine pair' hrun (f9000 hP hCL) (f9004 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, a0, a1, a16, a17]
  refine Reach.mk hrun (f9008 hP hCL) ?_
  rw [ex_ld1_1_postr _ 0#5 12#5 _ (by decide) (by decide) (by rw [g0]; exact i0.1), pc4, g0, g12]
  refine pair' hrun (f9012 hP hCL) (f9016 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, k20]
  refine pair' hrun (f9020 hP hCL) (f9024 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, k20]
  refine Reach.mk hrun (f9028 hP hCL) ?_
  rw [ex_ld1_1 _ 0#5 _ _ (by decide) (by rw [upd_same]; exact i1.1), pc4, upd_same]
  refine pair' hrun (f9032 hP hCL) (f9036 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, k21]
  refine pair' hrun (f9040 hP hCL) (f9044 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, k21]
  refine Reach.mk hrun (f9048 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, k7]
  refine pair' hrun (f9052 hP hCL) (f9056 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, k22]
  refine pair' hrun (f9060 hP hCL) (f9064 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, k22]
  refine Reach.mk hrun (f9068 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, k7]
  refine Reach.mk hrun (f9072 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, k23]
  refine Reach.mk hrun (f9076 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, k23]
  rw [E_tail, E_tail]
  refine Reach.mk hrun (f9080 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g2]
  refine Reach.mk hrun (f9084 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f9088 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  have s0' := c.store hm (by omega) _ i0.2 (c.O + BitVec.ofNat 64 (16 * k)) rfl
  refine Reach.mkC hrun hCL (f9092 hP hCL) fun hCL1 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, g1]; exact s0'.1), pc4] at hCL1 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1] at hCL1 ⊢
  rw [add16]
  refine Reach.mk hrun (f9096 hP hCL1) ?_
  rw [ex_bcond, show BitVec.zeroExtend 64 1#12 = (1#64 : BitVec 64) from rfl, eq_cmp]
  rcases ht with rfl | rfl
  · rw [decide_eq_true (show BitVec.ofNat 64 1 = 1#64 from rfl), if_pos rfl,
      back _ _ 9104 _ (by decide)]
    refine hexit _ _ _ _ ?_ (by rw [hn]; exact s0'.2) hCL1
    repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
    exact hf'
  · rw [decide_eq_false (show BitVec.ofNat 64 2 ≠ 1#64 by decide), if_neg (by decide), pc4]
    have s1 := c.store s0'.2 (by omega) _ i1.2 (c.O + BitVec.ofNat 64 (16 * (k + 1))) rfl
    refine Reach.mkC hrun hCL1 (f9100 hP hCL1) fun hCL2 => ?_
    rw [ex_st1_1 _ 1#5 _ _ (by decide) (by
      simp (disch := decide) only [upd_same]; exact s1.1), pc4] at hCL2 ⊢
    simp (disch := decide) only [mkS_mem, upd_ne, upd_same] at hCL2 ⊢
    refine hexit _ _ _ _ ?_ (by rw [hn]; exact s1.2) hCL2
    repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
    exact hf'

end AesGcmDebianAll.Ctr32

end
end

section
section
/-! # The three-blocks-per-pass loop (generated walk) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.M2 AesGcmDebian.Ctr
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem ctr_add (a : BitVec 32) (k j : Nat) :
    a + BitVec.ofNat 32 k + BitVec.ofNat 32 j = a + BitVec.ofNat 32 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem tr1 : (BitVec.zeroExtend 64 1#12).truncate 32 = BitVec.ofNat 32 1 := rfl
theorem tr2 : (BitVec.zeroExtend 64 2#12).truncate 32 = BitVec.ofNat 32 2 := rfl
theorem tr3 : (BitVec.zeroExtend 64 3#12).truncate 32 = BitVec.ofNat 32 3 := rfl

theorem k32 (a : BitVec 64) : a + 16#64 + 16#64 = a + BitVec.ofNat 64 (16 * 2) := by
  rw [BitVec.add_assoc]; rfl

/-- The five rounds after the round loop, as the three-block loop computes them (the first `AESMC`
writes another register). -/
theorem E_ins (c : Ctx) (i : Nat) :
    setTop c.V (bswap32 (ctr0 c.V + BitVec.ofNat 32 i)) = c.p i := rfl

set_option maxHeartbeats 4000000 in
/-- Offset 720: at least three blocks left, three counter blocks ready. -/
theorem loop3 (c : Ctx) (sp : BitVec 64) (Goal : State → Prop) (hexit : AtExit cpu c sp Goal)
    (fuel : Nat) : ∀ (k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128), c.n ≤ k + fuel → k + 3 ≤ c.n →
    Fix c r v → c.Mem m k → (P c.pl c.ex).CodeLoaded m →
    r 0#5 = c.I + BitVec.ofNat 64 (16 * k) → r 1#5 = c.O + BitVec.ofNat 64 (16 * k) →
    r 2#5 = BitVec.ofNat 64 (c.n - k - 3) → r 6#5 = w32 (BitVec.ofNat 32 (c.Nr - 6)) →
    r 7#5 = c.K + BitVec.ofNat 64 (16 * 2) →
    r 8#5 = w32 (ctr0 c.V + BitVec.ofNat 32 (k + 2)) →
    v 0#5 = c.p k → v 1#5 = c.p (k + 1) → v 18#5 = c.p (k + 2) →
    v 16#5 = c.Kv 0 → v 17#5 = c.Kv 1 →
    Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8592) r sp ps m v) Goal := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
  intro k r ps m v hfu hk hf hm hCL h0 h1 h2 h6 h7 h8 v0 v1 v18 v16 v17
  have hrun := c.hrun
  have hP := c.hP
  have hN := c.nr_cases
  have hnn := c.hn
  refine rounds3 c (c.p k) (c.p (k + 1)) (c.p (k + 2)) k ((c.Nr - 6) / 2) 0 r sp ps m v (by omega)
    (by omega) hm hCL (by rw [h6]; congr 2; omega) h7 v16 v17 v0 v1 v18 Goal ?_
  intro r' ps' v' a0 a1 a2 a16 a17 br bv
  have hf' : Fix c r' v' := hf.congr
    (fun i hi => br i (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide)))
    (fun i hi => bv i (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide))
      (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide))
      (fun e => hi (by subst e; decide)))
  have g0 : r' 0#5 = c.I + BitVec.ofNat 64 (16 * k) := by rw [br _ (by decide) (by decide), h0]
  have g1 : r' 1#5 = c.O + BitVec.ofNat 64 (16 * k) := by rw [br _ (by decide) (by decide), h1]
  have g2 : r' 2#5 = BitVec.ofNat 64 (c.n - k - 3) := by rw [br _ (by decide) (by decide), h2]
  have g8 : r' 8#5 = w32 (ctr0 c.V + BitVec.ofNat 32 (k + 2)) := by
    rw [br _ (by decide) (by decide), h8]
  have k3 := hf'.x3
  have k5 := hf'.x5
  have k6 := hf'.v6
  have k7 := hf'.v7
  have k20 := hf'.v20
  have k21 := hf'.v21
  have k22 := hf'.v22
  have k23 := hf'.v23
  have i0 := c.input hm k le_rfl (by omega) _ rfl
  have i1 := c.input hm (k + 1) (by omega) (by omega) _ rfl
  have i2 := c.input hm (k + 2) (by omega) (by omega) _ rfl
  have kk0 := c.key_read hm 0 (by omega) c.K (BitVec.add_zero _).symm
  have st0 := c.store hm (by omega) _ i0.2 (c.O + BitVec.ofNat 64 (16 * k)) rfl
  refine Reach.mk hrun (f8656 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8660 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8664 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8668 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8672 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, g0, add16]; exact i0.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g0, add16]
  refine Reach.mk hrun (f8676 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8680 hP hCL) (f8684 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8688 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, g0, add16]; exact i1.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g0, add16]
  refine Reach.mk hrun (f8692 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8696 hP hCL) (f8700 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8704 hP hCL) (f8708 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8712 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, g0, add16]; exact i2.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g0, add16]
  refine Reach.mk hrun (f8716 hP hCL) ?_
  rw [ex_mov 7#5 3#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8720 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8724 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8728 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8732 hP hCL) ?_
  rw [ex_addw 9#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8736 hP hCL) (f8740 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8744 hP hCL) (f8748 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8752 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8756 hP hCL) ?_
  rw [ex_addw 10#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8760 hP hCL) (f8764 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8768 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8772 hP hCL) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8776 hP hCL) (f8780 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8784 hP hCL) (f8788 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8792 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8796 hP hCL) ?_
  rw [ex_rev32 9#5 9#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8800 hP hCL) (f8804 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8808 hP hCL) ?_
  rw [ex_ins3 9#5 _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8812 hP hCL) ?_
  rw [ex_rev32 10#5 10#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8816 hP hCL) (f8820 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8824 hP hCL) (f8828 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8832 hP hCL) ?_
  rw [ex_ins3 10#5 _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8836 hP hCL) ?_
  rw [ex_rev32 12#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine pair' hrun (f8840 hP hCL) (f8844 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8848 hP hCL) ?_
  rw [ex_ins3 12#5 _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8852 hP hCL) ?_
  rw [ex_subs64 2#5 (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g2]
  refine Reach.mk hrun (f8856 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8860 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8864 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8868 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8872 hP hCL) ?_
  rw [ex_ld1_1_post _ 7#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, k3]; exact kk0.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, k3, kk0.2]
  refine Reach.mkC hrun hCL (f8876 hP hCL) fun hCL1 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same, g1, add16]; exact st0.1), pc4] at hCL1 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1, add16] at hCL1 ⊢
  have st1 := c.store st0.2 (by omega) _ i1.2 (c.O + BitVec.ofNat 64 (16 * (k + 1))) rfl
  refine Reach.mk hrun (f8880 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8884 hP hCL1) ?_
  rw [ex_movw 6#5 5#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mkC hrun hCL1 (f8888 hP hCL1) fun hCL2 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same, g1, add16]; exact st1.1), pc4] at hCL2 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1, add16] at hCL2 ⊢
  have st2 := c.store st1.2 (by omega) _ i2.2 (c.O + BitVec.ofNat 64 (16 * (k + 2))) rfl
  have kk1 := c.key_read st1.2 1 (by omega) (c.K + 16#64) rfl
  refine Reach.mk hrun (f8892 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, ctr_add, E_ins, E_tail]
  refine Reach.mk hrun (f8896 hP hCL2) ?_
  rw [ex_ld1_1_post _ 7#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same]; exact kk1.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, kk1.2]
  refine Reach.mkC hrun hCL2 (f8900 hP hCL2) fun hCL3 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same, g1, add16]; exact st2.1), pc4] at hCL3 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1, add16] at hCL3 ⊢
  try simp only [E_tail, ctr_add]
  have e64 : BitVec.zeroExtend 64 3#12 = (3#64 : BitVec 64) := rfl
  refine Reach.mk hrun (f8904 hP hCL3) ?_
  rw [ex_bcond, e64, cs_cmp]
  have t3 : (3#64 : BitVec 64).toNat = 3 := rfl
  have tx : (BitVec.ofNat 64 (c.n - k - 3)).toNat = c.n - k - 3 := by
    rw [BitVec.toNat_ofNat]; omega
  rw [t3, tx]
  by_cases hc : 3 ≤ c.n - k - 3
  · rw [decide_eq_true hc, if_pos rfl, back _ _ 8592 _ (by decide)]
    have x2 : BitVec.ofNat 64 (c.n - k - 3) - 3#64 = BitVec.ofNat 64 (c.n - (k + 3) - 3) := by
      rw [show c.n - k - 3 = (c.n - (k + 3) - 3) + 3 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    refine ih (k + 3) _ _ _ _ (by omega) (by omega) ?_ st2.2 hCL3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
      exact hf'
    all_goals simp (disch := decide) only [upd_ne, upd_same, x2, k32, tr1, tr2, tr3, ctr_add, Nat.add_assoc, Nat.reduceAdd]
    all_goals rfl
  · rw [decide_eq_false hc, if_neg (by decide), pc4]
    refine Reach.mk hrun (f8908 hP hCL3) ?_
    rw [ex_adds64 2#5 (by decide), pc4]
    simp (disch := decide) only [upd_ne, upd_same, e64, BitVec.sub_add_cancel]
    refine Reach.mk hrun (f8912 hP hCL3) ?_
    rw [ex_bcond, eq_adds _ (by omega)]
    by_cases hz : c.n - k - 3 = 0
    · rw [decide_eq_true hz, if_pos rfl, back _ _ 9104 _ (by decide)]
      refine hexit _ _ _ _ ?_ (by rw [show c.n = k + 3 by omega]; exact st2.2) hCL3
      repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
      exact hf'
    · rw [decide_eq_false hz, if_neg (by decide), pc4]
      refine Reach.mk hrun (f8916 hP hCL3) ?_
      rw [ex_cmp_imm 2#5 (by decide), pc4]
      simp (disch := decide) only [upd_ne, upd_same]
      refine Reach.mk hrun (f8920 hP hCL3) ?_
      rw [ex_movz64 12#5 (by decide), pc4]
      refine Reach.mk hrun (f8924 hP hCL3) ?_
      rw [ex_cselz _ 12#5 12#5 (by decide) (by decide), pc4, upd_same, eq_cmp]
      have x12 : (if decide (BitVec.ofNat 64 (c.n - k - 3) = BitVec.zeroExtend 64 1#12) = true
            then 0#64 else BitVec.zeroExtend 64 16#16) =
          BitVec.ofNat 64 (16 * (c.n - k - 3 - 1)) := by
        have : c.n - k - 3 = 1 ∨ c.n - k - 3 = 2 := by omega
        rcases this with h | h <;> rw [h] <;> rfl
      rw [x12]
      refine tail c sp Goal hexit (k + 3) (c.n - k - 3) (by omega) (by omega) _ _ _ _ ?_ st2.2 hCL3
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
        exact hf'
      all_goals simp (disch := decide) only [upd_ne, upd_same, k32, tr1, tr2, tr3, ctr_add, Nat.add_assoc, Nat.reduceAdd]
      all_goals rfl

end AesGcmDebianAll.Ctr32

end
end

section
section
/-! # The five-blocks-per-pass loop (generated walk) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.M2 AesGcmDebian.Ctr
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem tr4 : (BitVec.zeroExtend 64 4#12).truncate 32 = BitVec.ofNat 32 4 := rfl
theorem tr5 : (BitVec.zeroExtend 64 5#12).truncate 32 = BitVec.ofNat 32 5 := rfl

theorem ctr_sub (a : BitVec 32) (k j : Nat) :
    a + BitVec.ofNat 32 (k + j) - BitVec.ofNat 32 j = a + BitVec.ofNat 32 k := by
  rw [← ctr_add]; exact BitVec.add_sub_cancel _ _

set_option maxHeartbeats 4000000 in
/-- Offset 176: at least five blocks left, five counter blocks ready. -/
theorem loop5 (c : Ctx) (sp : BitVec 64) (Goal : State → Prop) (hexit : AtExit cpu c sp Goal)
    (fuel : Nat) : ∀ (k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128), c.n ≤ k + fuel → k + 5 ≤ c.n →
    Fix c r v → c.Mem m k → (P c.pl c.ex).CodeLoaded m →
    r 0#5 = c.I + BitVec.ofNat 64 (16 * k) → r 1#5 = c.O + BitVec.ofNat 64 (16 * k) →
    r 2#5 = BitVec.ofNat 64 (c.n - k - 5) → r 6#5 = w32 (BitVec.ofNat 32 (c.Nr - 6)) →
    r 7#5 = c.K + BitVec.ofNat 64 (16 * 2) →
    r 8#5 = w32 (ctr0 c.V + BitVec.ofNat 32 (k + 4)) →
    v 0#5 = c.p k → v 1#5 = c.p (k + 1) → v 18#5 = c.p (k + 2) → v 24#5 = c.p (k + 3) →
    v 25#5 = c.p (k + 4) → v 16#5 = c.Kv 0 → v 17#5 = c.Kv 1 →
    Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 8048) r sp ps m v) Goal := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
  intro k r ps m v hfu hk hf hm hCL h0 h1 h2 h6 h7 h8 v0 v1 v18 v24 v25 v16 v17
  have hrun := c.hrun
  have hP := c.hP
  have hN := c.nr_cases
  have hnn := c.hn
  refine rounds5 c (c.p k) (c.p (k + 1)) (c.p (k + 2)) (c.p (k + 3)) (c.p (k + 4)) k
    ((c.Nr - 6) / 2) 0 r sp ps m v (by omega) (by omega) hm hCL (by rw [h6]; congr 2; omega) h7
    v16 v17 v0 v1 v18 v24 v25 Goal ?_
  intro r' ps' v' a0 a1 a2 a3 a4 a16 a17 br bv
  have hf' : Fix c r' v' := hf.congr
    (fun i hi => br i (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide)))
    (fun i hi => bv i (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide))
      (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide))
      (fun e => hi (by subst e; decide)) (fun e => hi (by subst e; decide))
      (fun e => hi (by subst e; decide)))
  have g0 : r' 0#5 = c.I + BitVec.ofNat 64 (16 * k) := by rw [br _ (by decide) (by decide), h0]
  have g1 : r' 1#5 = c.O + BitVec.ofNat 64 (16 * k) := by rw [br _ (by decide) (by decide), h1]
  have g2 : r' 2#5 = BitVec.ofNat 64 (c.n - k - 5) := by rw [br _ (by decide) (by decide), h2]
  have g8 : r' 8#5 = w32 (ctr0 c.V + BitVec.ofNat 32 (k + 4)) := by
    rw [br _ (by decide) (by decide), h8]
  have k3 := hf'.x3
  have k5 := hf'.x5
  have k6 := hf'.v6
  have k7 := hf'.v7
  have k20 := hf'.v20
  have k21 := hf'.v21
  have k22 := hf'.v22
  have k23 := hf'.v23
  have i0 := c.input hm k le_rfl (by omega) _ rfl
  have i1 := c.input hm (k + 1) (by omega) (by omega) _ rfl
  have i2 := c.input hm (k + 2) (by omega) (by omega) _ rfl
  have i3 := c.input hm (k + 3) (by omega) (by omega) _ rfl
  have i4 := c.input hm (k + 4) (by omega) (by omega) _ rfl
  have kk0 := c.key_read hm 0 (by omega) c.K (BitVec.add_zero _).symm
  have kk1 := c.key_read hm 1 (by omega) (c.K + 16#64) rfl
  have st0 := c.store hm (by omega) _ i0.2 (c.O + BitVec.ofNat 64 (16 * k)) rfl
  refine Reach.mk hrun (f8144 hP hCL) ?_
  rw [ex_mov 7#5 3#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8148 hP hCL) (f8152 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8156 hP hCL) (f8160 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8164 hP hCL) (f8168 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8172 hP hCL) (f8176 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8180 hP hCL) (f8184 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8188 hP hCL) ?_
  rw [ex_ld1_1_post _ 7#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, k3]; exact kk0.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, k3, kk0.2]
  refine pair' hrun (f8192 hP hCL) (f8196 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8200 hP hCL) (f8204 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8208 hP hCL) (f8212 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8216 hP hCL) (f8220 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8224 hP hCL) (f8228 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8232 hP hCL) ?_
  rw [ex_ld1_1_post _ 7#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, k3]; exact kk1.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, k3, kk1.2]
  refine pair' hrun (f8236 hP hCL) (f8240 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8244 hP hCL) ?_
  rw [ex_addw 9#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8248 hP hCL) ?_
  rw [ex_addw 10#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8252 hP hCL) (f8256 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8260 hP hCL) ?_
  rw [ex_addw 12#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8264 hP hCL) ?_
  rw [ex_addw 13#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8268 hP hCL) (f8272 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8276 hP hCL) ?_
  rw [ex_addw 14#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8280 hP hCL) ?_
  rw [ex_rev32 9#5 9#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8284 hP hCL) (f8288 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8292 hP hCL) ?_
  rw [ex_rev32 10#5 10#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8296 hP hCL) ?_
  rw [ex_rev32 12#5 12#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8300 hP hCL) (f8304 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8308 hP hCL) ?_
  rw [ex_rev32 13#5 13#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8312 hP hCL) ?_
  rw [ex_rev32 14#5 14#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8316 hP hCL) (f8320 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8324 hP hCL) (f8328 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8332 hP hCL) (f8336 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8340 hP hCL) (f8344 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8348 hP hCL) (f8352 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8356 hP hCL) (f8360 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8364 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]; exact i0.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8368 hP hCL) (f8372 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8376 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]; exact i1.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8380 hP hCL) (f8384 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8388 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]; exact i2.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8392 hP hCL) (f8396 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8400 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]; exact i3.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]
  refine pair' hrun (f8404 hP hCL) (f8408 hP hCL) ?_
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8412 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]; exact i4.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g0, add16, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8416 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8420 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8424 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8428 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8432 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8436 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8440 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8444 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8448 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8452 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8456 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8460 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8464 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8468 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8472 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8476 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8480 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8484 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8488 hP hCL) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8492 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mkC hrun hCL (f8496 hP hCL) fun hCL1 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd]; exact st0.1), pc4] at hCL1 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd] at hCL1 ⊢
  refine Reach.mk hrun (f8500 hP hCL1) ?_
  rw [ex_ins3 9#5 _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  have st1 := c.store st0.2 (by omega) _ i1.2 (c.O + BitVec.ofNat 64 (16 * (k + 1))) rfl
  refine Reach.mkC hrun hCL1 (f8504 hP hCL1) fun hCL2 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd]; exact st1.1), pc4] at hCL2 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd] at hCL2 ⊢
  refine Reach.mk hrun (f8508 hP hCL2) ?_
  rw [ex_ins3 10#5 _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  have st2 := c.store st1.2 (by omega) _ i2.2 (c.O + BitVec.ofNat 64 (16 * (k + 2))) rfl
  refine Reach.mkC hrun hCL2 (f8512 hP hCL2) fun hCL3 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd]; exact st2.1), pc4] at hCL3 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd] at hCL3 ⊢
  refine Reach.mk hrun (f8516 hP hCL3) ?_
  rw [ex_ins3 12#5 _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  have st3 := c.store st2.2 (by omega) _ i3.2 (c.O + BitVec.ofNat 64 (16 * (k + 3))) rfl
  refine Reach.mkC hrun hCL3 (f8520 hP hCL3) fun hCL4 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd]; exact st3.1), pc4] at hCL4 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd] at hCL4 ⊢
  refine Reach.mk hrun (f8524 hP hCL4) ?_
  rw [ex_ins3 13#5 _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  have st4 := c.store st3.2 (by omega) _ i4.2 (c.O + BitVec.ofNat 64 (16 * (k + 4))) rfl
  refine Reach.mkC hrun hCL4 (f8528 hP hCL4) fun hCL5 => ?_
  rw [ex_st1_1_post _ 1#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd]; exact st4.1), pc4] at hCL5 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, g1, add16, Nat.add_assoc, Nat.reduceAdd] at hCL5 ⊢
  refine Reach.mk hrun (f8532 hP hCL5) ?_
  rw [ex_ins3 14#5 _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8536 hP hCL5) ?_
  rw [ex_movw 6#5 5#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, g8, k3, k5, k6, k7, k20, k21, k22, k23, a0, a1, a2, a3, a4, a16, a17, tr_w32, aesmc_rnd, tr1, tr2, tr3, tr4, tr5, ctr_add, E_ins, E_tail, Nat.add_assoc, Nat.reduceAdd]
  have z : (BitVec.ofNat 64 (c.n - k - 5) = 0#64) ↔ c.n - k - 5 = 0 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at this
      simp at this; omega
    · intro h; rw [h]
  refine Reach.mk hrun (f8540 hP hCL5) ?_
  rw [ex_cbz 2#5 (by decide)]
  simp (disch := decide) only [upd_ne, upd_same, g2]
  by_cases hz : c.n - k - 5 = 0
  · rw [if_pos (z.mpr hz), back _ _ 9104 _ (by decide)]
    refine hexit _ _ _ _ ?_ (by rw [show c.n = k + 5 by omega]; exact st4.2) hCL5
    repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
    exact hf'
  rw [if_neg (fun h => hz (z.mp h)), pc4]
  refine Reach.mk hrun (f8544 hP hCL5) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g8, tr_w32, tr5, ctr_add, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8548 hP hCL5) ?_
  rw [ex_subs64 2#5 (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, g2]
  refine Reach.mk hrun (f8552 hP hCL5) ?_
  have e5 : BitVec.zeroExtend 64 5#12 = (5#64 : BitVec 64) := rfl
  rw [ex_bcond, e5, cs_cmp]
  have t5 : (5#64 : BitVec 64).toNat = 5 := rfl
  have tx : (BitVec.ofNat 64 (c.n - k - 5)).toNat = c.n - k - 5 := by
    rw [BitVec.toNat_ofNat]; omega
  rw [t5, tx]
  by_cases hc : 5 ≤ c.n - k - 5
  · rw [decide_eq_true hc, if_pos rfl, back _ _ 8048 _ (by decide)]
    have x2 : BitVec.ofNat 64 (c.n - k - 5) - 5#64 = BitVec.ofNat 64 (c.n - (k + 5) - 5) := by
      rw [show c.n - k - 5 = (c.n - (k + 5) - 5) + 5 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    refine ih (k + 5) _ _ _ _ (by omega) (by omega) ?_ st4.2 hCL5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
      exact hf'
    all_goals simp (disch := decide) only [upd_ne, upd_same, x2, k32, Nat.add_assoc, Nat.reduceAdd]
    all_goals rfl
  rw [decide_eq_false hc, if_neg (by decide), pc4]
  refine Reach.mk hrun (f8556 hP hCL5) ?_
  rw [ex_add_imm 2#5 2#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, e5, BitVec.sub_add_cancel]
  refine Reach.mk hrun (f8560 hP hCL5) ?_
  rw [ex_subw 8#5 8#5 (by decide) (by decide), pc4]
  have e9 : ctr0 c.V + BitVec.ofNat 32 (k + 9) - BitVec.ofNat 32 5 =
      ctr0 c.V + BitVec.ofNat 32 (k + 4) := ctr_sub _ (k + 4) 5
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, tr5, e9]
  refine Reach.mk hrun (f8564 hP hCL5) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f8568 hP hCL5) ?_
  rw [ex_movz64 12#5 (by decide), pc4]
  refine Reach.mk hrun (f8572 hP hCL5) ?_
  rw [ex_cselz _ 12#5 12#5 (by decide) (by decide), pc4, upd_same, cc_cmp]
  refine Reach.mk hrun (f8576 hP hCL5) ?_
  have e2 : BitVec.zeroExtend 64 2#12 = (2#64 : BitVec 64) := rfl
  have t2 : (2#64 : BitVec 64).toNat = 2 := rfl
  rw [ex_bcond, e2, ls_cmp, t2, tx]
  by_cases hc2 : c.n - k - 5 ≤ 2
  · rw [decide_eq_true hc2, if_pos rfl, back _ _ 8928 _ (by decide)]
    have x12 : (if decide (c.n - k - 5 < 2) = true then 0#64 else BitVec.zeroExtend 64 16#16) =
        BitVec.ofNat 64 (16 * (c.n - k - 5 - 1)) := by
      have : c.n - k - 5 = 1 ∨ c.n - k - 5 = 2 := by omega
      rcases this with h | h <;> rw [h] <;> rfl
    rw [x12]
    refine tail c sp Goal hexit (k + 5) (c.n - k - 5) (by omega) (by omega) _ _ _ _ ?_ st4.2 hCL5
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
      exact hf'
    all_goals simp (disch := decide) only [upd_ne, upd_same, k32, Nat.add_assoc, Nat.reduceAdd]
    all_goals rfl
  rw [decide_eq_false hc2, if_neg (by decide), pc4]
  refine Reach.mk hrun (f8580 hP hCL5) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f8584 hP hCL5) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, tr3, ctr_add, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8588 hP hCL5) ?_
  rw [ex_b, back _ _ 8592 _ (by decide)]
  have x3 : BitVec.ofNat 64 (c.n - k - 5) - BitVec.zeroExtend 64 3#12 =
      BitVec.ofNat 64 (c.n - (k + 5) - 3) := by
    rw [show c.n - k - 5 = (c.n - (k + 5) - 3) + 3 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [x3]
  refine loop3 c sp Goal hexit c.n (k + 5) _ _ _ _ (by omega) (by omega) ?_ st4.2 hCL5
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · repeat (first | refine Fix.updr ?_ _ _ (by decide) | refine Fix.updv ?_ _ _ (by decide))
    exact hf'
  all_goals simp (disch := decide) only [upd_ne, upd_same, k32, Nat.add_assoc, Nat.reduceAdd]
  all_goals rfl

end AesGcmDebianAll.Ctr32

end
end

section
section
/-! # Entry, exit and the contract of `aes_v8_ctr32_encrypt_blocks` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Ctr32

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]
open AesGcmDebian.Ctr AesGcmDebian.M2

/-- The three input/output modes: an owned output buffer, and the input readable at every offset
that has not been overwritten. -/
theorem io_split {m : Memory} {io : Option Bool} {inp out : BitVec 64}
    {x o : List (BitVec 8)} {Rest : SepProp} (h : m ⊨ ioPre io inp out x o ∗ Rest)
    (hl : o.length = x.length) :
    ∃ (buf : List (BitVec 8)) (J : SepProp), buf.length = x.length ∧
      (m ⊨ (out ↦ₛ buf) ∗ J ∗ Rest) ∧
      ∀ (m' : Memory) (y : List (BitVec 8)), (m' ⊨ (out ↦ₛ y) ∗ J ∗ Rest) →
        (∀ off, y.drop off = buf.drop off →
          Readable m' (inp + BitVec.ofNat 64 off) (x.drop off)) ∧
        m' ⊨ ioPost io inp out x y ∗ Rest := by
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
    refine ⟨x, emp, rfl, Satisfies.of_eq h (by rw [emp_sepConj]), fun m' y h' => ?_⟩
    rw [emp_sepConj] at h'
    refine ⟨fun off e => ?_, h'⟩
    rw [← e]
    exact tk (readable_of_rw h') off
  | some ro =>
    simp only [ioPre] at h
    refine ⟨o, bytesIn ro inp x, hl, Satisfies.of_eq h (by ac_rfl), fun m' y h' => ?_⟩
    refine ⟨fun off _ => ?_, ?_⟩
    · exact tk (readable_of_bytesIn (ro := ro) (F := (out ↦ₛ y) ∗ Rest)
        (Satisfies.of_eq h' (by ac_rfl))) off
    · simp only [ioPost]
      exact Satisfies.of_eq h' (by ac_rfl)

theorem read32_top (m : Memory) (a : BitVec 64) :
    m.read32 (a + 12#64) = (m.read128 a).extractLsb' 96 32 := by
  unfold Memory.read128 Memory.read32 Memory.read64
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem read32_rounds {m : Memory} {a : BitVec 64} {ks : List (BitVec 8)} {N : Nat}
    (h : Readable m a ks) (hl : ks.length = 244) (hn : ks.drop 240 = leBytes 4 (BitVec.ofNat 32 N)) :
    m.read32 (a + 240#64) = BitVec.ofNat 32 N := by
  refine AesGcmPort.eq_of_bytes fun j hj => ?_
  rw [AesGcmPort.read32_byte _ _ _ (by omega), show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl,
    add_add_ofNat, read8_of h _ (by omega)]
  have e := congrArg (fun l : List (BitVec 8) => l[j]?) hn
  simp only [List.getElem?_drop] at e
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp [leBytes]; omega)] at e
  rw [Option.some.inj e]
  simp [leBytes, AesGcmPort.byte]

/-- The two saved registers in the frame. -/
def saved (s0 : State) : List (BitVec 8) :=
  unpack64 (s0.regs.regs 29#5) ++ unpack64 (s0.regs.regs 30#5)

theorem saved_length (s0 : State) : (saved s0).length = 16 := by simp [saved]

theorem read64_saved {m : Memory} {F : BitVec 64} {s0 : State} {H : SepProp}
    (h : m ⊨ (F ↦ₛ saved s0) ∗ H) : m.read64 F = s0.regs.regs 29#5 ∧ m.canRead F 8 = true := by
  have h' : m ⊨ (F ↦₆₄ s0.regs.regs 29#5) ∗
      ((F + BitVec.ofNat 64 8) ↦ₛ unpack64 (s0.regs.regs 30#5)) ∗ H := by
    unfold saved at h
    rw [pointsToBytes_append, unpack64_length, ← pointsTo64_eq_bytes] at h
    exact Satisfies.of_eq h (by ac_rfl)
  exact ⟨(sat64_read h').1, (sat64_read h').2.1⟩

/-- The frame as owned bytes. -/
theorem frame_open {m : Memory} {a : BitVec 64} {H : SepProp} (h : m ⊨ memRegion a 16 ∗ H) :
    ∃ bs : List (BitVec 8), bs.length = 16 ∧ m ⊨ (a ↦ₛ bs) ∗ H := by
  have h' := sat_sep_mono h (memRegion_entails_bytes a 16 (by decide))
  rw [sepExists_sepConj] at h'
  obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc] at hb
  obtain ⟨hl, hb⟩ := sat_pure_sep.mp hb
  exact ⟨bs, hl, hb⟩

/-- Offset 1232: restore `x29` and return. -/
theorem atExit (c : Ctx) (F : BitVec 64) (H : SepProp)
    (hR : c.Rest = (F ↦ₛ saved c.s0) ∗ H) (hF : F = c.s0.sp - 16#64)
    (hal : (c.s0.sp &&& 0b1111#64) = 0#64) (Goal : State → Prop)
    (k : ∀ r ps m v, Fix c r v → c.Mem m c.n →
      Goal (mkS c.s0 (c.s0.regs.regs 30#5) (upd r 29#5 (c.s0.regs.regs 29#5)) c.s0.sp ps m v)) :
    AtExit cpu c F Goal := by
  intro r ps m v hf hm hCL
  have hrun := c.hrun
  have hP := c.hP
  have halF : (F &&& 0b1111#64) = 0#64 := by
    rw [hF]; exact al16_sub c.s0.sp 16 rfl (by decide) hal
  have h' : m ⊨ (F ↦ₛ saved c.s0) ∗ (c.O ↦ₛ c.y c.n) ∗ c.J ∗ H := by
    have := hm
    unfold Ctx.Mem at this
    rw [hR] at this
    exact Satisfies.of_eq this (by ac_rfl)
  obtain ⟨rd, cr⟩ := read64_saved h'
  refine Reach.mk hrun (f9104 hP hCL) ?_
  rw [ex_ldr_post_sp 29#5 (by decide) _ halF cr, pc4, rd]
  refine Reach.mk hrun (f9108 hP hCL) ?_
  rw [ex_ret]
  have e1 : upd r 29#5 (c.s0.regs.regs 29#5) 30#5 = c.s0.regs.regs 30#5 := by
    rw [upd_ne _ _ (by decide)]; exact hf.x30
  have e2 : F + 16#64 = c.s0.sp := by rw [hF]; exact BitVec.sub_add_cancel _ _
  rw [e1, e2]
  exact Reach.done (k r ps m v hf hm)

theorem nr_vals : ∀ N ∈ [10, 12, 14],
    shift64 (w32 (BitVec.ofNat 32 N - BitVec.ofNat 32 4)) .LSL 4 = BitVec.ofNat 64 (16 * (N - 4)) ∧
    BitVec.ofNat 32 N - BitVec.ofNat 32 4 - BitVec.ofNat 32 2 = BitVec.ofNat 32 (N - 6) := by
  decide +kernel

theorem r17 : (16#5 + 1#5 : BitVec 5) = 17#5 := rfl
theorem r21 : (20#5 + 1#5 : BitVec 5) = 21#5 := rfl
theorem r23 : (22#5 + 1#5 : BitVec 5) = 23#5 := rfl

theorem tr4' : (BitVec.zeroExtend 64 4#12).truncate 32 = BitVec.ofNat 32 4 := rfl

set_option maxHeartbeats 4000000 in
/-- From offset 20 (`ld1 {v0.4s}, [x4]`) to the loops. `x29`, `x5`, `x8` already set up. -/
theorem entry (c : Ctx) (F : BitVec 64) (Goal : State → Prop) (hexit : AtExit cpu c F Goal)
    (X4 : BitVec 64) (m : Memory) (hm : c.Mem m 0) (hCL : (P c.pl c.ex).CodeLoaded m)
    (hn1 : 1 ≤ c.n) (hV : c.V = m.read128 X4) (hVr : m.canRead X4 16 = true)
    (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
    (h0 : r 0#5 = c.I) (h1 : r 1#5 = c.O) (h2 : r 2#5 = BitVec.ofNat 64 c.n) (h3 : r 3#5 = c.K)
    (h4 : r 4#5 = X4) (h5 : r 5#5 = w32 (BitVec.ofNat 32 c.Nr))
    (h8 : r 8#5 = w32 (c.V.extractLsb' 96 32))
    (h30 : r 30#5 = c.s0.regs.regs 30#5)
    (hhigh : ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 29#5 → r i = c.s0.regs.regs i)
    (vhigh : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 → v i = c.s0.vregs.regs i) :
    Reach cpu (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 7892) r F ps m v) Goal := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  have hrun := c.hrun
  have hP := c.hP
  have hN := c.nr_cases
  have hnn := c.hn
  have hKm : Readable m c.K c.ks := c.hKs m _ hm
  have k0 := c.Kv_bytes hKm 0 (by omega)
  have k1 := c.Kv_bytes hKm 1 (by omega)
  have k4 := c.Kv_bytes hKm (c.Nr - 4) (by omega)
  have k3' := c.Kv_bytes hKm (c.Nr - 3) (by omega)
  have k2' := c.Kv_bytes hKm (c.Nr - 2) (by omega)
  have k1' := c.Kv_bytes hKm (c.Nr - 1) (by omega)
  have kN := c.Kv_bytes hKm c.Nr le_rfl
  have z : c.K + BitVec.ofNat 64 (16 * 0) = c.K := BitVec.add_zero _
  rw [z] at k0
  have two : ∀ a : BitVec 64, ∀ j, m.canRead (a + BitVec.ofNat 64 (16 * j)) 16 = true →
      a = c.K → j + 1 ≤ c.Nr → m.canRead (a + BitVec.ofNat 64 (16 * j)) 32 = true := by
    intro a j _ ha hj
    subst ha
    have hl := c.hksl
    exact canRead_slice hKm (16 * j) 32 (by omega)
  have c01 : m.canRead c.K 32 = true := by
    have := two c.K 0 (by rw [z]; exact k0.1) rfl (by omega)
    rwa [z] at this
  have c43 := two c.K (c.Nr - 4) k4.1 rfl (by omega)
  have c21 := two c.K (c.Nr - 2) k2'.1 rfl (by omega)
  have nv := nr_vals c.Nr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hN)
  have n1 : c.K + BitVec.ofNat 64 (16 * (c.Nr - 4)) + 16#64 =
      c.K + BitVec.ofNat 64 (16 * (c.Nr - 3)) := by
    rw [add16, show c.Nr - 4 + 1 = c.Nr - 3 by omega]
  have n2 : c.K + BitVec.ofNat 64 (16 * (c.Nr - 4)) + 32#64 =
      c.K + BitVec.ofNat 64 (16 * (c.Nr - 2)) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat]; congr 2; try omega
  have n3 : c.K + BitVec.ofNat 64 (16 * (c.Nr - 2)) + 16#64 =
      c.K + BitVec.ofNat 64 (16 * (c.Nr - 1)) := by
    rw [add16, show c.Nr - 2 + 1 = c.Nr - 1 by omega]
  have n4 : c.K + BitVec.ofNat 64 (16 * (c.Nr - 2)) + 32#64 =
      c.K + BitVec.ofNat 64 (16 * c.Nr) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat]; congr 2; try omega
  have e12 : BitVec.zeroExtend 64 2#12 = (2#64 : BitVec 64) := rfl
  refine Reach.mk hrun (f7892 hP hCL) ?_
  rw [ex_ld1_1 _ 4#5 _ _ (by decide) (by rw [h4]; exact hVr), pc4, h4, ← hV]
  refine Reach.mk hrun (f7896 hP hCL) ?_
  rw [ex_ld1_2 _ 3#5 _ _ (by decide) (by rw [h3]; exact c01), pc4, h3, k0.2.1,
    show c.K + 16#64 = c.K + BitVec.ofNat 64 (16 * 1) from rfl, k1.2.1, r17]
  refine Reach.mk hrun (f7900 hP hCL) ?_
  rw [ex_subw 5#5 5#5 (by decide) (by decide), pc4, h5, tr_w32, tr4']
  refine Reach.mk hrun (f7904 hP hCL) ?_
  rw [ex_movz64 12#5 (by decide), pc4]
  refine Reach.mk hrun (f7908 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, h2, e12]
  refine Reach.mk hrun (f7912 hP hCL) ?_
  rw [ex_add_shift 7#5 3#5 5#5 (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, h3, nv.1]
  refine Reach.mk hrun (f7916 hP hCL) ?_
  rw [ex_subw 5#5 5#5 (by decide) (by decide), pc4]
  have tr2' : (BitVec.zeroExtend 64 2#12).truncate 32 = BitVec.ofNat 32 2 := rfl
  rw [e12] at tr2'
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, e12, tr2', nv.2]
  refine Reach.mk hrun (f7920 hP hCL) ?_
  rw [ex_ld1_2_post _ 7#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same]; exact c43), pc4]
  simp (disch := decide) only [upd_ne, upd_same, n1, n2, k4.2.1, k3'.2.1, r21]
  refine Reach.mk hrun (f7924 hP hCL) ?_
  rw [ex_ld1_2_post _ 7#5 _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same]; exact c21), pc4]
  simp (disch := decide) only [upd_ne, upd_same, n3, n4, k2'.2.1, k1'.2.1, r23]
  refine Reach.mk hrun (f7928 hP hCL) ?_
  rw [ex_ld1_1 _ 7#5 _ _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same]; exact kN.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, kN.2.1]
  refine Reach.mk hrun (f7932 hP hCL) ?_
  rw [ex_add_imm 7#5 3#5 (by decide) (by decide), pc4]
  have e32 : BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 (16 * 2) := rfl
  simp (disch := decide) only [upd_ne, upd_same, h3, e32]
  refine Reach.mk hrun (f7936 hP hCL) ?_
  rw [ex_movw 6#5 5#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32]
  refine Reach.mk hrun (f7940 hP hCL) ?_
  have t2 : (2#64 : BitVec 64).toNat = 2 := rfl
  have tx : (BitVec.ofNat 64 c.n).toNat = c.n := by rw [BitVec.toNat_ofNat]; omega
  rw [ex_cselz _ 12#5 12#5 (by decide) (by decide), pc4, cc_cmp, tx, t2]
  simp (disch := decide) only [upd_ne, upd_same]
  have c0 : bswap32 (c.V.extractLsb' 96 32) = ctr0 c.V + BitVec.ofNat 32 0 :=
    (BitVec.add_zero _).symm
  refine Reach.mk hrun (f7944 hP hCL) ?_
  rw [ex_rev32 8#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, h8, tr_w32, c0]
  refine Reach.mk hrun (f7948 hP hCL) ?_
  rw [ex_vmov, pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f7952 hP hCL) ?_
  rw [ex_addw 10#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, tr1, ctr_add, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f7956 hP hCL) ?_
  rw [ex_vmov, pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f7960 hP hCL) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, tr2, tr2', ctr_add, Nat.add_assoc,
    Nat.reduceAdd]
  refine Reach.mk hrun (f7964 hP hCL) ?_
  rw [ex_vmov, pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f7968 hP hCL) ?_
  rw [ex_rev32 10#5 10#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32]
  refine Reach.mk hrun (f7972 hP hCL) ?_
  rw [ex_ins3 10#5 _ (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, E_ins]
  have p0 : c.V = c.p 0 := by
    have e : bswap32 (ctr0 c.V + BitVec.ofNat 32 0) = c.V.extractLsb' 96 32 := by
      rw [← c0, bswap32_bswap32]
    unfold Ctx.p ctrReg setTop
    rw [e]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h : i < 96
    · simp [h, BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]
    · simp [h, BitVec.getLsbD_extractLsb', show 96 + (i - 96) = i by omega,
        show i - 96 < 32 by omega, -BitVec.getLsbD_eq_getElem]
  refine Reach.mk hrun (f7976 hP hCL) ?_
  rw [ex_bcond, ls_cmp, tx, t2]
  by_cases hs : c.n ≤ 2
  · rw [decide_eq_true hs, if_pos rfl, back _ _ 8928 _ (by decide)]
    have x12 : (if decide (c.n < 2) = true then 0#64 else BitVec.zeroExtend 64 16#16) =
        BitVec.ofNat 64 (16 * (c.n - 1)) := by
      have : c.n = 1 ∨ c.n = 2 := by omega
      rcases this with h | h <;> rw [h] <;> rfl
    rw [x12]
    refine tail c F Goal hexit 0 c.n (by omega) (by omega) _ _ _ _ ?_ hm hCL
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · constructor
      all_goals first
        | (intro i hi h29
           have ne : ∀ k : BitVec 5, k.toNat < 19 → i ≠ k := fun k hk e => by subst e; omega
           simp only [upd_ne _ _ (ne 5#5 (by decide)), upd_ne _ _ (ne 12#5 (by decide)),
             upd_ne _ _ (ne 7#5 (by decide)), upd_ne _ _ (ne 6#5 (by decide)),
             upd_ne _ _ (ne 8#5 (by decide)), upd_ne _ _ (ne 10#5 (by decide))]
           exact hhigh i hi h29)
        | (intro i hi hi'
           have ne : ∀ k : BitVec 5, k.toNat < 8 ∨ 16 ≤ k.toNat → i ≠ k :=
             fun k hk e => by subst e; omega
           simp only [upd_ne _ _ (ne 0#5 (by decide)), upd_ne _ _ (ne 1#5 (by decide)),
             upd_ne _ _ (ne 6#5 (by decide)), upd_ne _ _ (ne 7#5 (by decide)),
             upd_ne _ _ (ne 16#5 (by decide)), upd_ne _ _ (ne 17#5 (by decide)),
             upd_ne _ _ (ne 18#5 (by decide)), upd_ne _ _ (ne 20#5 (by decide)),
             upd_ne _ _ (ne 21#5 (by decide)), upd_ne _ _ (ne 22#5 (by decide)),
             upd_ne _ _ (ne 23#5 (by decide))]
           exact vhigh i hi hi')
        | (simp (disch := decide) only [upd_ne, upd_same, h3, h30]; done)
        | (simp (disch := decide) only [upd_ne, upd_same]; rfl)
    all_goals simp (disch := decide) only [upd_ne, upd_same, h0, h1, h2]
    all_goals first | exact (BitVec.add_zero _).symm | exact p0 | rfl
  rw [decide_eq_false hs, if_neg (by decide), pc4]
  refine Reach.mk hrun (f7980 hP hCL) ?_
  rw [ex_rev32 12#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32]
  refine Reach.mk hrun (f7984 hP hCL) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4]
  have x3 : BitVec.ofNat 64 c.n - BitVec.zeroExtend 64 3#12 = BitVec.ofNat 64 (c.n - 3) := by
    rw [show BitVec.ofNat 64 c.n = BitVec.ofNat 64 (c.n - 3) + BitVec.ofNat 64 3 by
      rw [← BitVec.ofNat_add]; congr 1; omega]
    exact BitVec.add_sub_cancel _ _
  simp (disch := decide) only [upd_ne, upd_same, h2, x3]
  refine Reach.mk hrun (f7988 hP hCL) ?_
  rw [ex_ins3 12#5 _ (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, E_ins]
  refine Reach.mk hrun (f7992 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4]
  have e32' : BitVec.zeroExtend 64 32#12 = (32#64 : BitVec 64) := rfl
  simp (disch := decide) only [upd_ne, upd_same, e32']
  refine Reach.mk hrun (f7996 hP hCL) ?_
  have t32 : (32#64 : BitVec 64).toNat = 32 := rfl
  have tx3 : (BitVec.ofNat 64 (c.n - 3)).toNat = c.n - 3 := by rw [BitVec.toNat_ofNat]; omega
  rw [ex_bcond, cc_cmp, tx3, t32]
  by_cases h32 : c.n - 3 < 32
  · rw [decide_eq_true h32, if_pos rfl, back _ _ 8592 _ (by decide)]
    refine loop3 c F Goal hexit c.n 0 _ _ _ _ (by omega) (by omega) ?_ hm hCL
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · constructor
      all_goals first
        | (intro i hi h29
           have ne : ∀ k : BitVec 5, k.toNat < 19 → i ≠ k := fun k hk e => by subst e; omega
           simp only [upd_ne _ _ (ne 2#5 (by decide)), upd_ne _ _ (ne 5#5 (by decide)),
             upd_ne _ _ (ne 12#5 (by decide)),
             upd_ne _ _ (ne 7#5 (by decide)), upd_ne _ _ (ne 6#5 (by decide)),
             upd_ne _ _ (ne 8#5 (by decide)), upd_ne _ _ (ne 10#5 (by decide))]
           exact hhigh i hi h29)
        | (intro i hi hi'
           have ne : ∀ k : BitVec 5, k.toNat < 8 ∨ 16 ≤ k.toNat → i ≠ k :=
             fun k hk e => by subst e; omega
           simp only [upd_ne _ _ (ne 0#5 (by decide)), upd_ne _ _ (ne 1#5 (by decide)),
             upd_ne _ _ (ne 6#5 (by decide)), upd_ne _ _ (ne 7#5 (by decide)),
             upd_ne _ _ (ne 16#5 (by decide)), upd_ne _ _ (ne 17#5 (by decide)),
             upd_ne _ _ (ne 18#5 (by decide)), upd_ne _ _ (ne 20#5 (by decide)),
             upd_ne _ _ (ne 21#5 (by decide)), upd_ne _ _ (ne 22#5 (by decide)),
             upd_ne _ _ (ne 23#5 (by decide))]
           exact vhigh i hi hi')
        | (simp (disch := decide) only [upd_ne, upd_same, h3, h30]; done)
        | (simp (disch := decide) only [upd_ne, upd_same]; rfl)
    all_goals simp (disch := decide) only [upd_ne, upd_same, h0, h1]
    all_goals first | exact (BitVec.add_zero _).symm | exact p0 | rfl
  rw [decide_eq_false h32, if_neg (by decide), pc4]
  refine Reach.mk hrun (f8000 hP hCL) ?_
  rw [ex_addw 13#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, tr1, ctr_add, Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk hrun (f8004 hP hCL) ?_
  rw [ex_addw 14#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, tr2, tr2', ctr_add, Nat.add_assoc,
    Nat.reduceAdd]
  refine Reach.mk hrun (f8008 hP hCL) ?_
  rw [ex_vmov, pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f8012 hP hCL) ?_
  rw [ex_rev32 13#5 13#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32]
  refine Reach.mk hrun (f8016 hP hCL) ?_
  rw [ex_vmov, pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f8020 hP hCL) ?_
  rw [ex_rev32 14#5 14#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32]
  refine Reach.mk hrun (f8024 hP hCL) ?_
  rw [ex_ins3 13#5 _ (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, E_ins]
  refine Reach.mk hrun (f8028 hP hCL) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4]
  have x5 : BitVec.ofNat 64 (c.n - 3) - BitVec.zeroExtend 64 2#12 = BitVec.ofNat 64 (c.n - 5) := by
    rw [show BitVec.ofNat 64 (c.n - 3) = BitVec.ofNat 64 (c.n - 5) + BitVec.ofNat 64 2 by
      rw [← BitVec.ofNat_add]; congr 1; omega]
    exact BitVec.add_sub_cancel _ _
  rw [e12] at x5
  simp (disch := decide) only [upd_ne, upd_same, e12, x5]
  refine Reach.mk hrun (f8032 hP hCL) ?_
  rw [ex_ins3 14#5 _ (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, E_ins]
  refine Reach.mk hrun (f8036 hP hCL) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr_w32, e12, tr2, tr2', ctr_add, Nat.add_assoc,
    Nat.reduceAdd]
  refine Reach.mk hrun (f8040 hP hCL) ?_
  rw [ex_b, back _ _ 8048 _ (by decide)]
  refine loop5 c F Goal hexit c.n 0 _ _ _ _ (by omega) (by omega) ?_ hm hCL
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · constructor
    all_goals first
      | (intro i hi h29
         have ne : ∀ k : BitVec 5, k.toNat < 19 → i ≠ k := fun k hk e => by subst e; omega
         simp only [upd_ne _ _ (ne 2#5 (by decide)), upd_ne _ _ (ne 5#5 (by decide)),
           upd_ne _ _ (ne 12#5 (by decide)), upd_ne _ _ (ne 13#5 (by decide)),
           upd_ne _ _ (ne 14#5 (by decide)),
           upd_ne _ _ (ne 7#5 (by decide)), upd_ne _ _ (ne 6#5 (by decide)),
           upd_ne _ _ (ne 8#5 (by decide)), upd_ne _ _ (ne 10#5 (by decide))]
         exact hhigh i hi h29)
      | (intro i hi hi'
         have ne : ∀ k : BitVec 5, k.toNat < 8 ∨ 16 ≤ k.toNat → i ≠ k :=
           fun k hk e => by subst e; omega
         simp only [upd_ne _ _ (ne 0#5 (by decide)), upd_ne _ _ (ne 1#5 (by decide)),
           upd_ne _ _ (ne 6#5 (by decide)), upd_ne _ _ (ne 7#5 (by decide)),
           upd_ne _ _ (ne 16#5 (by decide)), upd_ne _ _ (ne 17#5 (by decide)),
           upd_ne _ _ (ne 18#5 (by decide)), upd_ne _ _ (ne 20#5 (by decide)),
           upd_ne _ _ (ne 21#5 (by decide)), upd_ne _ _ (ne 22#5 (by decide)),
           upd_ne _ _ (ne 23#5 (by decide)), upd_ne _ _ (ne 24#5 (by decide)),
           upd_ne _ _ (ne 25#5 (by decide))]
         exact vhigh i hi hi')
      | (simp (disch := decide) only [upd_ne, upd_same, h3, h30]; done)
      | (simp (disch := decide) only [upd_ne, upd_same]; rfl)
  all_goals simp (disch := decide) only [upd_ne, upd_same, h0, h1]
  all_goals first | exact (BitVec.add_zero _).symm | exact p0 | rfl

theorem valid (cpu : V2.Cpu) [HasBits cpu] (pl : Placement) (ex : String → Option (State → State)) (env : EnvOk pl ex) :
    ∀ (g : Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
        List (BitVec 8) × List (BitVec 8)) (R : SepProp) (s0 : State),
      s0.pc = pl.base + BitVec.ofNat 64 7872 → s0.status = .Running →
      (s0.mem ⊨ (ctr32Spec 16).pre g s0 ∗ roData pl ∗ R) →
      (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
      Reach cpu (P pl ex) s0 (Done pl (ctr32Spec 16) g R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES] cpu := HasBits.h
  intro g R s0 hpc hrun hpre hal hCL
  obtain ⟨io, roK, roV, key, ks, x, o, ivb⟩ := g
  have hP := placeable env
  simp only [ctr32Spec] at hpre
  set D := roData pl with hD
  set X0 := s0.readReg64 .x0 with hX0
  set X1 := s0.readReg64 .x1 with hX1
  set X2 := s0.readReg64 .x2 with hX2
  set X3 := s0.readReg64 .x3 with hX3
  set X4 := s0.readReg64 .x4 with hX4
  have hpre' : s0.mem ⊨ ⌜KeySchedOk key ks ∧ 1 ≤ X2.toNat ∧ x.length = 16 * X2.toNat ∧
      x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧ ivb.length = 16⌝ ∗
      (memRegion (s0.sp - 16#64) 16 ∗ ioPre io X0 X1 x o ∗ bytesIn roK X3 ks ∗
        bytesIn roV X4 ivb ∗ D ∗ R) :=
    Satisfies.of_eq hpre (by
      rw [show stackFrame s0 16 = memRegion (s0.sp - 16#64) 16 from rfl]
      simp only [sepConj_assoc]
      congr 1
      ac_rfl)
  obtain ⟨⟨⟨hkl, hksl, hek, hnr⟩, hn1, hxl, hx36, hol, hivl⟩, hm⟩ := sat_pure_sep.mp hpre'
  have e0 : s0.regs.regs 0#5 = X0 := (readGpr_eq s0 0#5 (by decide)).symm
  have e1 : s0.regs.regs 1#5 = X1 := (readGpr_eq s0 1#5 (by decide)).symm
  have e2 : s0.regs.regs 2#5 = X2 := (readGpr_eq s0 2#5 (by decide)).symm
  have e3 : s0.regs.regs 3#5 = X3 := (readGpr_eq s0 3#5 (by decide)).symm
  have e4 : s0.regs.regs 4#5 = X4 := (readGpr_eq s0 4#5 (by decide)).symm
  clear_value X0 X1 X2 X3 X4 D
  -- the frame
  obtain ⟨bs, hbl, hb⟩ := frame_open hm
  have w1 := sat_write64' hb 0 (by omega) (s0.regs.regs 29#5)
  have l1 : (splice bs 0 (unpack64 (s0.regs.regs 29#5))).length = 16 := by
    rw [splice_length _ _ _ (by simp; omega), hbl]
  have w2 := sat_write64' w1.2 8 (by omega) (s0.regs.regs 30#5)
  have c2 := (sat_write64' hb 8 (by omega) (s0.regs.regs 30#5)).1
  have esv : splice (splice bs 0 (unpack64 (s0.regs.regs 29#5))) 8 (unpack64 (s0.regs.regs 30#5)) =
      saved s0 := by
    unfold saved splice
    simp only [List.take_zero, List.nil_append, unpack64_length, Nat.zero_add]
    have a : (unpack64 (s0.regs.regs 29#5) ++ bs.drop 8).take 8 = unpack64 (s0.regs.regs 29#5) :=
      List.take_left' (unpack64_length _)
    have b : (unpack64 (s0.regs.regs 29#5) ++ bs.drop 8).drop (8 + 8) = [] :=
      List.drop_of_length_le (by simp; omega)
    rw [a, b, List.append_nil]
  rw [esv] at w2
  have z0 : s0.sp - 16#64 + BitVec.ofNat 64 0 = s0.sp - 16#64 := BitVec.add_zero _
  rw [z0] at w1 w2
  have es : s0.sp + 18446744073709551600#64 = s0.sp - 16#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have es2 : s0.sp - 16#64 + 8#64 = s0.sp - 16#64 + BitVec.ofNat 64 8 := rfl
  have hs : s0 = mkS s0 (pl.base + BitVec.ofNat 64 7872) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs := by rw [← hpc]; exact (mkS_self s0).symm
  refine Reach.congr hs.symm ?_
  refine Reach.mk hrun (f7872 hP hCL) ?_
  rw [ex_hint, pc4]
  refine Reach.mkC hrun hCL (f7876 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [es]; exact w1.1)
    (by rw [es, es2]; exact c2), pc4, es, es2] at hCL1 ⊢
  simp only [mkS_mem] at hCL1 ⊢
  generalize hm1 : (s0.mem.write64 (s0.sp - 16#64) (s0.regs.regs 29#5)).write64
    (s0.sp - 16#64 + BitVec.ofNat 64 8) (s0.regs.regs 30#5) = m1 at w2 hCL1 ⊢
  have w3 : m1 ⊨ ioPre io X0 X1 x o ∗ (((s0.sp - 16#64) ↦ₛ saved s0) ∗ bytesIn roK X3 ks ∗
      bytesIn roV X4 ivb ∗ D ∗ R) :=
    Satisfies.of_eq w2.2 (by ac_rfl)
  obtain ⟨buf, J, hbuf, hm0, hio⟩ := io_split w3 hol
  have rks : ∀ (m : Memory) (y : List (BitVec 8)),
      (m ⊨ (X1 ↦ₛ y) ∗ J ∗ (((s0.sp - 16#64) ↦ₛ saved s0) ∗ bytesIn roK X3 ks ∗
        bytesIn roV X4 ivb ∗ D ∗ R)) → Readable m X3 ks := by
    intro m y h
    exact readable_of_bytesIn (ro := roK) (F := (X1 ↦ₛ y) ∗ J ∗ ((s0.sp - 16#64) ↦ₛ saved s0) ∗
      bytesIn roV X4 ivb ∗ D ∗ R) (Satisfies.of_eq h (by ac_rfl))
  have rks0 : Readable s0.mem X3 ks :=
    readable_of_bytesIn (ro := roK) (F := memRegion (s0.sp - 16#64) 16 ∗ ioPre io X0 X1 x o ∗
      bytesIn roV X4 ivb ∗ D ∗ R) (Satisfies.of_eq hm (by ac_rfl))
  have riv : Readable m1 X4 ivb :=
    readable_of_bytesIn (ro := roV) (F := (X1 ↦ₛ buf) ∗ J ∗ ((s0.sp - 16#64) ↦ₛ saved s0) ∗
      bytesIn roK X3 ks ∗ D ∗ R) (Satisfies.of_eq hm0 (by ac_rfl))
  have hn32 : X2.toNat ≤ 2 ^ 32 := by omega
  let c : Ctx := {
    pl := pl, ex := ex, s0 := s0, hP := hP, hrun := hrun, I := X0, O := X1, K := X3,
    key := key, ks := ks, x := x, buf := buf, V := m1.read128 X4, n := X2.toNat, J := J,
    Rest := ((s0.sp - 16#64) ↦ₛ saved s0) ∗ bytesIn roK X3 ks ∗ bytesIn roV X4 ivb ∗ D ∗ R,
    hkl := hkl, hksl := hksl, hek := hek, hxl := hxl, hn := hn32, hbl := hbuf,
    hIn := fun m y h => (hio m y h).1, hKs := rks, hKs0 := rks0 }
  have cm : c.Mem m1 0 := by
    have e : c.y 0 = buf := by simp [Ctx.y, out, c]
    unfold Ctx.Mem
    rw [e]
    exact hm0
  have hVr : m1.canRead X4 16 = true := by
    have := canRead_slice riv 0 16 (by omega)
    simpa using this
  have hVb : L16 (m1.read128 X4) = ivb := by
    have h := L16_read128_at riv 0 (by omega)
    rw [show X4 + BitVec.ofNat 64 0 = X4 from BitVec.add_zero _] at h
    rw [List.drop_zero, List.take_of_length_le (by omega)] at h
    exact h
  have rks1 : Readable m1 X3 ks := rks m1 buf hm0
  have hr240 : m1.canRead (X3 + 240#64) 4 = true := canRead_slice rks1 240 4 (by omega)
  have hv240 : m1.read32 (X3 + 240#64) = BitVec.ofNat 32 c.Nr := read32_rounds rks1 hksl hnr
  have hr12 : m1.canRead (X4 + 12#64) 4 = true := canRead_slice riv 12 4 (by omega)
  refine Reach.mk hrun (f7880 hP hCL1) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4]
  refine Reach.mk hrun (f7884 hP hCL1) ?_
  rw [ex_ldrw 5#5 3#5 (by decide) (by decide) _ (by
    simp (disch := decide) only [upd_ne, e3]; exact hr240), pc4]
  simp (disch := decide) only [upd_ne, upd_same, e3, hv240]
  refine Reach.mk hrun (f7888 hP hCL1) ?_
  rw [ex_ldrw 8#5 4#5 (by decide) (by decide) _ (by
    simp (disch := decide) only [upd_ne, e4]; exact hr12), pc4]
  simp (disch := decide) only [upd_ne, upd_same, e4, read32_top]
  refine entry c (s0.sp - 16#64) _ ?_ X4 m1 cm hCL1 hn1 rfl hVr _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl)
  rotate_left
  · simp (disch := decide) only [upd_ne]; exact e0
  · simp (disch := decide) only [upd_ne]; exact e1
  · simp (disch := decide) only [upd_ne]; rw [e2]; exact (by simp : X2 = BitVec.ofNat 64 X2.toNat)
  · simp (disch := decide) only [upd_ne]; exact e3
  · simp (disch := decide) only [upd_ne]; exact e4
  · simp (disch := decide) only [upd_ne, upd_same]
  · simp (disch := decide) only [upd_same]; rfl
  · simp (disch := decide) only [upd_ne]; rfl
  · intro i hi h29
    have ne : ∀ k : BitVec 5, k.toNat < 19 → i ≠ k := fun k hk e => by subst e; omega
    show upd (upd (upd s0.regs.regs 29#5 _) 5#5 _) 8#5 _ i = s0.regs.regs i
    rw [upd_ne _ _ (ne 8#5 (by decide)), upd_ne _ _ (ne 5#5 (by decide)), upd_ne _ _ h29]
  refine atExit c _ (bytesIn roK X3 ks ∗ bytesIn roV X4 ivb ∗ D ∗ R) rfl rfl hal _ ?_
  intro r ps m v hf hmn
  refine done_of_mkS (s1 := s0) hrun rfl rfl (fun k h1 h2 => ?_) (fun k h1 h2 => ?_) ?_
  · by_cases h : k = 29#5
    · subst h; rw [upd_same]
    · rw [upd_ne _ _ h]; exact hf.high k h1 h
  · exact congrArg _ (hf.vhigh k h1 h2)
  have hfin := (hio m _ hmn).2
  have ey : c.y c.n = gctr key (blockOfBytes ivb) x := by
    have a : c.buf.drop (16 * c.n) = [] := by
      apply List.drop_of_length_le
      have := c.hbl; have := c.hxl; omega
    have b : c.icb = blockOfBytes ivb := by
      unfold Ctx.icb
      exact congrArg blockOfBytes hVb
    rw [Ctx.y, a, List.append_nil, b]
    exact (gctr_eq_out key (blockOfBytes ivb) x c.n c.hxl).symm
  rw [ey] at hfin
  have fr := sat_sep_mono (P := (s0.sp - 16#64) ↦ₛ saved s0) (P' := memRegion (s0.sp - 16#64) 16)
    (Q := ioPost io X0 X1 x (gctr key (blockOfBytes ivb) x) ∗ bytesIn roK X3 ks ∗
      bytesIn roV X4 ivb ∗ D ∗ R)
    (Satisfies.of_eq hfin (by ac_rfl)) (by
      have h := bytes_entails_memRegion (s0.sp - 16#64) (saved s0)
      rwa [saved_length] at h)
  simp only [ctr32Spec]
  rw [← hD, ← hX0, ← hX1, ← hX3, ← hX4,
    show stackFrame s0 16 = memRegion (s0.sp - 16#64) 16 from rfl]
  exact Satisfies.of_eq fr (by simp only [sepConj_assoc]; ac_rfl)

end AesGcmDebianAll.Ctr32

namespace AesGcmDebianAll

open Arm64 Arm64.Obj AesGcmDebianAll.Ctr32

theorem split_req {m : Memory} {ψ : Prop} {X D R : SepProp}
    (h : m ⊨ (⌜ψ⌝ ∗ X) ∗ D ∗ R) : ψ ∧ m ⊨ X ∗ D ∗ R := by
  have h' : m ⊨ ⌜ψ⌝ ∗ (X ∗ D ∗ R) := Satisfies.of_eq h (by ac_rfl)
  exact sat_pure_sep.mp h'

theorem publicOk_aes_v8_ctr32_encrypt_blocks_dev :
    publicOk "aes_v8_ctr32_encrypt_blocks" (onCpu ReqAes (AesGcmDebian.ctr32Spec 16)) := by
  refine AesGcmAllFw.publicOk_of 7872 (by unfold opensslDebianAesGcmAllLib; decide +kernel)
    (by unfold opensslDebianAesGcmAllText; decide +kernel)
    (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE g R s0 hpc hrun hpre hal hCL => ?_
  simp only [onCpu, withPure] at hpre
  obtain ⟨hreq, hpre⟩ := split_req hpre
  haveI : AesGcmDebianAll.Ctr32.HasBits cpu := ⟨fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    exacts [hreq.1.1, hreq.1.2, hreq.2]⟩
  exact Ctr32.valid cpu pl ex hE g R s0 hpc hrun hpre hal hCL

end AesGcmDebianAll

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "aes_v8_ctr32_encrypt_blocks" (onCpu ReqAes (AesGcmDebian.ctr32Spec 16)) := by
  apply AesGcmDebianAll.publicOk_aes_v8_ctr32_encrypt_blocks_dev <;> assumption

end
