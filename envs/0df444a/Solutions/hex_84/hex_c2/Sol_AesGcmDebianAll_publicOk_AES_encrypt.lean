-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_AES_encrypt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:49:52.680372+00:00
-- url     : https://prove2.me/submissions/d19f6094-5fc9-4412-a398-c60c6b6c466c

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Theorems.hex_2e.hex_43.Thm_AesGcmDebianAll_tEncrypt_eq_encrypt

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

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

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

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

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

theorem mkS_regs' (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) :
    (mkS s0 pc r sp ps m v).regs = ⟨r⟩ := rfl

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

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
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
/-! # `AES_encrypt`: the code slice (text offset 70080, 241 words) and instruction stepping -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

abbrev F : Nat := 70080

def words : List (BitVec 32) := [
  0xd503233f#32,
  0xa9bb7bfd#32,
  0x90000007#32,
  0x910000e7#32,
  0x910003fd#32,
  0xaa0203e6#32,
  0xa90153f3#32,
  0x913000e8#32,
  0x912000e9#32,
  0xa9025bf5#32,
  0xa90363f7#32,
  0xb940f04d#32,
  0xf90023f9#32,
  0x13017dad#32,
  0x2940100f#32,
  0x510005ac#32,
  0x29410003#32,
  0x9100058c#32,
  0x2941144a#32,
  0x5ac009ef#32,
  0x29402c4e#32,
  0x5ac00884#32,
  0x5ac00863#32,
  0x5ac00800#32,
  0x4a0a0063#32,
  0x8b0c144c#32,
  0x510005ad#32,
  0x4a0e01ef#32,
  0x4a0b0084#32,
  0x4a050000#32,
  0x911000ea#32,
  0x1400002c#32,
  0x2a0303eb#32,
  0xb86f792f#32,
  0xb8777943#32,
  0x2a1903f9#32,
  0x2a1803f8#32,
  0x2a1203f2#32,
  0x4a0301ef#32,
  0xb8707923#32,
  0xb86e7950#32,
  0x2a1e03fe#32,
  0xb86b794e#32,
  0x2a0403f1#32,
  0xb8737953#32,
  0x4a100063#32,
  0xb87878eb#32,
  0x2a0503e5#32,
  0xb8767924#32,
  0x2a1503f5#32,
  0xb8797910#32,
  0x2a1403f4#32,
  0x4a130084#32,
  0xb87278f3#32,
  0x4a0b0210#32,
  0xb87e790b#32,
  0xb87178f2#32,
  0x4a13016b#32,
  0xb8657905#32,
  0x29404cd1#32,
  0x4a1200a5#32,
  0xb8607920#32,
  0x4a1101ef#32,
  0xb87478f4#32,
  0x294144d2#32,
  0x4a0e0000#32,
  0xb875790e#32,
  0x4a130084#32,
  0x4a120063#32,
  0x4a110000#32,
  0x4a1401ce#32,
  0x4a1001ef#32,
  0x4a0e0084#32,
  0x4a0b0063#32,
  0x4a050000#32,
  0xd3505c85#32,
  0xd3483c6e#32,
  0xd3483df3#32,
  0x92401c18#32,
  0x53187c11#32,
  0xd3483c14#32,
  0xd3505c00#32,
  0xb86e78ee#32,
  0x92401c75#32,
  0xb8657905#32,
  0x53187df0#32,
  0x53187c99#32,
  0x53187c72#32,
  0x92401c96#32,
  0xd3505c63#32,
  0xd3483c84#32,
  0xd3505deb#32,
  0x4a0e00a5#32,
  0xb860790e#32,
  0x92401df7#32,
  0xb87378e0#32,
  0xb8757955#32,
  0xb8717931#32,
  0x4a0001ce#32,
  0xb8787958#32,
  0x29424cc0#32,
  0x4a150231#32,
  0xb8707930#32,
  0xb8637915#32,
  0xb86b790b#32,
  0x4a180210#32,
  0xb86478e3#32,
  0x4a000210#32,
  0xb879792f#32,
  0x4a1000a5#32,
  0xb8777957#32,
  0x4a03016b#32,
  0xb8767956#32,
  0x294300c3#32,
  0x4a1701ef#32,
  0xb8727932#32,
  0x4a1301ef#32,
  0xb87478f4#32,
  0x4a000220#32,
  0x4a160252#32,
  0x4a0b0000#32,
  0x4a1402a4#32,
  0x4a030243#32,
  0x4a0f0084#32,
  0x4a0e0063#32,
  0x910080c6#32,
  0x53187caf#32,
  0x12001cb3#32,
  0xd3483cb2#32,
  0xd3505c99#32,
  0x53187c96#32,
  0x12001c8e#32,
  0xd3483c78#32,
  0x12001c17#32,
  0xd3505c75#32,
  0xd3483c14#32,
  0x53187c70#32,
  0xd3505c1e#32,
  0xd3505ca5#32,
  0xd3483c84#32,
  0x12001c63#32,
  0x53187c00#32,
  0xeb0c00df#32,
  0x54fff221#32,
  0x91008042#32,
  0x52800406#32,
  0x2a1903f9#32,
  0x2a1803f8#32,
  0xb877790c#32,
  0x2a1503f5#32,
  0x9ba609a2#32,
  0xb86f78e6#32,
  0xb879794d#32,
  0x12001d8c#32,
  0xb878792b#32,
  0x12081cc6#32,
  0x12101dad#32,
  0x2a1403f4#32,
  0xb940004f#32,
  0x2a0d00c6#32,
  0x12181d6b#32,
  0xb875794d#32,
  0x4a0f018c#32,
  0x4a0b00c6#32,
  0x4a0c00c6#32,
  0xb87678eb#32,
  0x5ac008c6#32,
  0xb9000026#32,
  0xb874792c#32,
  0x12101dad#32,
  0xb8737906#32,
  0x2a1e03fe#32,
  0xb940044f#32,
  0x12081d6b#32,
  0x2a0d016b#32,
  0x12181d8c#32,
  0x12001cc6#32,
  0x2a1203f2#32,
  0x4a0f00c6#32,
  0x4a0c016b#32,
  0xb87e794d#32,
  0x4a06016b#32,
  0xb87078e6#32,
  0x5ac0096b#32,
  0xb900042b#32,
  0x12101dad#32,
  0xb872792c#32,
  0x12081cc6#32,
  0xb86e790b#32,
  0x2a0d00c6#32,
  0xb940084d#32,
  0x2a0503e5#32,
  0x12181d8c#32,
  0x12001d6b#32,
  0x4a0c00c6#32,
  0x4a0d016b#32,
  0x2a0403e4#32,
  0x4a0b00c6#32,
  0xb86078e0#32,
  0xb8657947#32,
  0x5ac008c5#32,
  0xb9000825#32,
  0x12081c00#32,
  0xb8647924#32,
  0x12101ce5#32,
  0xb8637903#32,
  0x2a050000#32,
  0xb9400c46#32,
  0x12181c84#32,
  0x12001c62#32,
  0x4a040000#32,
  0x4a060042#32,
  0x4a020000#32,
  0xf94023f9#32,
  0x5ac00800#32,
  0xa9425bf5#32,
  0xb9000c20#32,
  0xa94363f7#32,
  0xa94153f3#32,
  0xa8c57bfd#32,
  0xd50323bf#32,
  0xd2800000#32,
  0xd2800001#32,
  0xd2800002#32,
  0xd2800003#32,
  0xd2800004#32,
  0xd2800005#32,
  0xd2800006#32,
  0xd2800007#32,
  0xd2800008#32,
  0xd2800009#32,
  0xd280000a#32,
  0xd280000b#32,
  0xd280000c#32,
  0xd280000d#32,
  0xd280000e#32,
  0xd280000f#32,
  0xd2800010#32,
  0xd2800011#32,
  0xd2800012#32,
  0xd65f03c0#32]

theorem words_length : words.length = 241 := by unfold words; rfl

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

theorem nr1 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F ∨ F + 8 ≤ r.off)) = true := by decide +kernel

theorem nr2 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F + 16 ∨ F + 16 + 948 ≤ r.off)) = true := by decide +kernel

theorem lookup_enc : Arm64.Obj.lookup "AES_encrypt" opensslDebianAesGcmAllText.symbols = some F := by
  unfold opensslDebianAesGcmAllText F; decide +kernel

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat)
    (hk : k < 2 ∨ (4 ≤ k ∧ k < 241)) (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F + 4 * k)) = some ins := by
  have hlen := words_length
  have hk' : k < words.length := by omega
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  rcases hk with hk | hk
  · exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
      ⟨rfl, by unfold F; omega, by unfold F; omega⟩
      (relocAt_none_of_range (len := 8) (off := F + 4 * k) nr1 (by unfold F; omega) (by unfold F; omega)) hd
  · exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
      ⟨rfl, by unfold F; omega, by unfold F; omega⟩
      (relocAt_none_of_range (F := F + 16) (len := 948) (off := F + 4 * k) nr2 (by unfold F; omega) (by unfold F; omega)) hd

end

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # Instruction lemmas for the integer code of `AES_encrypt` not in the framework -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldr32_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + (r k <<< 2)) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 2))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + (r k <<< 2))).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr32_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht,
    hn, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp32 (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 4 = true)
    (hr2 : m.canRead (r n + off + 4#64) 4 = true) :
    execInstWithSvc svc (.ldp .W32 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd (upd r a ((m.read32 (r n + off)).zeroExtend 64)) b
          ((m.read32 (r n + off + 4#64)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_str32_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn, hk]

theorem ex_orr32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ||| (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn, hk]

theorem ex_and_imm32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
    State.readReg32, hd, hn]

theorem bf_ne2 : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := by decide
theorem bf_eq1 : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
theorem bf_eq2 : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := by decide

theorem sub32_eq (x y : BitVec 32) :
    BitVec.setWidth 32 (1#33 + (BitVec.setWidth 33 (~~~y) + BitVec.setWidth 33 x)) = x - y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.toNat_sub]
  have hx := x.isLt; have hy := y.isLt
  omega

theorem ex_lsr32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 24 31) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((((r n).truncate 32) >>> 24).zeroExtend 64)) sp ps m v := by
  have e : ∀ x : BitVec 64, (((x.truncate 32).zeroExtend 64 >>> 24).truncate 32).zeroExtend 64 =
      ((x.truncate 32) >>> 24).zeroExtend 64 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, BitVec.getLsbD_ushiftRight]
    intro _ _; omega
  simp [execInstWithSvc, execBitfield, evalBitfield, State.readReg, State.writeReg,
    State.readReg32, hd, hn, e, bf_eq1]

theorem ex_asr32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W32 .SBFM (.gpr d) (.gpr n) 1 31) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((((r n).truncate 32).sshiftRight 1).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execBitfield, evalBitfield, State.readReg, State.writeReg,
    State.readReg32, hd, hn, bf_eq2, bf_ne2]

theorem ex_ubfx64 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (s : Nat) (hs : s = 8 ∨ s = 16) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) s (s + 7)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n) >>> s) &&& 0xff#64)) sp ps m v := by
  rcases hs with rfl | rfl <;>
  simp [execInstWithSvc, execBitfield, evalBitfield, State.readReg, State.writeReg, hd, hn]

theorem ex_rev32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((rev32_64 ((r n).truncate 32 |>.zeroExtend 64)).truncate 32
        |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execDataProc1, State.readReg, State.writeReg, State.readReg32, hd, hn]

theorem ex_sub32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((((r n).truncate 32) - (imm.zeroExtend 32)).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, AddWithCarry32, sub32_eq, hd, hn]

theorem ex_umaddl (d n k a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (ha : a ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr k) (.gpr a))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (r a + ((r n).truncate 32).zeroExtend 64 * ((r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execDataProc3, State.readReg, State.writeReg, State.readReg32,
    State.readReg64, mkS_regs', RegFile.read, hd, hn, hk, ha]

end exec

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The T-tables in `.rodata` of `aes_core.o` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

abbrev asym : String := "libcrypto_lib_aes_core:.rodata"

abbrev tbl0 : List (BitVec 8) := opensslDebianAesGcmAllPlacedData9

/-- The tables in memory order: `Te2`, `Te3`, `Te0`, `Te1`. -/
def teT (t : Nat) : Nat → BitVec 32 :=
  match t with
  | 0 => te2
  | 1 => te3
  | 2 => te0
  | _ => te1

/-- The words of the four tables in memory order. -/
def tblWords : List (BitVec 32) := (List.range 1024).map fun k => teT (k / 256) (k % 256)

theorem tbl_slice : (tbl0.drop 0).take (4 * tblWords.length) = tblWords.flatMap bytesOfWordLE := by
  unfold tbl0 opensslDebianAesGcmAllPlacedData9 tblWords teT; decide +kernel

theorem tblWords_length : tblWords.length = 1024 := by simp [tblWords]

/-- Byte `k` of word `i` of a slice of words, in the bytes. -/
theorem byte_of_slice (W : List (BitVec 32)) (i : Nat) (hi : i < W.length) (code : List (BitVec 8))
    (h : (code.drop 0).take (4 * W.length) = W.flatMap bytesOfWordLE) (k : Nat) (hk : k < 4) :
    code.getD (4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
  simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
    if_pos (show 4 * i + k < 4 * W.length by omega)] at this
  rw [Nat.zero_add] at this
  rw [List.getD_eq_getElem?_getD, this]
  have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
    rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
    simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    have : 8 * k + j < 32 := by omega
    simp [hj, this]; omega
  rw [e]; rfl

theorem tbl_length : tbl0.length = 8496 := by
  unfold tbl0 opensslDebianAesGcmAllPlacedData9; decide +kernel

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The read-only data lent to `AES_encrypt`: the `.rodata` object of `aes_core.o` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-- The other read-only data objects. -/
def roRest (pl : Placement) : SepProp :=
  sepAll (((opensslDebianAesGcmAllData.take 9 ++ opensslDebianAesGcmAllData.drop 10).filter
      (·.readOnly)).map fun d => pl.ρ d.sym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl d)

theorem sepAll_cons' (p : SepProp) (l : List SepProp) (h : l ≠ []) : sepAll (p :: l) = p ∗ sepAll l := by
  cases l with
  | nil => exact absurd rfl h
  | cons y ys => rfl

theorem sepAll_ins : ∀ (l1 l2 : List SepProp) (x : SepProp), l2 ≠ [] →
    sepAll (l1 ++ x :: l2) = x ∗ sepAll (l1 ++ l2)
  | [], l2, x, h => by simpa using sepAll_cons' x l2 h
  | a :: t, l2, x, h => by
    have h1 : t ++ x :: l2 ≠ [] := by simp
    have h2 : t ++ l2 ≠ [] := by
      intro e
      simp only [List.append_eq_nil_iff] at e
      exact h e.2
    rw [List.cons_append, List.cons_append, sepAll_cons' a _ h1, sepAll_cons' a _ h2,
      sepAll_ins t l2 x h]
    ac_rfl

theorem rest_ne : (((opensslDebianAesGcmAllData.drop 10).filter (·.readOnly)).map fun d =>
    d.sym) ≠ [] := by decide +kernel

theorem roData_eq (pl : Placement) : roData pl = (pl.ρ asym ↦ᵣ tbl0) ∗ roRest pl := by
  have h : opensslDebianAesGcmAllLib.data = opensslDebianAesGcmAllData := by
    unfold opensslDebianAesGcmAllLib; rfl
  have hd : opensslDebianAesGcmAllData = opensslDebianAesGcmAllData.take 9 ++
      opensslDebianAesGcmAllData[9] :: opensslDebianAesGcmAllData.drop 10 := by
    decide +kernel
  have hro : opensslDebianAesGcmAllData[9].readOnly = true := by decide +kernel
  have hne : (((opensslDebianAesGcmAllData.drop 10).filter (·.readOnly)).map fun d =>
      pl.ρ d.sym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl d) ≠ [] := by
    intro e
    apply rest_ne
    have := congrArg List.length e
    simp only [List.length_map] at this
    exact List.length_eq_zero_iff.mp (by simpa using this)
  unfold roData roRest
  rw [h]
  conv_lhs => rw [hd]
  simp only [List.filter_append, List.map_append, List.filter_cons, hro, if_true, List.map_cons]
  rw [sepAll_ins _ _ _ hne]
  rfl

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # Reading the tables and the key schedule -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem eq32_of_bytes {x y : BitVec 32}
    (h : ∀ j < 4, x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := h (i / 8) (by omega)
  have e := congrArg (fun z : BitVec 8 => z.getLsbD (i % 8)) this
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 8),
    show 8 * (i / 8) + i % 8 = i by omega] using e

/-- A 32-bit load inside readable bytes, as the word they spell (little-endian). -/
theorem read32_eq_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (w : BitVec 32)
    (e : ∀ j (hj : j < 4), bs[off + j]'(by omega) = w.extractLsb' (8 * j) 8) :
    m.read32 (a + BitVec.ofNat 64 off) = w :=
  eq32_of_bytes fun j hj => by rw [read32_of h off hn j hj, e j hj]

/-- Entry `i` of table `t` (in memory order `Te2, Te3, Te0, Te1`): readable and the word. -/
theorem tbl_read32 {m : Memory} {T : BitVec 64} (h : Readable m T tbl0) (t i : Nat) (ht : t < 4)
    (hi : i < 256) :
    m.canRead (T + BitVec.ofNat 64 (1024 * t + 4 * i)) 4 = true ∧
      m.read32 (T + BitVec.ofNat 64 (1024 * t + 4 * i)) = teT t i := by
  have hl : tbl0.length = 8496 := tbl_length
  refine ⟨canRead_slice h _ 4 (by omega), read32_eq_of h _ (by omega) _ fun j hj => ?_⟩
  have hk : 256 * t + i < tblWords.length := by rw [tblWords_length]; omega
  have := byte_of_slice tblWords (256 * t + i) hk tbl0 tbl_slice j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
  simp only [Option.getD_some] at this
  have e0 : tbl0[1024 * t + 4 * i + j]'(by omega) = tbl0[4 * (256 * t + i) + j]'(by omega) := by
    congr 1; omega
  rw [e0, this]
  have e1 : (256 * t + i) / 256 = t := by omega
  have e2 : (256 * t + i) % 256 = i := by omega
  simp [tblWords, e1, e2]

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # Stepping `AES_encrypt` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-- `pc` at instruction `k` of the function. -/
def A (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

theorem A4 {pl : Placement} (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

/-- Branch targets. -/
theorem br {pl : Placement} (k k' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (F + 4 * k) + off = BitVec.ofNat 64 (F + 4 * k')) :
    A pl k + off = A pl k' := by
  unfold A; rw [BitVec.add_assoc, h]

/-- The state at instruction `k` with registers `r`, stack pointer `sp`, flags `ps`, memory `m`. -/
abbrev St (pl : Placement) (s0 : State) (k : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) : State :=
  mkS s0 (A pl k) r sp ps m s0.vregs.regs

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem go (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 2 ∨ (4 ≤ k ∧ k < 241))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {Q : State → Prop} (ins : Instr)
    (hd : words[k]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 k r sp ps m) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r sp ps m) Q :=
  Reach.step hrun (ft hE hC k hk ins hd) he h hg

/-- A 32-bit store: the new memory is generalized (it is the old one with the word written). -/
theorem goS (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 2 ∨ (4 ≤ k ∧ k < 241))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {Q : State → Prop}
    (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hd : words[k]?.bind decode = some (.str .W32 (.gpr t) (.Offset (.gpr n) off)))
    (hw : m.canWrite (r n + off) 4 = true)
    (h : ∀ (M' : Memory) (w : BitVec 32), w = (r t).truncate 32 → M' = m.write32 (r n + off) w →
      (P pl ex).CodeLoaded M' → Reach cpu (P pl ex) (St pl s0 (k + 1) r sp ps M') Q)
    (hg : Gate cpu (.str .W32 (.gpr t) (.Offset (.gpr n) off)) := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r sp ps m) Q := by
  refine Reach.mkC hrun hC (ft hE hC k hk _ hd) ?_ hg
  rw [ex_str32_off t n ht hn off hw]
  intro hc
  rw [A4]
  exact h _ _ rfl rfl hc

/-- `stp xa, xb, [sp, #off]!`. -/
theorem goStpPre (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 2 ∨ (4 ≤ k ∧ k < 241))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {Q : State → Prop}
    (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64)
    (hd : words[k]?.bind decode = some (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)))
    (hw1 : m.canWrite (sp + off) 8 = true) (hw2 : m.canWrite (sp + off + 8#64) 8 = true)
    (h : ∀ (M' : Memory) (w1 w2 : BitVec 64), w1 = r a → w2 = r b →
      M' = (m.write64 (sp + off) w1).write64 (sp + off + 8#64) w2 →
      (P pl ex).CodeLoaded M' → Reach cpu (P pl ex) (St pl s0 (k + 1) r (sp + off) ps M') Q)
    (hg : Gate cpu (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r sp ps m) Q := by
  refine Reach.mkC hrun hC (ft hE hC k hk _ hd) ?_ hg
  rw [ex_stp64_pre_sp a b ha hb off hal hw1 hw2]
  intro hc
  rw [A4]
  exact h _ _ _ rfl rfl rfl hc

/-- `stp xa, xb, [sp, #off]`. -/
theorem goStp (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 2 ∨ (4 ≤ k ∧ k < 241))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {Q : State → Prop}
    (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64)
    (hd : words[k]?.bind decode = some (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)))
    (hw1 : m.canWrite (sp + off) 8 = true) (hw2 : m.canWrite (sp + off + 8#64) 8 = true)
    (h : ∀ (M' : Memory) (w1 w2 : BitVec 64), w1 = r a → w2 = r b →
      M' = (m.write64 (sp + off) w1).write64 (sp + off + 8#64) w2 →
      (P pl ex).CodeLoaded M' → Reach cpu (P pl ex) (St pl s0 (k + 1) r sp ps M') Q)
    (hg : Gate cpu (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r sp ps m) Q := by
  refine Reach.mkC hrun hC (ft hE hC k hk _ hd) ?_ hg
  rw [ex_stp64_sp a b ha hb off hal hw1 hw2]
  intro hc
  rw [A4]
  exact h _ _ _ rfl rfl rfl hc

/-- `str xa, [sp, #off]`. -/
theorem goStr64 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 2 ∨ (4 ≤ k ∧ k < 241))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {Q : State → Prop}
    (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64)
    (hd : words[k]?.bind decode = some (.str .X64 (.gpr a) (.Offset .sp off)))
    (hw : m.canWrite (sp + off) 8 = true)
    (h : ∀ (M' : Memory) (w : BitVec 64), w = r a → M' = m.write64 (sp + off) w →
      (P pl ex).CodeLoaded M' → Reach cpu (P pl ex) (St pl s0 (k + 1) r sp ps M') Q)
    (hg : Gate cpu (.str .X64 (.gpr a) (.Offset .sp off)) := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r sp ps m) Q := by
  refine Reach.mkC hrun hC (ft hE hC k hk _ hd) ?_ hg
  rw [ex_str64_sp a ha off hal hw]
  intro hc
  rw [A4]
  exact h _ _ rfl rfl hc

end

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # Bytes of words and the T-table rounds as functions of four words -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem byteOf_lt (w : BitVec 32) (k : Nat) : byteOf w k < 256 := Nat.mod_lt _ (by decide)

theorem bo_getLsbD (w : BitVec 32) (k : Nat) (i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (byteOf w k)).getLsbD i = (decide (i < 8) && w.getLsbD (24 - 8 * k + i)) := by
  unfold byteOf
  rw [BitVec.getLsbD_ofNat, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
  simp [BitVec.getLsbD, hi]

theorem h255 : ∀ i, i < 64 → (255#64).getLsbD i = decide (i < 8) := by
  intro i hi
  interval_cases i <;> decide

theorem ub16 (w : BitVec 32) :
    ((w.zeroExtend 64) >>> 16) &&& 0xff#64 = BitVec.ofNat 64 (byteOf w 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bo_getLsbD _ _ _ hi]
  simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [h255 i hi]
  by_cases h : i < 8
  · simp [h]; try omega
  · simp [h]

theorem ub8 (w : BitVec 32) :
    ((w.zeroExtend 64) >>> 8) &&& 0xff#64 = BitVec.ofNat 64 (byteOf w 2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bo_getLsbD _ _ _ hi]
  simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [h255 i hi]
  by_cases h : i < 8
  · simp [h]; try omega
  · simp [h]

theorem and32 (w : BitVec 32) : (w &&& 0xff#32).zeroExtend 64 = BitVec.ofNat 64 (byteOf w 3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bo_getLsbD _ _ _ hi]
  simp [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  rw [h255 i hi]
  by_cases h : i < 8
  · simp [h]; try omega
  · simp [h]

theorem and64 (w : BitVec 32) : (w.zeroExtend 64) &&& 0xff#64 = BitVec.ofNat 64 (byteOf w 3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bo_getLsbD _ _ _ hi]
  simp [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  rw [h255 i hi]
  by_cases h : i < 8
  · simp [h]; try omega
  · simp [h]

theorem lsr24 (w : BitVec 32) : (w >>> 24).zeroExtend 64 = BitVec.ofNat 64 (byteOf w 0) := by
  unfold byteOf
  bv_omega

theorem lsr24' (w : BitVec 32) : w.zeroExtend 64 >>> 24 = BitVec.ofNat 64 (byteOf w 0) := by
  unfold byteOf
  bv_omega

theorem trz32 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem trz_bo (w : BitVec 32) (k : Nat) :
    ((BitVec.ofNat 64 (byteOf w k)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (byteOf w k) := by
  have h := byteOf_lt w k
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem zx_bo (w : BitVec 32) (k : Nat) :
    (BitVec.ofNat 32 (byteOf w k)).zeroExtend 64 = BitVec.ofNat 64 (byteOf w k) := by
  have h := byteOf_lt w k
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A table lookup. -/
theorem ld_te {m : Memory} {X : BitVec 64} (hT : Readable m X tbl0) (t : Nat) (ht : t < 4)
    (c : BitVec 64) (hc : c = BitVec.ofNat 64 (1024 * t)) (b : Nat) (hb : b < 256) :
    m.canRead (X + c + (BitVec.ofNat 64 b <<< 2)) 4 = true ∧
      m.read32 (X + c + (BitVec.ofNat 64 b <<< 2)) = teT t b := by
  have e : X + c + (BitVec.ofNat 64 b <<< 2) = X + BitVec.ofNat 64 (1024 * t + 4 * b) := by
    rw [hc, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have : 1024 * t < 4096 := by omega
    rw [Nat.mod_eq_of_lt (show 1024 * t < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show b * 2 ^ 2 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 1024 * t + 4 * b < 2 ^ 64 by omega)]
    omega
  rw [e]
  exact tbl_read32 hT t b ht hb

def rd0 (a b c d k : BitVec 32) : BitVec 32 :=
  te0 (byteOf a 0) ^^^ te1 (byteOf b 1) ^^^ te2 (byteOf c 2) ^^^ te3 (byteOf d 3) ^^^ k

def bsw (w : BitVec 32) : BitVec 32 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8

theorem rev32_trunc (w : BitVec 32) : (rev32_64 (w.zeroExtend 64)).truncate 32 = bsw w := by
  unfold bsw rev32_64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem bsw_byte (w : BitVec 32) (j : Nat) (hj : j < 4) :
    (bsw w).extractLsb' (8 * j) 8 = w.extractLsb' (24 - 8 * j) 8 := by
  unfold bsw
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp

theorem bsw_word4 (w : BitVec 32) : bsw w = word4 (w.extractLsb' 0 8) (w.extractLsb' 8 8)
    (w.extractLsb' 16 8) (w.extractLsb' 24 8) := rfl

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The two round blocks of the loop of `AES_encrypt` (generated by `gen/mk_blocks.py`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem rl0 {m : Memory} {X : BitVec 64} (hT : Readable m X tbl0) (b : Nat) (hb : b < 256) :
    m.canRead (X + (BitVec.ofNat 64 b <<< 2)) 4 = true ∧
      m.read32 (X + (BitVec.ofNat 64 b <<< 2)) = te2 b := by
  have := ld_te hT 0 (by decide) 0#64 (by decide) b hb
  simpa [teT] using this

theorem rl1 {m : Memory} {X : BitVec 64} (hT : Readable m X tbl0) (b : Nat) (hb : b < 256) :
    m.canRead (X + 1024#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true ∧
      m.read32 (X + 1024#64 + (BitVec.ofNat 64 b <<< 2)) = te3 b :=
  ld_te hT 1 (by decide) 1024#64 (by decide) b hb

theorem rl2 {m : Memory} {X : BitVec 64} (hT : Readable m X tbl0) (b : Nat) (hb : b < 256) :
    m.canRead (X + 2048#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true ∧
      m.read32 (X + 2048#64 + (BitVec.ofNat 64 b <<< 2)) = te0 b :=
  ld_te hT 2 (by decide) 2048#64 (by decide) b hb

theorem rl3 {m : Memory} {X : BitVec 64} (hT : Readable m X tbl0) (b : Nat) (hb : b < 256) :
    m.canRead (X + 3072#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true ∧
      m.read32 (X + 3072#64 + (BitVec.ofNat 64 b <<< 2)) = te1 b :=
  ld_te hT 3 (by decide) 3072#64 (by decide) b hb

theorem xk (a b c d k : BitVec 32) :
    k ^^^ (te0 (byteOf a 0) ^^^ (te1 (byteOf b 1) ^^^ (te2 (byteOf c 2) ^^^ te3 (byteOf d 3)))) =
      rd0 a b c d k := by
  unfold rd0; ac_rfl

/-- The four state words in `x15, x4, x3, x0`. -/
def Wd (r : BitVec 5 → BitVec 64) (a b c d : BitVec 32) : Prop :=
  r 15#5 = a.zeroExtend 64 ∧ r 4#5 = b.zeroExtend 64 ∧ r 3#5 = c.zeroExtend 64 ∧
    r 0#5 = d.zeroExtend 64

/-- The byte indices of the four state words in the registers the round code prepares. -/
def Idx (r : BitVec 5 → BitVec 64) (a b c d : BitVec 32) : Prop :=
  r 15#5 = BitVec.ofNat 64 (byteOf a 0) ∧ r 19#5 = BitVec.ofNat 64 (byteOf a 3) ∧
  r 18#5 = BitVec.ofNat 64 (byteOf a 2) ∧ r 5#5 = BitVec.ofNat 64 (byteOf a 1) ∧
  r 22#5 = BitVec.ofNat 64 (byteOf b 0) ∧ r 25#5 = BitVec.ofNat 64 (byteOf b 1) ∧
  r 4#5 = BitVec.ofNat 64 (byteOf b 2) ∧ r 14#5 = BitVec.ofNat 64 (byteOf b 3) ∧
  r 16#5 = BitVec.ofNat 64 (byteOf c 0) ∧ r 21#5 = BitVec.ofNat 64 (byteOf c 1) ∧
  r 24#5 = BitVec.ofNat 64 (byteOf c 2) ∧ r 3#5 = BitVec.ofNat 64 (byteOf c 3) ∧
  r 0#5 = BitVec.ofNat 64 (byteOf d 0) ∧ r 30#5 = BitVec.ofNat 64 (byteOf d 1) ∧
  r 20#5 = BitVec.ofNat 64 (byteOf d 2) ∧ r 23#5 = BitVec.ofNat 64 (byteOf d 3)

/-- The registers the round code leaves alone (all but `x6`). -/
def KeepN (r r' : BitVec 5 → BitVec 64) : Prop :=
  r' 1#5 = r 1#5 ∧ r' 2#5 = r 2#5 ∧ r' 7#5 = r 7#5 ∧ r' 8#5 = r 8#5 ∧ r' 9#5 = r 9#5 ∧
  r' 10#5 = r 10#5 ∧ r' 12#5 = r 12#5 ∧ r' 13#5 = r 13#5 ∧ r' 26#5 = r 26#5 ∧
  r' 27#5 = r 27#5 ∧ r' 28#5 = r 28#5 ∧ r' 29#5 = r 29#5

/-- The table registers. -/
def TReg (r : BitVec 5 → BitVec 64) (X : BitVec 64) : Prop :=
  r 7#5 = X ∧ r 8#5 = X + 0xc00#64 ∧ r 9#5 = X + 0x800#64 ∧ r 10#5 = X + 0x400#64

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
theorem blockB (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) (X : BitVec 64) (hT : Readable m X tbl0)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (a b c d k0 k1 k2 k3 : BitVec 32)
    (hX : TReg r X) (hI : Idx r a b c d)
    (c0 : m.canRead (r 6#5) 4 = true) (c1 : m.canRead (r 6#5 + 4#64) 4 = true)
    (c2 : m.canRead (r 6#5 + 8#64) 4 = true) (c3 : m.canRead (r 6#5 + 8#64 + 4#64) 4 = true)
    (v0 : m.read32 (r 6#5) = k0) (v1 : m.read32 (r 6#5 + 4#64) = k1)
    (v2 : m.read32 (r 6#5 + 8#64) = k2) (v3 : m.read32 (r 6#5 + 8#64 + 4#64) = k3) :
    Reach cpu (P pl ex) (St pl s0 32 r sp ps m) (fun s => ∃ r', s = St pl s0 75 r' sp ps m ∧
      Wd r' (rd0 a b c d k0) (rd0 b c d a k1) (rd0 c d a b k2) (rd0 d a b c k3) ∧
      KeepN r r' ∧ r' 6#5 = r 6#5) := by
  have e0' : ∀ b, b < 256 → m.canRead (X + (BitVec.ofNat 64 b <<< 2)) 4 = true := fun b hb => (rl0 hT b hb).1
  have e1' : ∀ b, b < 256 → m.canRead (X + 1024#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true := fun b hb => (rl1 hT b hb).1
  have e2' : ∀ b, b < 256 → m.canRead (X + 2048#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true := fun b hb => (rl2 hT b hb).1
  have e3' : ∀ b, b < 256 → m.canRead (X + 3072#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true := fun b hb => (rl3 hT b hb).1
  have f0 : ∀ b, b < 256 → m.read32 (X + (BitVec.ofNat 64 b <<< 2)) = te2 b := fun b hb => (rl0 hT b hb).2
  have f1 : ∀ b, b < 256 → m.read32 (X + 1024#64 + (BitVec.ofNat 64 b <<< 2)) = te3 b := fun b hb => (rl1 hT b hb).2
  have f2 : ∀ b, b < 256 → m.read32 (X + 2048#64 + (BitVec.ofNat 64 b <<< 2)) = te0 b := fun b hb => (rl2 hT b hb).2
  have f3 : ∀ b, b < 256 → m.read32 (X + 3072#64 + (BitVec.ofNat 64 b <<< 2)) = te1 b := fun b hb => (rl3 hT b hb).2
  obtain ⟨h7, h8, h9, h10⟩ := hX
  obtain ⟨i15, i19, i18, i5, i22, i25, i4, i14, i16, i21, i24, i3, i0, i30, i20, i23⟩ := hI
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 11#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 15#5 9#5 15#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 3#5 10#5 23#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 25#5 25#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 24#5 24#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 18#5 18#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 15#5 15#5 3#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 3#5 9#5 16#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 16#5 10#5 14#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 30#5 30#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 14#5 10#5 11#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 17#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 19#5 10#5 19#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 3#5 3#5 16#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 11#5 7#5 24#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 5#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 4#5 9#5 22#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 21#5 21#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 16#5 8#5 25#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_mov32 20#5 20#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 4#5 4#5 19#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 19#5 7#5 18#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 16#5 16#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 11#5 8#5 30#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 18#5 7#5 17#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 11#5 11#5 19#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 5#5 8#5 5#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldp32 17#5 19#5 6#5 (by decide) (by decide) (by decide) 0x0000000000000000#64 (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 5#5 5#5 18#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 0#5 9#5 0#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 15#5 15#5 17#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 20#5 7#5 20#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldp32 18#5 17#5 6#5 (by decide) (by decide) (by decide) 0x0000000000000008#64 (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 0#5 0#5 14#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 14#5 8#5 21#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 4#5 4#5 19#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 3#5 3#5 18#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 0#5 0#5 17#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 14#5 14#5 20#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 15#5 15#5 16#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 4#5 4#5 14#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 3#5 3#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 0#5 0#5 5#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine Reach.done ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try simp [*, byteOf_lt, zx_bo, rd0]
  all_goals try ac_rfl

set_option maxHeartbeats 4000000 in
theorem blockA (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) (X : BitVec 64) (hT : Readable m X tbl0)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (a b c d k0 k1 k2 k3 : BitVec 32)
    (hX : TReg r X) (hW : Wd r a b c d)
    (c0 : m.canRead (r 6#5 + 0x10#64) 4 = true) (c1 : m.canRead (r 6#5 + 0x10#64 + 4#64) 4 = true)
    (c2 : m.canRead (r 6#5 + 0x18#64) 4 = true) (c3 : m.canRead (r 6#5 + 0x18#64 + 4#64) 4 = true)
    (v0 : m.read32 (r 6#5 + 0x10#64) = k0) (v1 : m.read32 (r 6#5 + 0x10#64 + 4#64) = k1)
    (v2 : m.read32 (r 6#5 + 0x18#64) = k2) (v3 : m.read32 (r 6#5 + 0x18#64 + 4#64) = k3) :
    Reach cpu (P pl ex) (St pl s0 75 r sp ps m) (fun s => ∃ r' ps', s = St pl s0 143 r' sp ps' m ∧
      Idx r' (rd0 a b c d k0) (rd0 b c d a k1) (rd0 c d a b k2) (rd0 d a b c k3) ∧
      KeepN r r' ∧ r' 6#5 = r 6#5 + 0x20#64 ∧
      ps' = (AddWithCarry64 (r 6#5 + 0x20#64) (~~~(r 12#5)) true).2) := by
  have e0' : ∀ b, b < 256 → m.canRead (X + (BitVec.ofNat 64 b <<< 2)) 4 = true := fun b hb => (rl0 hT b hb).1
  have e1' : ∀ b, b < 256 → m.canRead (X + 1024#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true := fun b hb => (rl1 hT b hb).1
  have e2' : ∀ b, b < 256 → m.canRead (X + 2048#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true := fun b hb => (rl2 hT b hb).1
  have e3' : ∀ b, b < 256 → m.canRead (X + 3072#64 + (BitVec.ofNat 64 b <<< 2)) 4 = true := fun b hb => (rl3 hT b hb).1
  have f0 : ∀ b, b < 256 → m.read32 (X + (BitVec.ofNat 64 b <<< 2)) = te2 b := fun b hb => (rl0 hT b hb).2
  have f1 : ∀ b, b < 256 → m.read32 (X + 1024#64 + (BitVec.ofNat 64 b <<< 2)) = te3 b := fun b hb => (rl1 hT b hb).2
  have f2 : ∀ b, b < 256 → m.read32 (X + 2048#64 + (BitVec.ofNat 64 b <<< 2)) = te0 b := fun b hb => (rl2 hT b hb).2
  have f3 : ∀ b, b < 256 → m.read32 (X + 3072#64 + (BitVec.ofNat 64 b <<< 2)) = te1 b := fun b hb => (rl3 hT b hb).2
  obtain ⟨h7, h8, h9, h10⟩ := hX
  obtain ⟨w15, w4, w3, w0⟩ := hW
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 5#5 4#5 (by decide) (by decide) 16 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 14#5 3#5 (by decide) (by decide) 8 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 19#5 15#5 (by decide) (by decide) 8 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_and_imm 24#5 0#5 (by decide) (by decide) 0x00000000000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_lsr32 17#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 20#5 0#5 (by decide) (by decide) 8 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 0#5 0#5 (by decide) (by decide) 16 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 14#5 7#5 14#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_and_imm 21#5 3#5 (by decide) (by decide) 0x00000000000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 5#5 8#5 5#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_lsr32 16#5 15#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_lsr32 25#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_lsr32 18#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_and_imm 22#5 4#5 (by decide) (by decide) 0x00000000000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 3#5 3#5 (by decide) (by decide) 16 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 4#5 4#5 (by decide) (by decide) 8 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 11#5 15#5 (by decide) (by decide) 16 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 5#5 5#5 14#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 14#5 8#5 0#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_and_imm 23#5 15#5 (by decide) (by decide) 0x00000000000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 0#5 7#5 19#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 21#5 10#5 21#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 17#5 9#5 17#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 14#5 14#5 0#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 24#5 10#5 24#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldp32 0#5 19#5 6#5 (by decide) (by decide) (by decide) 0x0000000000000010#64 (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 17#5 17#5 21#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 16#5 9#5 16#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 21#5 8#5 3#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 11#5 8#5 11#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 16#5 16#5 24#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 3#5 7#5 4#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 16#5 16#5 0#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 15#5 9#5 25#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 5#5 5#5 16#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 23#5 10#5 23#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 11#5 11#5 3#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 22#5 10#5 22#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldp32 3#5 0#5 6#5 (by decide) (by decide) (by decide) 0x0000000000000018#64 (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 15#5 15#5 23#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 18#5 9#5 18#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 15#5 15#5 19#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldr32_reg 20#5 7#5 20#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 0#5 17#5 0#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 18#5 18#5 22#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 0#5 0#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 4#5 21#5 20#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 3#5 18#5 3#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 4#5 4#5 15#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_eor32 3#5 3#5 14#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_add_imm 6#5 6#5 (by decide) (by decide) 0x020#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_lsr32 15#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_and_imm32 19#5 5#5 (by decide) (by decide) 0x000000ff000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 18#5 5#5 (by decide) (by decide) 8 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 25#5 4#5 (by decide) (by decide) 16 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_lsr32 22#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_and_imm32 14#5 4#5 (by decide) (by decide) 0x000000ff000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 24#5 3#5 (by decide) (by decide) 8 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_and_imm32 23#5 0#5 (by decide) (by decide) 0x000000ff000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 21#5 3#5 (by decide) (by decide) 16 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 20#5 0#5 (by decide) (by decide) 8 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_lsr32 16#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 30#5 0#5 (by decide) (by decide) 16 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 5#5 5#5 (by decide) (by decide) 16 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfx64 4#5 4#5 (by decide) (by decide) 8 (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_and_imm32 3#5 3#5 (by decide) (by decide) 0x000000ff000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_lsr32 0#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  refine go hE hrun hC (by omega) _ (by decide) (ex_cmp_reg 6#5 12#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, ub16, ub8, and32, and64, lsr24, lsr24', trz32, trz_bo]
  apply Reach.done
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*, byteOf_lt, zx_bo] <;> simp only [← BitVec.setWidth_xor, BitVec.and_comm 255#64, BitVec.and_comm 0xff#64, xk, lsr24', lsr24, ub16, ub8, and32, and64] <;> (congr 2; unfold rd0; ac_rfl)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  · simp [*]
end
end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The memory interface of the blocks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmAllFw

/-- What the blocks need of a family `Q st bs M` of memories: `M` holds the table at `X`, the key
schedule `ks` at `K`, the input `p` at `P0`, the 80-byte stack frame `st` at `B`, the output buffer
`bs` (16 bytes) at `o`; stack and output stores keep the family. -/
structure MemI (X K P0 B o : BitVec 64) (ks p bs0 : List (BitVec 8))
    (Q : List (BitVec 8) → List (BitVec 8) → Memory → Prop) : Prop where
  tbl : ∀ st bs M, Q st bs M → Readable M X tbl0
  key : ∀ st bs M, Q st bs M → Readable M K ks
  inp : ∀ st M, Q st bs0 M → Readable M P0 p
  stk : ∀ st bs M, Q st bs M → Readable M B st
  lens : ∀ st bs M, Q st bs M → st.length = 80 ∧ bs.length = 16
  w64 : ∀ st bs M, Q st bs M → ∀ off, off + 8 ≤ 80 →
    M.canWrite (B + BitVec.ofNat 64 off) 8 = true ∧
      ∀ w, Q (splice st off (unpack64 w)) bs (M.write64 (B + BitVec.ofNat 64 off) w)
  w32 : ∀ st bs M, Q st bs M → ∀ off, off + 4 ≤ 16 →
    M.canWrite (o + BitVec.ofNat 64 off) 4 = true ∧
      ∀ w, Q st (splice bs off (leBytes 4 w)) (M.write32 (o + BitVec.ofNat 64 off) w)

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The last round of `AES_encrypt` and the stores (generated by `gen/mk_final.py`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmAllFw

/-- The last-round word `tLast` computes from `t_j, t_{j+1}, t_{j+2}, t_{j+3}` and `k_j`. -/
def tl (a b c d k : BitVec 32) : BitVec 32 :=
  (te2 (byteOf a 0) &&& 0xff000000#32) ^^^ (te3 (byteOf b 1) &&& 0x00ff0000#32) ^^^
    (te0 (byteOf c 2) &&& 0x0000ff00#32) ^^^ (te1 (byteOf d 3) &&& 0x000000ff#32) ^^^ k

theorem or_masks (x y : BitVec 32) :
    (x &&& 0xff000000#32) ||| (y &&& 0x00ff0000#32) = (x &&& 0xff000000#32) ^^^ (y &&& 0x00ff0000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

/-- What `blockF` establishes. -/
def PostF (pl : Placement) (ex : String → Option (State → State)) (s0 : State) (st bs : List (BitVec 8))
    (Q : List (BitVec 8) → List (BitVec 8) → Memory → Prop) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (a b c d k0 k1 k2 k3 : BitVec 32) (v25 v21 v22 : BitVec 64)
    (s : State) : Prop :=
  ∃ r' M4 w0 w1 w2 w3, s = St pl s0 217 r' sp ps M4 ∧ (P pl ex).CodeLoaded M4 ∧
      Q st (splice (splice (splice (splice bs 0 (leBytes 4 w0)) 4 (leBytes 4 w1)) 8 (leBytes 4 w2)) 12
        (leBytes 4 w3)) M4 ∧
      w0 = bsw (tl a b c d k0) ∧ w1 = bsw (tl b c d a k1) ∧ w2 = bsw (tl c d a b k2) ∧
      w3 = bsw (tl d a b c k3) ∧ r' 25#5 = v25 ∧ r' 21#5 = v21 ∧ r' 22#5 = v22 ∧
      r' 26#5 = r 26#5 ∧ r' 27#5 = r 27#5 ∧ r' 28#5 = r 28#5

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 8000000 in
theorem blockF (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC0 : (P pl ex).CodeLoaded m) {X K P0 B o KF : BitVec 64} {ks p : List (BitVec 8)}
    {Q : List (BitVec 8) → List (BitVec 8) → Memory → Prop} {st bs : List (BitVec 8)} (hQ : MemI X K P0 B o ks p bs Q)
    (hq0 : Q st bs m)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (a b c d k0 k1 k2 k3 : BitVec 32)
    (v25 v21 v22 : BitVec 64) (q : Nat) (hq : q < 16)
    (hX : TReg r X) (hI : Idx r a b c d) (hr1 : r 1#5 = o) (hsp : sp = B)
    (hal : sp &&& 0b1111#64 = 0#64) (hr13 : r 13#5 = BitVec.ofNat 64 q)
    (hkf : r 2#5 + 32#64 + BitVec.ofNat 64 q * 32#64 = KF)
    (hkw : ∀ M, Readable M K ks → (M.canRead KF 4 = true ∧ M.canRead (KF + 4#64) 4 = true ∧
      M.canRead (KF + 8#64) 4 = true ∧ M.canRead (KF + 12#64) 4 = true ∧ M.read32 KF = k0 ∧
      M.read32 (KF + 4#64) = k1 ∧ M.read32 (KF + 8#64) = k2 ∧ M.read32 (KF + 12#64) = k3))
    (hsv : ∀ M, Readable M B st → (M.canRead (B + 0x40#64) 8 = true ∧ M.read64 (B + 0x40#64) = v25 ∧
      M.canRead (B + 0x20#64) 8 = true ∧ M.canRead (B + 0x20#64 + 8#64) 8 = true ∧
      M.read64 (B + 0x20#64) = v21 ∧ M.read64 (B + 0x20#64 + 8#64) = v22)) :
    Reach cpu (P pl ex) (St pl s0 144 r sp ps m)
      (PostF pl ex s0 st bs Q r sp ps a b c d k0 k1 k2 k3 v25 v21 v22) := by
  subst hsp
  have zxq : (BitVec.ofNat 32 q).zeroExtend 64 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  obtain ⟨h7, h8, h9, h10⟩ := hX
  obtain ⟨i15, i19, i18, i5, i22, i25, i4, i14, i16, i21, i24, i3, i0, i30, i20, i23⟩ := hI
  have hT := hQ.tbl _ _ _ hq0
  have hKr := hQ.key _ _ _ hq0
  have hSt := hQ.stk _ _ _ hq0
  have e0' : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).1
  have e1' : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).1
  have e2' : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).1
  have e3' : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).1
  have f0 : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).2
  have f1 : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).2
  have f2 : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).2
  have f3 : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).2
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨sc0, sv0, sc1, sc2, sv1, sv2⟩ := hsv _ hSt
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_add_imm 2#5 2#5 (by decide) (by decide) 0x020#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_movz32 6#5 (by decide) 0x0020#16) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_mov32 25#5 25#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_mov32 24#5 24#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_ldr32_reg 12#5 8#5 23#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_mov32 21#5 21#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_umaddl 2#5 13#5 6#5 2#5 (by decide) (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_ldr32_reg 6#5 7#5 15#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_ldr32_reg 13#5 10#5 25#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_and_imm32 12#5 12#5 (by decide) (by decide) 0x000000ff000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_ldr32_reg 11#5 9#5 24#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_and_imm32 6#5 6#5 (by decide) (by decide) 0xff000000ff000000#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_and_imm32 13#5 13#5 (by decide) (by decide) 0x00ff000000ff0000#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_mov32 20#5 20#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_ldr32_off 15#5 2#5 (by decide) (by decide) 0x0000000000000000#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_orr32 6#5 6#5 13#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_and_imm32 11#5 11#5 (by decide) (by decide) 0x0000ff000000ff00#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_ldr32_reg 13#5 10#5 21#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_eor32 12#5 12#5 15#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_eor32 6#5 6#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_eor32 6#5 6#5 12#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_ldr32_reg 11#5 7#5 22#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_rev32 6#5 6#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine goS hE hrun hC0 (by omega) 6#5 1#5 (by decide) (by decide) 0x0000000000000000#64 (by decide) (by simpa [*] using (hQ.w32 _ _ _ hq0 0 (by omega)).1) ?_
  intro M1 w0 hw0 hM1 hC1
  have e1 : M1 = m.write32 (o + BitVec.ofNat 64 0) w0 := by rw [hM1]; simp [*]
  have hq1 : Q st (splice bs 0 (leBytes 4 w0)) M1 := by rw [e1]; exact (hQ.w32 _ _ _ hq0 0 (by omega)).2 w0
  simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or] at hw0
  clear e1 hM1
  clear hT hKr hSt e0' e1' e2' e3' f0 f1 f2 f3 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 sc0 sv0 sc1 sc2 sv1 sv2
  have hT := hQ.tbl _ _ _ hq1
  have hKr := hQ.key _ _ _ hq1
  have hSt := hQ.stk _ _ _ hq1
  have e0' : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).1
  have e1' : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).1
  have e2' : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).1
  have e3' : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).1
  have f0 : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).2
  have f1 : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).2
  have f2 : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).2
  have f3 : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).2
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨sc0, sv0, sc1, sc2, sv1, sv2⟩ := hsv _ hSt
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_ldr32_reg 12#5 9#5 20#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_and_imm32 13#5 13#5 (by decide) (by decide) 0x00ff000000ff0000#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_ldr32_reg 6#5 8#5 19#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_mov32 30#5 30#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_ldr32_off 15#5 2#5 (by decide) (by decide) 0x0000000000000004#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_and_imm32 11#5 11#5 (by decide) (by decide) 0xff000000ff000000#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_orr32 11#5 11#5 13#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_and_imm32 12#5 12#5 (by decide) (by decide) 0x0000ff000000ff00#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_and_imm32 6#5 6#5 (by decide) (by decide) 0x000000ff000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_mov32 18#5 18#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_eor32 6#5 6#5 15#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_eor32 11#5 11#5 12#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_ldr32_reg 13#5 10#5 30#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_eor32 11#5 11#5 6#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_ldr32_reg 6#5 7#5 16#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_rev32 11#5 11#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine goS hE hrun hC1 (by omega) 11#5 1#5 (by decide) (by decide) 0x0000000000000004#64 (by decide) (by simpa [*] using (hQ.w32 _ _ _ hq1 4 (by omega)).1) ?_
  intro M2 w1 hw1 hM2 hC2
  have e2 : M2 = M1.write32 (o + BitVec.ofNat 64 4) w1 := by rw [hM2]; simp [*]
  have hq2 : Q st (splice (splice bs 0 (leBytes 4 w0)) 4 (leBytes 4 w1)) M2 := by rw [e2]; exact (hQ.w32 _ _ _ hq1 4 (by omega)).2 w1
  simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or] at hw1
  clear e2 hM2
  clear hT hKr hSt e0' e1' e2' e3' f0 f1 f2 f3 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 sc0 sv0 sc1 sc2 sv1 sv2
  have hT := hQ.tbl _ _ _ hq2
  have hKr := hQ.key _ _ _ hq2
  have hSt := hQ.stk _ _ _ hq2
  have e0' : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).1
  have e1' : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).1
  have e2' : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).1
  have e3' : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).1
  have f0 : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).2
  have f1 : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).2
  have f2 : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).2
  have f3 : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).2
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨sc0, sv0, sc1, sc2, sv1, sv2⟩ := hsv _ hSt
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_and_imm32 13#5 13#5 (by decide) (by decide) 0x00ff000000ff0000#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_ldr32_reg 12#5 9#5 18#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_and_imm32 6#5 6#5 (by decide) (by decide) 0xff000000ff000000#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_ldr32_reg 11#5 8#5 14#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_orr32 6#5 6#5 13#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_ldr32_off 13#5 2#5 (by decide) (by decide) 0x0000000000000008#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_mov32 5#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_and_imm32 12#5 12#5 (by decide) (by decide) 0x0000ff000000ff00#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_and_imm32 11#5 11#5 (by decide) (by decide) 0x000000ff000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_eor32 6#5 6#5 12#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_eor32 11#5 11#5 13#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_mov32 4#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_eor32 6#5 6#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_ldr32_reg 0#5 7#5 0#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_ldr32_reg 7#5 10#5 5#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_rev32 5#5 6#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine goS hE hrun hC2 (by omega) 5#5 1#5 (by decide) (by decide) 0x0000000000000008#64 (by decide) (by simpa [*] using (hQ.w32 _ _ _ hq2 8 (by omega)).1) ?_
  intro M3 w2 hw2 hM3 hC3
  have e3 : M3 = M2.write32 (o + BitVec.ofNat 64 8) w2 := by rw [hM3]; simp [*]
  have hq3 : Q st (splice (splice (splice bs 0 (leBytes 4 w0)) 4 (leBytes 4 w1)) 8 (leBytes 4 w2)) M3 := by rw [e3]; exact (hQ.w32 _ _ _ hq2 8 (by omega)).2 w2
  simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or] at hw2
  clear e3 hM3
  clear hT hKr hSt e0' e1' e2' e3' f0 f1 f2 f3 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 sc0 sv0 sc1 sc2 sv1 sv2
  have hT := hQ.tbl _ _ _ hq3
  have hKr := hQ.key _ _ _ hq3
  have hSt := hQ.stk _ _ _ hq3
  have e0' : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).1
  have e1' : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).1
  have e2' : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).1
  have e3' : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).1
  have f0 : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).2
  have f1 : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).2
  have f2 : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).2
  have f3 : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).2
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨sc0, sv0, sc1, sc2, sv1, sv2⟩ := hsv _ hSt
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_and_imm32 0#5 0#5 (by decide) (by decide) 0xff000000ff000000#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_ldr32_reg 4#5 9#5 4#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_and_imm32 5#5 7#5 (by decide) (by decide) 0x00ff000000ff0000#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_ldr32_reg 3#5 8#5 3#5 (by decide) (by decide) (by decide) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_orr32 0#5 0#5 5#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_ldr32_off 6#5 2#5 (by decide) (by decide) 0x000000000000000c#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_and_imm32 4#5 4#5 (by decide) (by decide) 0x0000ff000000ff00#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_and_imm32 2#5 3#5 (by decide) (by decide) 0x000000ff000000ff#64) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_eor32 0#5 0#5 4#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_eor32 2#5 2#5 6#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_eor32 0#5 0#5 2#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_ldr64_sp 25#5 (by decide) 0x0000000000000040#64 hal (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_rev32 0#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine go hE hrun hC3 (by omega) _ (by decide) (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x0000000000000020#64 hal (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or]
  refine goS hE hrun hC3 (by omega) 0#5 1#5 (by decide) (by decide) 0x000000000000000c#64 (by decide) (by simpa [*] using (hQ.w32 _ _ _ hq3 12 (by omega)).1) ?_
  intro M4 w3 hw3 hM4 hC4
  have e4 : M4 = M3.write32 (o + BitVec.ofNat 64 12) w3 := by rw [hM4]; simp [*]
  have hq4 : Q st (splice (splice (splice (splice bs 0 (leBytes 4 w0)) 4 (leBytes 4 w1)) 8 (leBytes 4 w2)) 12 (leBytes 4 w3)) M4 := by rw [e4]; exact (hQ.w32 _ _ _ hq3 12 (by omega)).2 w3
  simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, zxq, -BitVec.setWidth_xor, -BitVec.setWidth_and, -BitVec.setWidth_or] at hw3
  clear e4 hM4
  clear hT hKr hSt e0' e1' e2' e3' f0 f1 f2 f3 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 sc0 sv0 sc1 sc2 sv1 sv2
  have hT := hQ.tbl _ _ _ hq4
  have hKr := hQ.key _ _ _ hq4
  have hSt := hQ.stk _ _ _ hq4
  have e0' : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).1
  have e1' : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).1
  have e2' : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).1
  have e3' : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).1
  have f0 : ∀ b, b < 256 → _ := fun b hb => (rl0 hT b hb).2
  have f1 : ∀ b, b < 256 → _ := fun b hb => (rl1 hT b hb).2
  have f2 : ∀ b, b < 256 → _ := fun b hb => (rl2 hT b hb).2
  have f3 : ∀ b, b < 256 → _ := fun b hb => (rl3 hT b hb).2
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨sc0, sv0, sc1, sc2, sv1, sv2⟩ := hsv _ hSt
  refine Reach.done ⟨_, M4, w0, w1, w2, w3, rfl, hC4, hq4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw0]; simp only [tl, or_masks]; ac_rfl
  · rw [hw1]; simp only [tl, or_masks]; ac_rfl
  · rw [hw2]; simp only [tl, or_masks]; ac_rfl
  · rw [hw3]; simp only [tl, or_masks]; ac_rfl
  all_goals simp [*]

end
end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The epilogue of `AES_encrypt` (generated by `gen/mk_epi.py`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmAllFw

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
theorem blockE (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {B : BitVec 64} {st : List (BitVec 8)}
    (hSt : Readable m B st)
    (r : BitVec 5 → BitVec 64) (ps : PState) (hal : B &&& 0b1111#64 = 0#64)
    (v19 v20 v23 v24 v29 v30 : BitVec 64)
    (hsv : Readable m B st → (m.canRead (B + 0x30#64) 8 = true ∧ m.canRead (B + 0x30#64 + 8#64) 8 = true ∧
      m.read64 (B + 0x30#64) = v23 ∧ m.read64 (B + 0x30#64 + 8#64) = v24 ∧
      m.canRead (B + 0x10#64) 8 = true ∧ m.canRead (B + 0x10#64 + 8#64) 8 = true ∧
      m.read64 (B + 0x10#64) = v19 ∧ m.read64 (B + 0x10#64 + 8#64) = v20 ∧
      m.canRead B 8 = true ∧ m.canRead (B + 8#64) 8 = true ∧
      m.read64 B = v29 ∧ m.read64 (B + 8#64) = v30)) :
    Reach cpu (P pl ex) (St pl s0 217 r B ps m) (fun s => ∃ r', s = mkS s0 v30 r' (B + 0x50#64) ps m s0.vregs.regs ∧
      r' 19#5 = v19 ∧ r' 20#5 = v20 ∧ r' 21#5 = r 21#5 ∧ r' 22#5 = r 22#5 ∧ r' 23#5 = v23 ∧
      r' 24#5 = v24 ∧ r' 25#5 = r 25#5 ∧ r' 26#5 = r 26#5 ∧ r' 27#5 = r 27#5 ∧
      r' 28#5 = r 28#5 ∧ r' 29#5 = v29) := by
  obtain ⟨sc0, sc0', sv0, sv0', sc1, sc1', sv1, sv1', sc2, sc2', sv2, sv2'⟩ := hsv hSt

  refine go hE hrun hC (by omega) _ (by decide) (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 0x0000000000000030#64 hal (by simp [*]) (by simp [*])) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x0000000000000010#64 hal (by simp [*]) (by simp [*])) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x0000000000000050#64 hal (by simp [*]) (by simp [*])) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_hint 0x1d#7) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 0#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 1#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 2#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 3#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 4#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 5#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 6#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 7#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 8#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 9#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 10#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 11#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 12#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 13#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 14#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 15#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 16#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 17#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 18#5 (by decide) 0x0000#16) ?_
  rw [A4]
  try simp [*]
  refine go hE hrun hC (by omega) _ (by decide) ex_ret ?_
  try simp [*]
  refine Reach.done ⟨_, rfl, ?_⟩
  simp [*]

end
end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The `adrp`/`add` pair of `AES_encrypt` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem relocA : T.relocAt? (F + 8) = some { off := F + 8, kind := .adrpHi21, sym := asym } := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relocAt?; decide +kernel
theorem relocB : T.relocAt? (F + 8 + 4) = some { off := F + 12, kind := .addLo12, sym := asym } := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relocAt?; decide +kernel
theorem wordA : T.wordAt (F + 8) = 0x90000007#32 :=
  wordAt_of_slice sl 2 (by unfold words; decide)
theorem wordB : T.wordAt (F + 8 + 4) = 0x910000e7#32 :=
  wordAt_of_slice sl 3 (by unfold words; decide)

theorem relaxA : T.relaxableAt (F + 8) = true := by
  unfold CodeBlock.relaxableAt
  rw [relocA, relocB, wordA, wordB]
  decide

theorem targetA (pl : Placement) :
    T.target pl { off := F + 8, kind := .adrpHi21, sym := asym } = pl.ρ asym := by
  have h : lookup asym opensslDebianAesGcmAllText.symbols = none := by
    unfold opensslDebianAesGcmAllText; decide +kernel
  unfold T
  simp [CodeBlock.target, CodeBlock.resolve, h, addSignedAddr]

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The prologue of `AES_encrypt` (generated by `gen/mk_pro.py`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmAllFw

/-- The stack frame after the prologue: the registers saved at `sp + 0, 8, …, 0x40`. -/
def stackAfter (st : List (BitVec 8)) (r : BitVec 5 → BitVec 64) : List (BitVec 8) :=
  splice (splice (splice (splice (splice (splice (splice (splice (splice st 0 (unpack64 (r 29#5)))
    8 (unpack64 (r 30#5))) 16 (unpack64 (r 19#5))) 24 (unpack64 (r 20#5))) 32 (unpack64 (r 21#5)))
    40 (unpack64 (r 22#5))) 48 (unpack64 (r 23#5))) 56 (unpack64 (r 24#5))) 64 (unpack64 (r 25#5))

/-- What `blockP` establishes. -/
def PostP (pl : Placement) (ex : String → Option (State → State)) (s0 : State) (st bs : List (BitVec 8))
    (Q : List (BitVec 8) → List (BitVec 8) → Memory → Prop) (r : BitVec 5 → BitVec 64)
    (B X K : BitVec 64) (ps : PState) (n2 : Nat) (a b c d : BitVec 32) (s : State) : Prop :=
  ∃ r' M1, s = St pl s0 75 r' B ps M1 ∧ (P pl ex).CodeLoaded M1 ∧ Q (stackAfter st r) bs M1 ∧ Wd r' a b c d ∧ TReg r' X ∧
    r' 6#5 = K ∧ r' 12#5 = K + BitVec.ofNat 64 (32 * n2) ∧ r' 13#5 = BitVec.ofNat 64 (n2 - 1) ∧
    r' 1#5 = r 1#5 ∧ r' 2#5 = r 2#5 ∧ r' 26#5 = r 26#5 ∧ r' 27#5 = r 27#5 ∧ r' 28#5 = r 28#5

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 8000000 in
theorem blockP (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC0 : (P pl ex).CodeLoaded m) (hP : opensslDebianAesGcmAllLib.Placeable pl)
    {X K P0 B o : BitVec 64} {ks p : List (BitVec 8)}
    {Q : List (BitVec 8) → List (BitVec 8) → Memory → Prop} {st bs : List (BitVec 8)} (hQ : MemI X K P0 B o ks p bs Q)
    (hq0 : Q st bs m) (hXe : pl.ρ asym = X)
    (r : BitVec 5 → BitVec 64) (ps : PState)
    (hr0 : r 0#5 = P0) (hr1 : r 1#5 = o) (hr2 : r 2#5 = K)
    (hal : (B + 80#64) &&& 0b1111#64 = 0#64)
    (n2 : Nat) (hn2 : 1 ≤ n2) (hn2' : n2 ≤ 7) (u0 u1 u2 u3 k0 k1 k2 k3 : BitVec 32)
    (hnr : ∀ M, Readable M K ks → (M.canRead (K + 0xf0#64) 4 = true ∧
      M.read32 (K + 0xf0#64) = BitVec.ofNat 32 (2 * n2)))
    (hkw : ∀ M, Readable M K ks → (M.canRead K 4 = true ∧ M.canRead (K + 4#64) 4 = true ∧
      M.canRead (K + 8#64) 4 = true ∧ M.canRead (K + 8#64 + 4#64) 4 = true ∧ M.read32 K = k0 ∧
      M.read32 (K + 4#64) = k1 ∧ M.read32 (K + 8#64) = k2 ∧ M.read32 (K + 8#64 + 4#64) = k3))
    (hin : ∀ M, Readable M P0 p → (M.canRead P0 4 = true ∧ M.canRead (P0 + 4#64) 4 = true ∧
      M.canRead (P0 + 8#64) 4 = true ∧ M.canRead (P0 + 8#64 + 4#64) 4 = true ∧ M.read32 P0 = u0 ∧
      M.read32 (P0 + 4#64) = u1 ∧ M.read32 (P0 + 8#64) = u2 ∧ M.read32 (P0 + 8#64 + 4#64) = u3)) :
    Reach cpu (P pl ex) (St pl s0 0 r (B + 80#64) ps m)
      (PostP pl ex s0 st bs Q r B X K ps n2 (bsw u0 ^^^ k0) (bsw u1 ^^^ k1) (bsw u2 ^^^ k2)
        (bsw u3 ^^^ k3)) := by
  have sa0 : B + 80#64 + 0xffffffffffffffb0#64 = B + BitVec.ofNat 64 0 := by bv_omega
  have sa8 : B + 80#64 + 0xffffffffffffffb0#64 + 8#64 = B + BitVec.ofNat 64 8 := by bv_omega
  have sa : B + 80#64 + 0xffffffffffffffb0#64 = B := by bv_omega
  have halB : B &&& 0b1111#64 = 0#64 := by
    have h1 : ∀ x : BitVec 64, x &&& 15#64 = 0#64 ↔ x.toNat % 16 = 0 := by
      intro x
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_and] at this
        have e : (15#64).toNat = 2 ^ 4 - 1 := rfl
        rw [e, Nat.and_two_pow_sub_one_eq_mod] at this
        simpa using this
      · intro h
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        have e : (15#64).toNat = 2 ^ 4 - 1 := rfl
        rw [e, Nat.and_two_pow_sub_one_eq_mod]
        simpa using h
    rw [h1] at hal ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hal
    have := B.isLt
    omega
  have hsr : (BitVec.ofNat 32 (2 * n2)).sshiftRight 1 = BitVec.ofNat 32 n2 := by
    interval_cases n2 <;> decide
  have hsb : BitVec.ofNat 32 n2 - 1#32 = BitVec.ofNat 32 (n2 - 1) := by
    interval_cases n2 <;> decide
  have hzx : (BitVec.ofNat 32 (n2 - 1)).zeroExtend 64 = BitVec.ofNat 64 (n2 - 1) := by
    interval_cases n2 <;> decide
  have hy1 : BitVec.ofNat 64 (n2 - 1) + 1#64 = BitVec.ofNat 64 n2 := by
    interval_cases n2 <;> decide
  have hy2 : shift64 (BitVec.ofNat 64 n2) ShiftType.LSL 5 = BitVec.ofNat 64 (32 * n2) := by
    interval_cases n2 <;> decide
  have hzx2 : (BitVec.ofNat 32 n2).zeroExtend 64 = BitVec.ofNat 64 n2 := by
    interval_cases n2 <;> decide
  have hKr := hQ.key _ _ _ hq0
  have hIn := hQ.inp _ _ hq0
  obtain ⟨nc0, nv0⟩ := hnr _ hKr
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨ic0, ic1, ic2, ic3, iv0, iv1, iv2, iv3⟩ := hin _ hIn
  subst hr0 hr1 hr2
  refine go hE hrun hC0 (by omega) _ (by decide) (ex_hint 0x19#7) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine goStpPre hE hrun hC0 (by omega) 29#5 30#5 (by decide) (by decide) 0xffffffffffffffb0#64 hal (by decide) (by rw [sa0]; exact (hQ.w64 _ _ _ hq0 0 (by omega)).1) (by rw [sa8]; exact (hQ.w64 _ _ _ hq0 8 (by omega)).1) ?_
  intro M1 w0a w0b hwa0 hwb0 hM1 hC1
  have e1 : M1 = (m.write64 (B + BitVec.ofNat 64 0) w0a).write64 (B + BitVec.ofNat 64 8) w0b := by rw [hM1, sa8, sa0]
  have hq1' := (hQ.w64 _ _ _ hq0 0 (by omega)).2 w0a
  have hq1 : Q (splice (splice st 0 (unpack64 w0a)) 8 (unpack64 w0b)) bs M1 := by rw [e1]; exact (hQ.w64 _ _ _ hq1' 8 (by omega)).2 w0b
  clear hq1' e1 hM1
  try simp [*] at hwa0 hwb0
  clear hKr hIn nc0 nv0 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 ic0 ic1 ic2 ic3 iv0 iv1 iv2 iv3
  rw [sa]
  have hKr := hQ.key _ _ _ hq1
  have hIn := hQ.inp _ _ hq1
  obtain ⟨nc0, nv0⟩ := hnr _ hKr
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨ic0, ic1, ic2, ic3, iv0, iv1, iv2, iv3⟩ := hin _ hIn
  refine adrp_add hP relocA relocB relaxA wordA wordB (n := 7#5) (by decide) hrun hC1 ?_
  rw [targetA, hXe]
  show Reach cpu (P pl ex) (St pl s0 4 _ _ _ _) _
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_add_gpr_sp 29#5 (by decide) 0x000#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC1 (by omega) _ (by decide) (ex_mov 6#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  have a6 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 24 := by bv_omega
  refine goStp hE hrun hC1 (by omega) 19#5 20#5 (by decide) (by decide) 0x0000000000000010#64 halB (by decide) (by exact (hQ.w64 _ _ _ hq1 16 (by omega)).1) (by rw [a6]; exact (hQ.w64 _ _ _ hq1 24 (by omega)).1) ?_
  intro M2 w1a w1b hwa1 hwb1 hM2 hC2
  have e2 : M2 = (M1.write64 (B + BitVec.ofNat 64 16) w1a).write64 (B + BitVec.ofNat 64 24) w1b := by rw [hM2, a6]
  have hq2' := (hQ.w64 _ _ _ hq1 16 (by omega)).2 w1a
  have hq2 : Q (splice (splice (splice (splice st 0 (unpack64 w0a)) 8 (unpack64 w0b)) 16 (unpack64 w1a)) 24 (unpack64 w1b)) bs M2 := by rw [e2]; exact (hQ.w64 _ _ _ hq2' 24 (by omega)).2 w1b
  clear hq2' e2 hM2
  try simp [*] at hwa1 hwb1
  clear hKr hIn nc0 nv0 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 ic0 ic1 ic2 ic3 iv0 iv1 iv2 iv3
  have hKr := hQ.key _ _ _ hq2
  have hIn := hQ.inp _ _ hq2
  obtain ⟨nc0, nv0⟩ := hnr _ hKr
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨ic0, ic1, ic2, ic3, iv0, iv1, iv2, iv3⟩ := hin _ hIn
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_add_imm 8#5 7#5 (by decide) (by decide) 0xc00#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC2 (by omega) _ (by decide) (ex_add_imm 9#5 7#5 (by decide) (by decide) 0x800#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  have a9 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 40 := by bv_omega
  refine goStp hE hrun hC2 (by omega) 21#5 22#5 (by decide) (by decide) 0x0000000000000020#64 halB (by decide) (by exact (hQ.w64 _ _ _ hq2 32 (by omega)).1) (by rw [a9]; exact (hQ.w64 _ _ _ hq2 40 (by omega)).1) ?_
  intro M3 w2a w2b hwa2 hwb2 hM3 hC3
  have e3 : M3 = (M2.write64 (B + BitVec.ofNat 64 32) w2a).write64 (B + BitVec.ofNat 64 40) w2b := by rw [hM3, a9]
  have hq3' := (hQ.w64 _ _ _ hq2 32 (by omega)).2 w2a
  have hq3 : Q (splice (splice (splice (splice (splice (splice st 0 (unpack64 w0a)) 8 (unpack64 w0b)) 16 (unpack64 w1a)) 24 (unpack64 w1b)) 32 (unpack64 w2a)) 40 (unpack64 w2b)) bs M3 := by rw [e3]; exact (hQ.w64 _ _ _ hq3' 40 (by omega)).2 w2b
  clear hq3' e3 hM3
  try simp [*] at hwa2 hwb2
  clear hKr hIn nc0 nv0 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 ic0 ic1 ic2 ic3 iv0 iv1 iv2 iv3
  have hKr := hQ.key _ _ _ hq3
  have hIn := hQ.inp _ _ hq3
  obtain ⟨nc0, nv0⟩ := hnr _ hKr
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨ic0, ic1, ic2, ic3, iv0, iv1, iv2, iv3⟩ := hin _ hIn
  have a10 : B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 56 := by bv_omega
  refine goStp hE hrun hC3 (by omega) 23#5 24#5 (by decide) (by decide) 0x0000000000000030#64 halB (by decide) (by exact (hQ.w64 _ _ _ hq3 48 (by omega)).1) (by rw [a10]; exact (hQ.w64 _ _ _ hq3 56 (by omega)).1) ?_
  intro M4 w3a w3b hwa3 hwb3 hM4 hC4
  have e4 : M4 = (M3.write64 (B + BitVec.ofNat 64 48) w3a).write64 (B + BitVec.ofNat 64 56) w3b := by rw [hM4, a10]
  have hq4' := (hQ.w64 _ _ _ hq3 48 (by omega)).2 w3a
  have hq4 : Q (splice (splice (splice (splice (splice (splice (splice (splice st 0 (unpack64 w0a)) 8 (unpack64 w0b)) 16 (unpack64 w1a)) 24 (unpack64 w1b)) 32 (unpack64 w2a)) 40 (unpack64 w2b)) 48 (unpack64 w3a)) 56 (unpack64 w3b)) bs M4 := by rw [e4]; exact (hQ.w64 _ _ _ hq4' 56 (by omega)).2 w3b
  clear hq4' e4 hM4
  try simp [*] at hwa3 hwb3
  clear hKr hIn nc0 nv0 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 ic0 ic1 ic2 ic3 iv0 iv1 iv2 iv3
  have hKr := hQ.key _ _ _ hq4
  have hIn := hQ.inp _ _ hq4
  obtain ⟨nc0, nv0⟩ := hnr _ hKr
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨ic0, ic1, ic2, ic3, iv0, iv1, iv2, iv3⟩ := hin _ hIn
  refine go hE hrun hC4 (by omega) _ (by decide) (ex_ldr32_off 13#5 2#5 (by decide) (by decide) 0x00000000000000f0#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine goStr64 hE hrun hC4 (by omega) 25#5 (by decide) 0x0000000000000040#64 halB (by decide) (by exact (hQ.w64 _ _ _ hq4 64 (by omega)).1) ?_
  intro M5 w4 hwa4 hM5 hC5
  have e5 : M5 = M4.write64 (B + BitVec.ofNat 64 64) w4 := by rw [hM5]
  have hq5 : Q (splice (splice (splice (splice (splice (splice (splice (splice (splice st 0 (unpack64 w0a)) 8 (unpack64 w0b)) 16 (unpack64 w1a)) 24 (unpack64 w1b)) 32 (unpack64 w2a)) 40 (unpack64 w2b)) 48 (unpack64 w3a)) 56 (unpack64 w3b)) 64 (unpack64 w4)) bs M5 := by rw [e5]; exact (hQ.w64 _ _ _ hq4 64 (by omega)).2 w4
  clear e5 hM5
  try simp [*] at hwa4
  clear hKr hIn nc0 nv0 kc0 kc1 kc2 kc3 kv0 kv1 kv2 kv3 ic0 ic1 ic2 ic3 iv0 iv1 iv2 iv3
  have hKr := hQ.key _ _ _ hq5
  have hIn := hQ.inp _ _ hq5
  obtain ⟨nc0, nv0⟩ := hnr _ hKr
  obtain ⟨kc0, kc1, kc2, kc3, kv0, kv1, kv2, kv3⟩ := hkw _ hKr
  obtain ⟨ic0, ic1, ic2, ic3, iv0, iv1, iv2, iv3⟩ := hin _ hIn
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_asr32 13#5 13#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_ldp32 15#5 4#5 0#5 (by decide) (by decide) (by decide) 0x0000000000000000#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_sub32_imm 12#5 13#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_ldp32 3#5 0#5 0#5 (by decide) (by decide) (by decide) 0x0000000000000008#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_add_imm 12#5 12#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_ldp32 10#5 5#5 2#5 (by decide) (by decide) (by decide) 0x0000000000000008#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_rev32 15#5 15#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_ldp32 14#5 11#5 2#5 (by decide) (by decide) (by decide) 0x0000000000000000#64 (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]) (by simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor])) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_rev32 4#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_rev32 3#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_rev32 0#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_eor32 3#5 3#5 10#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_add_shift 12#5 2#5 12#5 (by decide) (by decide) (by decide) .LSL 5) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_sub32_imm 13#5 13#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_eor32 15#5 15#5 14#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_eor32 4#5 4#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_eor32 0#5 0#5 5#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_add_imm 10#5 7#5 (by decide) (by decide) 0x400#12) ?_
  rw [A4]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  refine go hE hrun hC5 (by omega) _ (by decide) (ex_b 0x00000000000000b0#64) ?_
  rw [br 31 75 0x00000000000000b0#64 (by decide)]
  try simp [*, byteOf_lt, zx_bo, trz32, trz_bo, rev32_trunc, -BitVec.setWidth_xor]
  subst hwa0 hwb0 hwa1 hwb1 hwa2 hwb2 hwa3 hwb3 hwa4
  refine Reach.done ⟨_, M5, rfl, hC5, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stackAfter; exact hq5
  all_goals simp [*]

end
end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The round loop of `AES_encrypt` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmAllFw

abbrev W4 : Type := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

/-- One full round on the four state words (`tRound`), round `n + 1`. -/
def stepW (rk : Nat → BitVec 32) (n : Nat) (w : W4) : W4 :=
  (rd0 w.1 w.2.1 w.2.2.1 w.2.2.2 (rk (4 * (n + 1))),
   rd0 w.2.1 w.2.2.1 w.2.2.2 w.1 (rk (4 * (n + 1) + 1)),
   rd0 w.2.2.1 w.2.2.2 w.1 w.2.1 (rk (4 * (n + 1) + 2)),
   rd0 w.2.2.2 w.1 w.2.1 w.2.2.1 (rk (4 * (n + 1) + 3)))

/-- The state after `n` full rounds. -/
def RW (rk : Nat → BitVec 32) (w0 : W4) : Nat → W4
  | 0 => w0
  | n + 1 => stepW rk n (RW rk w0 n)

def WdW (r : BitVec 5 → BitVec 64) (w : W4) : Prop := Wd r w.1 w.2.1 w.2.2.1 w.2.2.2
def IdxW (r : BitVec 5 → BitVec 64) (w : W4) : Prop := Idx r w.1 w.2.1 w.2.2.1 w.2.2.2

theorem KeepN_trans {r r' r'' : BitVec 5 → BitVec 64} (h1 : KeepN r r') (h2 : KeepN r' r'') :
    KeepN r r'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12⟩

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem RW_succ (rk : Nat → BitVec 32) (w0 : W4) (n : Nat) :
    RW rk w0 (n + 1) = stepW rk n (RW rk w0 n) := rfl

set_option maxHeartbeats 4000000 in
theorem afterA (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {X K : BitVec 64} (hT : Readable m X tbl0)
    (rk : Nat → BitVec 32) (w0 : W4) (n2 : Nat)
    (hk : ∀ j, j < 4 * (2 * n2 + 1) → m.canRead (K + BitVec.ofNat 64 (4 * j)) 4 = true ∧
      m.read32 (K + BitVec.ofNat 64 (4 * j)) = rk j)
    (i : Nat) (hi : i < n2) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (hX : TReg r X) (hW : WdW r (RW rk w0 (2 * i))) (h6 : r 6#5 = K + BitVec.ofNat 64 (32 * i)) :
    Reach cpu (P pl ex) (St pl s0 75 r sp ps m) (fun s => ∃ r' ps',
      s = St pl s0 143 r' sp ps' m ∧ IdxW r' (RW rk w0 (2 * i + 1)) ∧ KeepN r r' ∧
        r' 6#5 = r 6#5 + 0x20#64 ∧ ps' = (AddWithCarry64 (r 6#5 + 0x20#64) (~~~(r 12#5)) true).2) := by
  obtain ⟨c0, v0⟩ := hk (8 * i + 4) (by omega)
  obtain ⟨c1, v1⟩ := hk (8 * i + 5) (by omega)
  obtain ⟨c2, v2⟩ := hk (8 * i + 6) (by omega)
  obtain ⟨c3, v3⟩ := hk (8 * i + 7) (by omega)
  have a0 : r 6#5 + 0x10#64 = K + BitVec.ofNat 64 (4 * (8 * i + 4)) := by rw [h6]; bv_omega
  have a1 : r 6#5 + 0x10#64 + 4#64 = K + BitVec.ofNat 64 (4 * (8 * i + 5)) := by rw [h6]; bv_omega
  have a2 : r 6#5 + 0x18#64 = K + BitVec.ofNat 64 (4 * (8 * i + 6)) := by rw [h6]; bv_omega
  have a3 : r 6#5 + 0x18#64 + 4#64 = K + BitVec.ofNat 64 (4 * (8 * i + 7)) := by rw [h6]; bv_omega
  have e0 : 4 * (2 * i + 1) = 8 * i + 4 := by omega
  refine Reach.mono (blockA hE hrun hC X hT r sp ps (RW rk w0 (2 * i)).1 (RW rk w0 (2 * i)).2.1
    (RW rk w0 (2 * i)).2.2.1 (RW rk w0 (2 * i)).2.2.2 (rk (4 * (2 * i + 1)))
    (rk (4 * (2 * i + 1) + 1)) (rk (4 * (2 * i + 1) + 2)) (rk (4 * (2 * i + 1) + 3)) hX hW
    (by rw [a0]; exact c0) (by rw [a1]; exact c1) (by rw [a2]; exact c2) (by rw [a3]; exact c3)
    (by rw [a0, e0]; exact v0) (by rw [a1, show 4 * (2 * i + 1) + 1 = 8 * i + 5 by omega]; exact v1)
    (by rw [a2, show 4 * (2 * i + 1) + 2 = 8 * i + 6 by omega]; exact v2)
    (by rw [a3, show 4 * (2 * i + 1) + 3 = 8 * i + 7 by omega]; exact v3)) ?_
  rintro s ⟨r', ps', rfl, hidx, hkeep, h6', hps⟩
  exact ⟨r', ps', rfl, hidx, hkeep, h6', hps⟩

set_option maxHeartbeats 4000000 in
theorem afterB (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {X K : BitVec 64} (hT : Readable m X tbl0)
    (rk : Nat → BitVec 32) (w0 : W4) (n2 : Nat)
    (hk : ∀ j, j < 4 * (2 * n2 + 1) → m.canRead (K + BitVec.ofNat 64 (4 * j)) 4 = true ∧
      m.read32 (K + BitVec.ofNat 64 (4 * j)) = rk j)
    (i : Nat) (hi : i + 1 < n2) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (hX : TReg r X) (hI : IdxW r (RW rk w0 (2 * i + 1))) (h6 : r 6#5 = K + BitVec.ofNat 64 (32 * (i + 1))) :
    Reach cpu (P pl ex) (St pl s0 32 r sp ps m) (fun s => ∃ r',
      s = St pl s0 75 r' sp ps m ∧ WdW r' (RW rk w0 (2 * i + 2)) ∧ KeepN r r' ∧
        r' 6#5 = r 6#5) := by
  obtain ⟨c0, v0⟩ := hk (8 * i + 8) (by omega)
  obtain ⟨c1, v1⟩ := hk (8 * i + 9) (by omega)
  obtain ⟨c2, v2⟩ := hk (8 * i + 10) (by omega)
  obtain ⟨c3, v3⟩ := hk (8 * i + 11) (by omega)
  have a0 : r 6#5 = K + BitVec.ofNat 64 (4 * (8 * i + 8)) := by rw [h6]; bv_omega
  have a1 : r 6#5 + 4#64 = K + BitVec.ofNat 64 (4 * (8 * i + 9)) := by rw [h6]; bv_omega
  have a2 : r 6#5 + 8#64 = K + BitVec.ofNat 64 (4 * (8 * i + 10)) := by rw [h6]; bv_omega
  have a3 : r 6#5 + 8#64 + 4#64 = K + BitVec.ofNat 64 (4 * (8 * i + 11)) := by rw [h6]; bv_omega
  have e0 : 4 * (2 * i + 1 + 1) = 8 * i + 8 := by omega
  refine Reach.mono (blockB hE hrun hC X hT r sp ps (RW rk w0 (2 * i + 1)).1 (RW rk w0 (2 * i + 1)).2.1
    (RW rk w0 (2 * i + 1)).2.2.1 (RW rk w0 (2 * i + 1)).2.2.2 (rk (4 * (2 * i + 1 + 1)))
    (rk (4 * (2 * i + 1 + 1) + 1)) (rk (4 * (2 * i + 1 + 1) + 2)) (rk (4 * (2 * i + 1 + 1) + 3)) hX hI
    (by rw [a0]; exact c0) (by rw [a1]; exact c1) (by rw [a2]; exact c2) (by rw [a3]; exact c3)
    (by rw [a0, e0]; exact v0) (by rw [a1, show 4 * (2 * i + 1 + 1) + 1 = 8 * i + 9 by omega]; exact v1)
    (by rw [a2, show 4 * (2 * i + 1 + 1) + 2 = 8 * i + 10 by omega]; exact v2)
    (by rw [a3, show 4 * (2 * i + 1 + 1) + 3 = 8 * i + 11 by omega]; exact v3)) ?_
  rintro s ⟨r', rfl, hw, hkeep, h6'⟩
  exact ⟨r', rfl, hw, hkeep, h6'⟩

set_option maxHeartbeats 4000000 in
theorem loopI (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {X K : BitVec 64} (hT : Readable m X tbl0)
    (rk : Nat → BitVec 32) (w0 : W4) (n2 : Nat) (hn2 : 1 ≤ n2) (hn2' : n2 ≤ 7)
    (hk : ∀ j, j < 4 * (2 * n2 + 1) → m.canRead (K + BitVec.ofNat 64 (4 * j)) 4 = true ∧
      m.read32 (K + BitVec.ofNat 64 (4 * j)) = rk j) :
    ∀ t i, i + t + 1 = n2 → ∀ (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState),
      TReg r X → WdW r (RW rk w0 (2 * i)) → r 6#5 = K + BitVec.ofNat 64 (32 * i) →
      r 12#5 = K + BitVec.ofNat 64 (32 * n2) →
      Reach cpu (P pl ex) (St pl s0 75 r sp ps m) (fun s => ∃ r' ps',
        s = St pl s0 144 r' sp ps' m ∧ IdxW r' (RW rk w0 (2 * n2 - 1)) ∧ TReg r' X ∧
          KeepN r r' ∧ r' 6#5 = K + BitVec.ofNat 64 (32 * n2)) := by
  intro t
  induction t with
  | zero =>
    intro i hit r sp ps hX hW h6 h12
    refine Reach.trans (afterA hE hrun hC hT rk w0 n2 hk i (by omega) r sp ps hX hW h6) ?_
    rintro s ⟨r1, ps1, rfl, hidx, hkeep, h61, hps⟩
    refine go hE hrun hC (by omega) _ (by decide) (ex_bcond .NE 0xfffffffffffffe44#64) ?_
    have hcond : ConditionHolds .NE ps1 ↔ r 6#5 + 0x20#64 ≠ r 12#5 := by
      simp [ConditionHolds, hps, res_eq]
    have heq : r 6#5 + 0x20#64 = r 12#5 := by
      rw [h6, h12]; bv_omega
    rw [if_neg (fun h => (hcond.1 h) heq), A4]
    refine Reach.done ⟨r1, ps1, rfl, ?_, ?_, hkeep, ?_⟩
    · have : 2 * n2 - 1 = 2 * i + 1 := by omega
      rw [this]; exact hidx
    · obtain ⟨k1, k2, k7, k8, k9, k10, k12, k13, k26, k27, k28, k29⟩ := hkeep
      obtain ⟨t7, t8, t9, t10⟩ := hX
      exact ⟨by rw [k7, t7], by rw [k8, t8], by rw [k9, t9], by rw [k10, t10]⟩
    · rw [h61, h6]; bv_omega
  | succ t ih =>
    intro i hit r sp ps hX hW h6 h12
    refine Reach.trans (afterA hE hrun hC hT rk w0 n2 hk i (by omega) r sp ps hX hW h6) ?_
    rintro s ⟨r1, ps1, rfl, hidx, hkeep, h61, hps⟩
    refine go hE hrun hC (by omega) _ (by decide) (ex_bcond .NE 0xfffffffffffffe44#64) ?_
    have hcond : ConditionHolds .NE ps1 ↔ r 6#5 + 0x20#64 ≠ r 12#5 := by
      simp [ConditionHolds, hps, res_eq]
    have hne : r 6#5 + 0x20#64 ≠ r 12#5 := by
      rw [h6, h12]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have := (K.isLt)
      omega
    rw [if_pos (hcond.2 hne), br 143 32 _ (by decide)]
    have hX1 : TReg r1 X := by
      obtain ⟨k1, k2, k7, k8, k9, k10, k12, k13, k26, k27, k28, k29⟩ := hkeep
      obtain ⟨t7, t8, t9, t10⟩ := hX
      exact ⟨by rw [k7, t7], by rw [k8, t8], by rw [k9, t9], by rw [k10, t10]⟩
    have h61' : r1 6#5 = K + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [h61, h6]; bv_omega
    refine Reach.trans (afterB hE hrun hC hT rk w0 n2 hk i (by omega) r1 sp ps1 hX1 hidx h61') ?_
    rintro s ⟨r2, rfl, hw, hkeep2, h62⟩
    have hkeep3 := KeepN_trans hkeep hkeep2
    have hX2 : TReg r2 X := by
      obtain ⟨k1, k2, k7, k8, k9, k10, k12, k13, k26, k27, k28, k29⟩ := hkeep2
      obtain ⟨t7, t8, t9, t10⟩ := hX1
      exact ⟨by rw [k7, t7], by rw [k8, t8], by rw [k9, t9], by rw [k10, t10]⟩
    have h12' : r2 12#5 = K + BitVec.ofNat 64 (32 * n2) := by
      obtain ⟨k1, k2, k7, k8, k9, k10, k12, k13, k26, k27, k28, k29⟩ := hkeep3
      rw [k12, h12]
    have h6'' : r2 6#5 = K + BitVec.ofNat 64 (32 * (i + 1)) := by rw [h62, h61']
    have hw' : WdW r2 (RW rk w0 (2 * (i + 1))) := by
      rw [show 2 * (i + 1) = 2 * i + 2 by omega]; exact hw
    refine Reach.mono (ih (i + 1) (by omega) r2 sp ps1 hX2 hw' h6'' h12') ?_
    rintro s ⟨r', ps', rfl, hidx', hX', hkeep', h6'⟩
    exact ⟨r', ps', rfl, hidx', hX', KeepN_trans hkeep3 hkeep', h6'⟩

end
end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.CaesKey

open AesGcmDebian.Fips197

abbrev Word := List (BitVec 8)

/-- The temporary word of Algorithm 2 for index `i`. -/
def temp (nk i : Nat) (prev : Word) : Word :=
  if i % nk = 0 then xorBytes (subWord (rotWord prev)) (rcon (i / nk))
  else if 6 < nk ∧ i % nk = 4 then subWord prev
  else prev

def kstep (nk : Nat) (w : List Word) (k : Nat) : List Word :=
  w ++ [xorBytes (w.getD (nk + k - nk) []) (temp nk (nk + k) (w.getLastD []))]

def kw0 (key : List (BitVec 8)) : List Word :=
  (List.range (key.length / 4)).map fun i => (key.drop (4 * i)).take 4

def kfold (key : List (BitVec 8)) (n : Nat) : List Word :=
  (List.range n).foldl (kstep (key.length / 4)) (kw0 key)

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

/-- Word `i` of the expanded key (independent of how far the fold has run). -/
def W (key : List (BitVec 8)) (i : Nat) : Word := (kfold key i).getD i []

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
end

section
section
/-! # The key schedule in memory: word `j` of the `AES_KEY` is `rkWord key j` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmAllFw

theorem fm_length {α : Type} (f : Nat → List α) (n : Nat) (hf : ∀ i < n, (f i).length = 4) :
    ((List.range n).flatMap f).length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => hf i (by omega))]
    simp [hf n (by omega)]; omega

theorem fm_get {α : Type} (f : Nat → List α) (n : Nat) (hf : ∀ i < n, (f i).length = 4) (j jj : Nat)
    (hj : j < n) (hjj : jj < 4) :
    ((List.range n).flatMap f)[4 * j + jj]? = (f j)[jj]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : j < n
    · rw [List.getElem?_append_left]
      · exact ih (fun i hi => hf i (by omega)) h
      · rw [fm_length f n (fun i hi => hf i (by omega))]; omega
    · have hj' : j = n := by omega
      subst hj'
      rw [List.getElem?_append_right]
      · rw [fm_length f j (fun i hi => hf i (by omega))]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        congr 1; omega
      · rw [fm_length f j (fun i hi => hf i (by omega))]; omega

/-- Byte `4 j + jj` of `expandedKeyC key`. -/
theorem ekC_get (key : List (BitVec 8)) (hk : KeyLenOk key.length) (j jj : Nat)
    (hj : 4 * j + 4 ≤ (expandedKey key).length) (hjj : jj < 4) :
    (expandedKeyC key)[4 * j + jj]? = (expandedKey key)[4 * j + 3 - jj]? := by
  unfold expandedKeyC
  have hf : ∀ i < (expandedKey key).length / 4,
      (((expandedKey key).drop (4 * i)).take 4).reverse.length = 4 := by
    intro i hi; simp; omega
  rw [fm_get (fun i => (((expandedKey key).drop (4 * i)).take 4).reverse) _ hf j jj (by omega) hjj]
  rw [List.getElem?_reverse]
  · simp only [List.length_take, List.length_drop]
    rw [show min 4 ((expandedKey key).length - 4 * j) = 4 by omega]
    have h3 : 4 - 1 - jj < 4 := by omega
    rw [List.getElem?_take_of_lt h3, List.getElem?_drop]
    congr 1; omega
  · simp; omega

theorem word_extract (a b c d : BitVec 8) :
    (word4 a b c d).extractLsb' 0 8 = d ∧ (word4 a b c d).extractLsb' 8 8 = c ∧
    (word4 a b c d).extractLsb' 16 8 = b ∧ (word4 a b c d).extractLsb' 24 8 = a := by
  unfold word4
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    interval_cases i <;> simp

/-- Word `j` of a key schedule in memory (readable) is `rkWord key j`. -/
theorem key_word {M : Memory} {K : BitVec 64} {key ks : List (BitVec 8)} (hK : KeySchedOkC key ks)
    (h : Readable M K ks) (j : Nat) (hj : j < 4 * (rounds key.length + 1)) :
    M.canRead (K + BitVec.ofNat 64 (4 * j)) 4 = true ∧
      M.read32 (K + BitVec.ofNat 64 (4 * j)) = rkWord key j := by
  obtain ⟨hkl, hsl, htk, hdr⟩ := hK
  have hkl' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by unfold KeyLenOk at hkl; exact hkl
  have hr : rounds key.length = key.length / 4 + 6 := by
    unfold rounds; omega
  have hel := AesGcmDebianAll.CaesKey.expandedKey_length key hkl
  refine ⟨canRead_slice h _ 4 (by omega), read32_eq_of h _ (by omega) _ fun jj hjj => ?_⟩
  have hb : ks[4 * j + jj]? = (expandedKeyC key)[4 * j + jj]? := by
    rw [← htk, List.getElem?_take_of_lt (by omega)]
  have e := ekC_get key hkl j jj (by omega) hjj
  rw [← hb] at e
  rw [List.getElem?_eq_getElem (by omega)] at e
  unfold rkWord
  obtain ⟨w0, w1, w2, w3⟩ := word_extract ((expandedKey key).getD (4 * j) 0)
    ((expandedKey key).getD (4 * j + 1) 0) ((expandedKey key).getD (4 * j + 2) 0)
    ((expandedKey key).getD (4 * j + 3) 0)
  have hv : ks[4 * j + jj]'(by omega) = (expandedKey key).getD (4 * j + 3 - jj) 0 := by
    have := Option.some.inj (e.trans (List.getElem?_eq_getElem (by omega)))
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  interval_cases jj
  · rw [w0]; simpa using hv
  · rw [w1]
    simpa [show 4 * j + 3 - 1 = 4 * j + 2 by omega] using hv
  · rw [w2]
    simpa [show 4 * j + 3 - 2 = 4 * j + 1 by omega] using hv
  · rw [w3]
    simpa [show 4 * j + 3 - 3 = 4 * j by omega] using hv

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # Auxiliary memory and word facts for the `AES_encrypt` proof -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmAllFw

theorem sat_write32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {H : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ H) (off : Nat) (hoff : off + 4 ≤ bs.length) (w : BitVec 32) :
    m.canWrite (a + BitVec.ofNat 64 off) 4 = true ∧
    ∃ bs', m.write32 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ bs') ∗ H ∧ bs'.length = bs.length ∧
      bs'.take off = bs.take off ∧ (bs'.drop off).take 4 = leBytes 4 w ∧
      bs'.drop (off + 4) = bs.drop (off + 4) := by
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    rw [add_add_ofNat]
    exact (sat_bytes_read h (off + i) (by omega)).2.1
  have h0 := sat_bytes_write h off (by omega) (w.extractLsb' 0 8)
  have h1 := sat_bytes_write h0 (off + 1) (by simp; omega) (w.extractLsb' 8 8)
  have h2 := sat_bytes_write h1 (off + 2) (by simp; omega) (w.extractLsb' 16 8)
  have h3 := sat_bytes_write h2 (off + 3) (by simp; omega) (w.extractLsb' 24 8)
  have e : ∀ x : BitVec 64, x + 1#64 = x + BitVec.ofNat 64 1 ∧ x + 2#64 = x + BitVec.ofNat 64 2 ∧
      x + 3#64 = x + BitVec.ofNat 64 3 := fun x => ⟨rfl, rfl, rfl⟩
  have e0 : a + BitVec.ofNat 64 off + 0#64 = a + BitVec.ofNat 64 off := BitVec.add_zero _
  have h4 : m.write32 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ
      (((bs.set off (w.extractLsb' 0 8)).set (off + 1) (w.extractLsb' 8 8)).set (off + 2)
        (w.extractLsb' 16 8)).set (off + 3) (w.extractLsb' 24 8)) ∗ H := by
    show ((((m.write8 (a + BitVec.ofNat 64 off + 0#64) (w.extractLsb' 0 8)).write8
      (a + BitVec.ofNat 64 off + 1#64) (w.extractLsb' 8 8)).write8
      (a + BitVec.ofNat 64 off + 2#64) (w.extractLsb' 16 8)).write8
      (a + BitVec.ofNat 64 off + 3#64) (w.extractLsb' 24 8)) ⊨ _
    rw [e0, (e _).1, (e _).2.1, (e _).2.2, add_add_ofNat, add_add_ofNat, add_add_ofNat]
    exact h3
  refine ⟨_, h4, by simp only [List.length_set], ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have : i < off := by simp at h1; omega
    simp only [List.getElem_take]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  · apply List.ext_getElem (by simp [leBytes]; omega)
    intro i h1 h2
    have hi : i < 4 := by simpa [leBytes] using h2
    simp only [List.getElem_take, List.getElem_drop, leBytes, List.getElem_map, List.getElem_range]
    interval_cases i <;> simp [List.getElem_set]
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_drop]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]


/-- `ioPre_split` with the frame spelled out: the input readable from any memory that still has
the buffer `buf` and `J`, and the post-state from any frame. -/
theorem ioPre_split' {m : Memory} {io : Option Bool} {inp out : BitVec 64}
    {x o : List (BitVec 8)} {F : SepProp} (h : m ⊨ ioPre io inp out x o ∗ F)
    (hl : o.length = x.length) :
    ∃ (buf : List (BitVec 8)) (J : SepProp), buf.length = x.length ∧ (m ⊨ (out ↦ₛ buf) ∗ J ∗ F) ∧
      (∀ (M : Memory) (F' : SepProp), (M ⊨ (out ↦ₛ buf) ∗ J ∗ F') → Readable M inp x) ∧
      (∀ (M : Memory) (y : List (BitVec 8)) (F' : SepProp), (M ⊨ (out ↦ₛ y) ∗ J ∗ F') →
        M ⊨ ioPost io inp out x y ∗ F') := by
  cases io with
  | none =>
    simp only [ioPre] at h
    rw [sepConj_assoc, sat_pure_sep] at h
    obtain ⟨hio, h⟩ := h
    refine ⟨x, ⌜inp = out⌝, rfl, ?_, ?_, ?_⟩
    · have h1 : m ⊨ ⌜inp = out⌝ ∗ ((out ↦ₛ x) ∗ F) := sat_pure_sep.2 ⟨hio, by rw [← hio]; exact h⟩
      exact Satisfies.of_eq h1 (by ac_rfl)
    · intro M F' hM
      have h2 : M ⊨ ⌜inp = out⌝ ∗ ((out ↦ₛ x) ∗ F') := Satisfies.of_eq hM (by ac_rfl)
      obtain ⟨hio', h3⟩ := sat_pure_sep.1 h2
      rw [hio']
      exact readable_of_rw h3
    · intro M y F' hM
      have h2 : M ⊨ ⌜inp = out⌝ ∗ ((out ↦ₛ y) ∗ F') := Satisfies.of_eq hM (by ac_rfl)
      obtain ⟨hio', h3⟩ := sat_pure_sep.1 h2
      simp only [ioPost]
      rw [hio']
      exact h3
  | some ro =>
    simp only [ioPre] at h
    refine ⟨o, bytesIn ro inp x, hl, Satisfies.of_eq h (by ac_rfl), ?_, ?_⟩
    · intro M F' hM
      exact readable_of_bytesIn (ro := ro) (F := (out ↦ₛ o) ∗ F')
        (Satisfies.of_eq hM (by ac_rfl))
    · intro M y F' hM
      simp only [ioPost]
      exact Satisfies.of_eq hM (by ac_rfl)

theorem splice_get? (bs new : List (BitVec 8)) (off i : Nat) (h : off + new.length ≤ bs.length) :
    (AesGcmAllFw.splice bs off new)[i]? =
      if off ≤ i ∧ i < off + new.length then new[i - off]? else bs[i]? := by
  unfold AesGcmAllFw.splice
  by_cases h1 : i < off
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt h1, if_neg (by omega)]
  · by_cases h2 : i < off + new.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
        if_pos ⟨by omega, h2⟩]
      simp only [List.length_take]
      rw [show min off bs.length = off by omega]
    · rw [List.getElem?_append_right (by simp; omega), if_neg (by omega)]
      simp only [List.length_append, List.length_take, List.getElem?_drop]
      rw [show off + new.length + (i - (min off bs.length + new.length)) = i by omega]

theorem splice_len (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (AesGcmAllFw.splice bs off new).length = bs.length := AesGcmAllFw.splice_length bs new off h

/-- The register saved in stack slot `k` (offset `8 k`) by the prologue. -/
def sv (r : BitVec 5 → BitVec 64) : Nat → BitVec 64
  | 0 => r 29#5
  | 1 => r 30#5
  | 2 => r 19#5
  | 3 => r 20#5
  | 4 => r 21#5
  | 5 => r 22#5
  | 6 => r 23#5
  | 7 => r 24#5
  | _ => r 25#5

theorem unpack64_len (w : BitVec 64) : (unpack64 w).length = 8 := by simp [unpack64]

theorem sp64_len (bs : List (BitVec 8)) (off : Nat) (w : BitVec 64) (h : off + 8 ≤ bs.length) :
    (AesGcmAllFw.splice bs off (unpack64 w)).length = bs.length :=
  splice_len _ _ _ (by rw [unpack64_len]; exact h)

/-- The frame after `n` of the prologue's stack stores. -/
def stk (st : List (BitVec 8)) (r : BitVec 5 → BitVec 64) : Nat → List (BitVec 8)
  | 0 => st
  | n + 1 => AesGcmAllFw.splice (stk st r n) (8 * n) (unpack64 (sv r n))

theorem stackAfter_eq (st : List (BitVec 8)) (r : BitVec 5 → BitVec 64) :
    stackAfter st r = stk st r 9 := rfl

theorem stk_len (st : List (BitVec 8)) (hl : st.length = 80) (r : BitVec 5 → BitVec 64) :
    ∀ n, n ≤ 10 → (stk st r n).length = 80
  | 0, _ => hl
  | n + 1, h => by
    show (AesGcmAllFw.splice (stk st r n) (8 * n) (unpack64 (sv r n))).length = 80
    rw [sp64_len _ _ _ (by rw [stk_len st hl r n (by omega)]; omega)]
    exact stk_len st hl r n (by omega)

theorem stk_get (st : List (BitVec 8)) (hl : st.length = 80) (r : BitVec 5 → BitVec 64) :
    ∀ n, n ≤ 10 → ∀ k, k < n → ∀ j, j < 8 → (stk st r n)[8 * k + j]? = (unpack64 (sv r k))[j]?
  | 0, _, k, hk, _, _ => by omega
  | n + 1, h, k, hk, j, hj => by
    show (AesGcmAllFw.splice (stk st r n) (8 * n) (unpack64 (sv r n)))[8 * k + j]? = _
    rw [splice_get? _ _ _ _ (by rw [stk_len st hl r n (by omega), unpack64_len]; omega)]
    by_cases hkn : k = n
    · subst hkn
      rw [if_pos (by rw [unpack64_len]; omega)]
      congr 1; omega
    · rw [if_neg (by rw [unpack64_len]; omega)]
      exact stk_get st hl r n (by omega) k (by omega) j hj

theorem unpack64_get (w : BitVec 64) (j : Nat) (hj : j < 8) :
    (unpack64 w)[j]? = some (w.extractLsb' (8 * j) 8) := by
  rw [List.getElem?_eq_getElem (by rw [unpack64_len]; exact hj), unpack64_getElem _ _ hj]

theorem eq64_of_bytes {x y : BitVec 64}
    (h : ∀ j < 8, x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := h (i / 8) (by omega)
  have e := congrArg (fun z : BitVec 8 => z.getLsbD (i % 8)) this
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 8),
    show 8 * (i / 8) + i % 8 = i by omega] using e

/-- Slot `k` of the frame after the prologue, read back. -/
theorem stack_slot {M : Memory} {B : BitVec 64} {st : List (BitVec 8)} (hl : st.length = 80)
    (r : BitVec 5 → BitVec 64) (h : Readable M B (stackAfter st r)) (k : Nat) (hk : k < 9) :
    M.canRead (B + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      M.read64 (B + BitVec.ofNat 64 (8 * k)) = sv r k := by
  have hlen : (stackAfter st r).length = 80 := by rw [stackAfter_eq]; exact stk_len st hl r 9 (by omega)
  refine ⟨canRead_slice h _ 8 (by omega), eq64_of_bytes fun j hj => ?_⟩
  rw [read64_of h (8 * k) (by omega) j hj]
  have g := stk_get st hl r 9 (by omega) k hk j hj
  rw [unpack64_get _ _ hj, ← stackAfter_eq] at g
  rw [List.getElem?_eq_getElem (by omega)] at g
  exact Option.some.inj g

theorem leBytes_bsw (T : BitVec 32) :
    leBytes 4 (bsw T) = [T.extractLsb' 24 8, T.extractLsb' 16 8, T.extractLsb' 8 8, T.extractLsb' 0 8] := by
  have h0 := bsw_byte T 0 (by omega)
  have h1 := bsw_byte T 1 (by omega)
  have h2 := bsw_byte T 2 (by omega)
  have h3 := bsw_byte T 3 (by omega)
  simp only [leBytes, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.map_append]
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]; rfl

/-- The words after `n` full rounds of `tEncrypt` are `RW`. -/
theorem fold_RW (rk : Nat → BitVec 32) (w0 : W4) (n : Nat) :
    (List.range n).foldl (fun s r => tRound s fun j => rk (4 * (r + 1) + j))
      [w0.1, w0.2.1, w0.2.2.1, w0.2.2.2] =
      [(RW rk w0 n).1, (RW rk w0 n).2.1, (RW rk w0 n).2.2.1, (RW rk w0 n).2.2.2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [tRound, RW_succ, stepW, rd0, List.range_succ]

/-- The state after the initial key addition. -/
def w0W (key inp : List (BitVec 8)) : W4 :=
  (word4 (inp.getD 0 0) (inp.getD 1 0) (inp.getD 2 0) (inp.getD 3 0) ^^^ rkWord key 0,
   word4 (inp.getD 4 0) (inp.getD 5 0) (inp.getD 6 0) (inp.getD 7 0) ^^^ rkWord key 1,
   word4 (inp.getD 8 0) (inp.getD 9 0) (inp.getD 10 0) (inp.getD 11 0) ^^^ rkWord key 2,
   word4 (inp.getD 12 0) (inp.getD 13 0) (inp.getD 14 0) (inp.getD 15 0) ^^^ rkWord key 3)

theorem tEncrypt_RW (key inp : List (BitVec 8)) :
    tEncrypt key inp =
      leBytes 4 (bsw (tl (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.2.1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.2.2
        (rkWord key (4 * rounds key.length)))) ++
      leBytes 4 (bsw (tl (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.2.1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.2.2
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).1
        (rkWord key (4 * rounds key.length + 1)))) ++
      leBytes 4 (bsw (tl (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.2.1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.2.2
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.1
        (rkWord key (4 * rounds key.length + 2)))) ++
      leBytes 4 (bsw (tl (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.2.2
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.1
        (RW (rkWord key) (w0W key inp) (rounds key.length - 1)).2.2.1
        (rkWord key (4 * rounds key.length + 3)))) := by
  unfold tEncrypt
  have e0 : (List.range 4).map (fun j =>
      word4 (inp.getD (4 * j) 0) (inp.getD (4 * j + 1) 0) (inp.getD (4 * j + 2) 0)
        (inp.getD (4 * j + 3) 0) ^^^ rkWord key j) =
      [(w0W key inp).1, (w0W key inp).2.1, (w0W key inp).2.2.1, (w0W key inp).2.2.2] := by
    simp [List.range_succ, w0W]
  simp only [e0, fold_RW]
  simp [tLast, tl, List.range_succ, leBytes_bsw, List.flatMap]

/-- Little-endian word `i` of the 16 input bytes. -/
def lw (p : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  word4 (p.getD (4 * i + 3) 0) (p.getD (4 * i + 2) 0) (p.getD (4 * i + 1) 0) (p.getD (4 * i) 0)

theorem bsw_lw (p : List (BitVec 8)) (i : Nat) :
    bsw (lw p i) = word4 (p.getD (4 * i) 0) (p.getD (4 * i + 1) 0) (p.getD (4 * i + 2) 0)
      (p.getD (4 * i + 3) 0) := by
  unfold lw
  obtain ⟨w0, w1, w2, w3⟩ := word_extract (p.getD (4 * i + 3) 0) (p.getD (4 * i + 2) 0)
    (p.getD (4 * i + 1) 0) (p.getD (4 * i) 0)
  rw [bsw_word4, w0, w1, w2, w3]

theorem inp_word {M : Memory} {P0 : BitVec 64} {p : List (BitVec 8)} (hp : p.length = 16)
    (h : Readable M P0 p) (i : Nat) (hi : i < 4) :
    M.canRead (P0 + BitVec.ofNat 64 (4 * i)) 4 = true ∧
      M.read32 (P0 + BitVec.ofNat 64 (4 * i)) = lw p i := by
  refine ⟨canRead_slice h _ 4 (by omega), read32_eq_of h _ (by omega) _ fun jj hjj => ?_⟩
  unfold lw
  obtain ⟨w0, w1, w2, w3⟩ := word_extract (p.getD (4 * i + 3) 0) (p.getD (4 * i + 2) 0)
    (p.getD (4 * i + 1) 0) (p.getD (4 * i) 0)
  have g : ∀ t (ht : t < 4), p.getD (4 * i + t) 0 = p[4 * i + t]'(by omega) := by
    intro t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  interval_cases jj
  · rw [w0]; simpa using (g 0 (by omega)).symm
  · rw [w1]; exact (g 1 (by omega)).symm
  · rw [w2]; exact (g 2 (by omega)).symm
  · rw [w3]; exact (g 3 (by omega)).symm

theorem splice4 (bs L0 L1 L2 L3 : List (BitVec 8)) (hb : bs.length = 16) (h0 : L0.length = 4)
    (h1 : L1.length = 4) (h2 : L2.length = 4) (h3 : L3.length = 4) :
    AesGcmAllFw.splice (AesGcmAllFw.splice (AesGcmAllFw.splice (AesGcmAllFw.splice bs 0 L0) 4 L1) 8 L2) 12 L3 =
      L0 ++ L1 ++ L2 ++ L3 := by
  have e1 : AesGcmAllFw.splice bs 0 L0 = L0 ++ bs.drop 4 := by
    simp [AesGcmAllFw.splice, h0]
  have e2 : AesGcmAllFw.splice (L0 ++ bs.drop 4) 4 L1 = L0 ++ L1 ++ bs.drop 8 := by
    simp [AesGcmAllFw.splice, h0, h1, hb, List.take_append, List.drop_append, List.drop_drop, List.take_of_length_le, List.drop_of_length_le]
  have e3 : AesGcmAllFw.splice (L0 ++ L1 ++ bs.drop 8) 8 L2 = L0 ++ L1 ++ L2 ++ bs.drop 12 := by
    simp [AesGcmAllFw.splice, h0, h1, h2, hb, List.take_append, List.drop_append, List.drop_drop, List.take_of_length_le, List.drop_of_length_le]
  have e4 : AesGcmAllFw.splice (L0 ++ L1 ++ L2 ++ bs.drop 12) 12 L3 = L0 ++ L1 ++ L2 ++ L3 := by
    simp [AesGcmAllFw.splice, h0, h1, h2, h3, hb, List.take_append, List.drop_append, List.drop_drop, List.take_of_length_le, List.drop_of_length_le]
  rw [e1, e2, e3, e4]

theorem align_sub80 (B : BitVec 64) (hal : (B + 80#64) &&& 0b1111#64 = 0#64) :
    B &&& 0b1111#64 = 0#64 := by
  have h1 : ∀ x : BitVec 64, x &&& 15#64 = 0#64 ↔ x.toNat % 16 = 0 := by
    intro x
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and] at this
      have e : (15#64).toNat = 2 ^ 4 - 1 := rfl
      rw [e, Nat.and_two_pow_sub_one_eq_mod] at this
      simpa using this
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      have e : (15#64).toNat = 2 ^ 4 - 1 := rfl
      rw [e, Nat.and_two_pow_sub_one_eq_mod]
      simpa using h
  rw [h1] at hal ⊢
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hal
  have := B.isLt
  omega

theorem nr_word {M : Memory} {K : BitVec 64} {key ks : List (BitVec 8)} (hK : KeySchedOkC key ks)
    (h : Readable M K ks) :
    M.canRead (K + BitVec.ofNat 64 240) 4 = true ∧
      M.read32 (K + BitVec.ofNat 64 240) = BitVec.ofNat 32 (rounds key.length) := by
  obtain ⟨hkl, hsl, htk, hdr⟩ := hK
  refine ⟨canRead_slice h _ 4 (by omega), read32_eq_of h _ (by omega) _ fun jj hjj => ?_⟩
  have e := congrArg (fun l : List (BitVec 8) => l[jj]?) hdr
  simp only [List.getElem?_drop] at e
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp [leBytes]; omega)] at e
  rw [Option.some.inj e]
  simp [leBytes]

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # The memory family of the `AES_encrypt` proof -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmAllFw

/-- The memories of the run: the stack frame `st` at `B`, the output buffer `bs` at `OA`, the rest
`J ∗ F2`. -/
def QQ (B OA : BitVec 64) (J F2 : SepProp) (st bs : List (BitVec 8)) (M : Memory) : Prop :=
  (M ⊨ (B ↦ₛ st) ∗ (OA ↦ₛ bs) ∗ J ∗ F2) ∧ st.length = 80 ∧ bs.length = 16

theorem memI_of {X K P0 B OA : BitVec 64} {ks p bs0 : List (BitVec 8)} {J Fr : SepProp}
    {roK : Bool}
    (hinp : ∀ (M : Memory) (F' : SepProp), (M ⊨ (OA ↦ₛ bs0) ∗ J ∗ F') → Readable M P0 p) :
    MemI X K P0 B OA ks p bs0
      (QQ B OA J (AesGcmDebian.bytesIn roK K ks ∗ (X ↦ᵣ tbl0) ∗ Fr)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st bs M ⟨h, _, _⟩
    exact readable_of_ro (F := (B ↦ₛ st) ∗ (OA ↦ₛ bs) ∗ J ∗ AesGcmDebian.bytesIn roK K ks ∗ Fr)
      (Satisfies.of_eq h (by ac_rfl))
  · intro st bs M ⟨h, _, _⟩
    exact readable_of_bytesIn (ro := roK) (F := (B ↦ₛ st) ∗ (OA ↦ₛ bs) ∗ J ∗ (X ↦ᵣ tbl0) ∗ Fr)
      (Satisfies.of_eq h (by ac_rfl))
  · intro st M ⟨h, _, _⟩
    exact hinp M ((B ↦ₛ st) ∗ AesGcmDebian.bytesIn roK K ks ∗ (X ↦ᵣ tbl0) ∗ Fr)
      (Satisfies.of_eq h (by ac_rfl))
  · intro st bs M ⟨h, _, _⟩
    exact readable_of_rw h
  · intro st bs M ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · intro st bs M ⟨h, h1, h2⟩ off hoff
    have := sat_write64' h off (by omega)
    refine ⟨(this 0#64).1, fun w => ?_⟩
    have hw := sat_write64' h off (by omega) w
    exact ⟨hw.2, by rw [splice_length _ _ _ (by rw [unpack64_len]; omega)]; exact h1, h2⟩
  · intro st bs M ⟨h, h1, h2⟩ off hoff
    have h' : M ⊨ (OA ↦ₛ bs) ∗ ((B ↦ₛ st) ∗ J ∗ (AesGcmDebian.bytesIn roK K ks ∗ (X ↦ᵣ tbl0) ∗ Fr)) :=
      Satisfies.of_eq h (by ac_rfl)
    obtain ⟨hcw, _⟩ := sat_write32 h' off (by omega) 0
    refine ⟨hcw, fun w => ?_⟩
    obtain ⟨hcw2, bs'', hs'', hl'', ht'', hm'', hd''⟩ := sat_write32 h' off (by omega) w
    have hbs : bs'' = AesGcmAllFw.splice bs off (leBytes 4 w) := by
      unfold AesGcmAllFw.splice
      have e1 : bs'' = bs''.take off ++ ((bs''.drop off).take 4 ++ (bs''.drop off).drop 4) := by
        rw [List.take_append_drop, List.take_append_drop]
      rw [e1, ht'', hm'', List.drop_drop, hd'', show (leBytes 4 w).length = 4 from leBytes_length 4 w]
      simp only [List.append_assoc]
    have hlen : (AesGcmAllFw.splice bs off (leBytes 4 w)).length = 16 := by rw [← hbs, hl'']; exact h2
    rw [hbs] at hs''
    exact ⟨Satisfies.of_eq hs'' (by ac_rfl), h1, hlen⟩

end AesGcmDebianAll.CaesEnc

end
end

section
section
/-! # `AES_encrypt` meets `encryptCSpec` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesEnc

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmAllFw

theorem encrypt_ok : AesGcmDebianAll.publicOk "AES_encrypt" (fun _ _ => encryptCSpec) := by
  refine AesGcmAllFw.publicOk_of F (by unfold opensslDebianAesGcmAllLib; decide +kernel)
    lookup_enc (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  have hP := AesGcmAllFw.placeable hE
  obtain ⟨io, roK, key, ks, p, ol⟩ := x
  simp only [encryptCSpec] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hks, hpl, hol⟩, hpre⟩ := hpre
  rw [roData_eq pl] at hpre
  set B : BitVec 64 := s0.sp - BitVec.ofNat 64 80 with hB
  set X : BitVec 64 := pl.ρ asym with hXdef
  have h1 : s0.mem ⊨ stackFrame s0 80 ∗ (ioPre io (s0.readReg64 .x0) (s0.readReg64 .x1) p ol ∗
      bytesIn roK (s0.readReg64 .x2) ks ∗ ((X ↦ᵣ tbl0) ∗ roRest pl ∗ R)) :=
    Satisfies.of_eq hpre (by ac_rfl)
  have h2' := sat_sep_mono h1 (memRegion_entails_bytes B 80 (by decide))
  rw [sepExists_sepConj] at h2'
  obtain ⟨st, h2⟩ := sat_sepExists.mp h2'
  rw [sepConj_assoc] at h2
  obtain ⟨hstl, h2⟩ := sat_pure_sep.mp h2
  set X0 := s0.readReg64 .x0 with hX0
  set X1 := s0.readReg64 .x1 with hX1
  set X2 := s0.readReg64 .x2 with hX2
  have h3 : s0.mem ⊨ ioPre io X0 X1 p ol ∗ ((B ↦ₛ st) ∗ (bytesIn roK X2 ks ∗ ((X ↦ᵣ tbl0) ∗ roRest pl ∗ R))) :=
    Satisfies.of_eq h2 (by ac_rfl)
  obtain ⟨buf, J, hbuf, h4, hinpR, hpost⟩ := ioPre_split' h3 (by omega)
  have hQ : MemI X X2 X0 B X1 ks p buf
      (QQ B X1 J (bytesIn roK X2 ks ∗ (X ↦ᵣ tbl0) ∗ roRest pl ∗ R)) := memI_of hinpR
  have hq0 : QQ B X1 J (bytesIn roK X2 ks ∗ (X ↦ᵣ tbl0) ∗ roRest pl ∗ R) st buf s0.mem :=
    ⟨Satisfies.of_eq h4 (by ac_rfl), hstl, by omega⟩
  have hspB : B + 80#64 = s0.sp := by rw [hB]; bv_omega
  have hal80 : (B + 80#64) &&& 0b1111#64 = 0#64 := by rw [hspB]; exact hal
  have halB := align_sub80 B hal80
  obtain ⟨hkl, hksl, htk, hdr⟩ := hks
  have hkl' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
    unfold KeyLenOk at hkl; exact hkl
  obtain ⟨n2, hrn, hn2, hn2'⟩ : ∃ n2, rounds key.length = 2 * n2 ∧ 5 ≤ n2 ∧ n2 ≤ 7 := by
    unfold rounds; rcases hkl' with h | h | h
    · exact ⟨5, by omega, by omega, by omega⟩
    · exact ⟨6, by omega, by omega, by omega⟩
    · exact ⟨7, by omega, by omega, by omega⟩
  have hks' : KeySchedOkC key ks := ⟨hkl, hksl, htk, hdr⟩
  have e0 : s0 = St pl s0 0 s0.regs.regs (B + 80#64) s0.pstate s0.mem := by
    rw [hspB]; unfold St; rw [A, ← hpc]; exact (mkS_self s0).symm
  have hr0 : s0.regs.regs 0#5 = X0 := rfl
  have hr1 : s0.regs.regs 1#5 = X1 := rfl
  have hr2 : s0.regs.regs 2#5 = X2 := rfl
  have hn2' : 1 ≤ n2 := by omega
  have hKW : ∀ (M : Memory), Readable M X2 ks → ∀ j, j < 8 * n2 + 4 →
      M.canRead (X2 + BitVec.ofNat 64 (4 * j)) 4 = true ∧
        M.read32 (X2 + BitVec.ofNat 64 (4 * j)) = rkWord key j := by
    intro M hM j hj
    exact key_word hks' hM j (by omega)
  refine Reach.congr e0.symm ?_
  refine Reach.trans (blockP hE hrun hCL hP hQ hq0 rfl s0.regs.regs s0.pstate hr0 hr1 hr2 hal80 n2
    hn2' (by omega) (lw p 0) (lw p 1) (lw p 2) (lw p 3) (rkWord key 0) (rkWord key 1) (rkWord key 2)
    (rkWord key 3) ?_ ?_ ?_) ?_
  · intro M hM
    have := nr_word hks' hM
    rw [show (240 : Nat) = 240 from rfl] at this
    refine ⟨this.1, ?_⟩
    rw [show BitVec.ofNat 32 (2 * n2) = BitVec.ofNat 32 (rounds key.length) by rw [hrn]]
    exact this.2
  · intro M hM
    have a0 := hKW M hM 0 (by omega)
    have a1 := hKW M hM 1 (by omega)
    have a2 := hKW M hM 2 (by omega)
    have a3 := hKW M hM 3 (by omega)
    have e3 : X2 + 8#64 + 4#64 = X2 + BitVec.ofNat 64 (4 * 3) := by bv_omega
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.reduceMul] at a0 a1 a2 a3
    rw [e3]
    exact ⟨a0.1, a1.1, a2.1, a3.1, a0.2, a1.2, a2.2, a3.2⟩
  · intro M hM
    have a0 := inp_word hpl hM 0 (by omega)
    have a1 := inp_word hpl hM 1 (by omega)
    have a2 := inp_word hpl hM 2 (by omega)
    have a3 := inp_word hpl hM 3 (by omega)
    have e3 : X0 + 8#64 + 4#64 = X0 + BitVec.ofNat 64 (4 * 3) := by bv_omega
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.reduceMul] at a0 a1 a2 a3
    rw [e3]
    exact ⟨a0.1, a1.1, a2.1, a3.1, a0.2, a1.2, a2.2, a3.2⟩
  rintro s ⟨r1, M1, rfl, hC1, hq1, hW, hTR, h6, h12, h13, k1, k2, k26, k27, k28⟩
  have hT1 := hQ.tbl _ _ _ hq1
  have hKr1 := hQ.key _ _ _ hq1
  have hk1 : ∀ j, j < 4 * (2 * n2 + 1) → M1.canRead (X2 + BitVec.ofNat 64 (4 * j)) 4 = true ∧
      M1.read32 (X2 + BitVec.ofNat 64 (4 * j)) = rkWord key j :=
    fun j hj => hKW M1 hKr1 j (by omega)
  have hW' : WdW r1 (RW (rkWord key) (w0W key p) (2 * 0)) := by
    show WdW r1 (w0W key p)
    simpa [WdW, Wd, w0W, bsw_lw] using hW
  refine Reach.trans (loopI hE hrun hC1 hT1 (rkWord key) (w0W key p) n2 hn2' (by omega) hk1
    (n2 - 1) 0 (by omega) r1 B s0.pstate hTR hW' (by rw [h6]; simp) h12) ?_
  rintro s ⟨r2, ps2, rfl, hIdx, hTR2, hkeep, h62⟩
  obtain ⟨kp1, kp2, -, -, -, -, -, kp13, kp26, kp27, kp28, kp29⟩ := hkeep
  have hstk : ∀ (M : Memory) (r : BitVec 5 → BitVec 64), Readable M B (stackAfter st r) → ∀ k, k < 9 →
      M.canRead (B + BitVec.ofNat 64 (8 * k)) 8 = true ∧ M.read64 (B + BitVec.ofNat 64 (8 * k)) = sv r k :=
    fun M r h k hk => stack_slot hstl r h k hk
  have hrk13 : r2 13#5 = BitVec.ofNat 64 (n2 - 1) := by rw [kp13]; exact h13
  have hkf : r2 2#5 + 32#64 + BitVec.ofNat 64 (n2 - 1) * 32#64 = X2 + BitVec.ofNat 64 (32 * n2) := by
    rw [kp2, k2]
    have : BitVec.ofNat 64 (32 * n2) = 32#64 + BitVec.ofNat 64 (n2 - 1) * 32#64 := by
      obtain ⟨m', rfl⟩ : ∃ m', n2 = m' + 1 := ⟨n2 - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; bv_omega
    rw [this]; bv_omega
  have hkw : ∀ M, Readable M X2 ks → (M.canRead (X2 + BitVec.ofNat 64 (32 * n2)) 4 = true ∧
      M.canRead (X2 + BitVec.ofNat 64 (32 * n2) + 4#64) 4 = true ∧
      M.canRead (X2 + BitVec.ofNat 64 (32 * n2) + 8#64) 4 = true ∧
      M.canRead (X2 + BitVec.ofNat 64 (32 * n2) + 12#64) 4 = true ∧
      M.read32 (X2 + BitVec.ofNat 64 (32 * n2)) = rkWord key (8 * n2) ∧
      M.read32 (X2 + BitVec.ofNat 64 (32 * n2) + 4#64) = rkWord key (8 * n2 + 1) ∧
      M.read32 (X2 + BitVec.ofNat 64 (32 * n2) + 8#64) = rkWord key (8 * n2 + 2) ∧
      M.read32 (X2 + BitVec.ofNat 64 (32 * n2) + 12#64) = rkWord key (8 * n2 + 3)) := by
    intro M hM
    have a0 := hKW M hM (8 * n2) (by omega)
    have a1 := hKW M hM (8 * n2 + 1) (by omega)
    have a2 := hKW M hM (8 * n2 + 2) (by omega)
    have a3 := hKW M hM (8 * n2 + 3) (by omega)
    have e0 : X2 + BitVec.ofNat 64 (4 * (8 * n2)) = X2 + BitVec.ofNat 64 (32 * n2) := by
      rw [show 4 * (8 * n2) = 32 * n2 by omega]
    have e1 : X2 + BitVec.ofNat 64 (4 * (8 * n2 + 1)) = X2 + BitVec.ofNat 64 (32 * n2) + 4#64 := by
      rw [show 4 * (8 * n2 + 1) = 32 * n2 + 4 by omega]; bv_omega
    have e2 : X2 + BitVec.ofNat 64 (4 * (8 * n2 + 2)) = X2 + BitVec.ofNat 64 (32 * n2) + 8#64 := by
      rw [show 4 * (8 * n2 + 2) = 32 * n2 + 8 by omega]; bv_omega
    have e3 : X2 + BitVec.ofNat 64 (4 * (8 * n2 + 3)) = X2 + BitVec.ofNat 64 (32 * n2) + 12#64 := by
      rw [show 4 * (8 * n2 + 3) = 32 * n2 + 12 by omega]; bv_omega
    rw [e0] at a0; rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
    exact ⟨a0.1, a1.1, a2.1, a3.1, a0.2, a1.2, a2.2, a3.2⟩
  have hsvF : ∀ M, Readable M B (stackAfter st s0.regs.regs) →
      (M.canRead (B + 0x40#64) 8 = true ∧ M.read64 (B + 0x40#64) = s0.regs.regs 25#5 ∧
      M.canRead (B + 0x20#64) 8 = true ∧ M.canRead (B + 0x20#64 + 8#64) 8 = true ∧
      M.read64 (B + 0x20#64) = s0.regs.regs 21#5 ∧ M.read64 (B + 0x20#64 + 8#64) = s0.regs.regs 22#5) := by
    intro M h
    have a := hstk M _ h 8 (by omega)
    have b := hstk M _ h 4 (by omega)
    have c := hstk M _ h 5 (by omega)
    have e1 : B + 0x20#64 = B + BitVec.ofNat 64 (8 * 4) := by bv_omega
    have e2 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 (8 * 5) := by bv_omega
    have e0 : B + 0x40#64 = B + BitVec.ofNat 64 (8 * 8) := by bv_omega
    rw [e1, e2, e0]
    exact ⟨a.1, a.2, b.1, c.1, b.2, c.2⟩
  have hI : Idx r2 (RW (rkWord key) (w0W key p) (2 * n2 - 1)).1 (RW (rkWord key) (w0W key p) (2 * n2 - 1)).2.1
      (RW (rkWord key) (w0W key p) (2 * n2 - 1)).2.2.1 (RW (rkWord key) (w0W key p) (2 * n2 - 1)).2.2.2 := hIdx
  refine Reach.trans (blockF hE hrun hC1 hQ hq1 (r := r2) (B := B) (sp := B) ps2 _ _ _ _ _ _ _ _ _ _ _ (n2 - 1) (by omega)
    hTR2 hI (by rw [kp1]; exact k1.trans hr1) rfl halB hrk13 hkf hkw hsvF) ?_
  rintro s ⟨r3, M4, w0, w1, w2, w3, rfl, hC4, hq4, hw0, hw1, hw2, hw3, h25, h21, h22, h26, h27, h28⟩
  have hSt4 := hQ.stk _ _ _ hq4
  have hsvE : Readable M4 B (stackAfter st s0.regs.regs) →
      (M4.canRead (B + 0x30#64) 8 = true ∧ M4.canRead (B + 0x30#64 + 8#64) 8 = true ∧
      M4.read64 (B + 0x30#64) = s0.regs.regs 23#5 ∧ M4.read64 (B + 0x30#64 + 8#64) = s0.regs.regs 24#5 ∧
      M4.canRead (B + 0x10#64) 8 = true ∧ M4.canRead (B + 0x10#64 + 8#64) 8 = true ∧
      M4.read64 (B + 0x10#64) = s0.regs.regs 19#5 ∧ M4.read64 (B + 0x10#64 + 8#64) = s0.regs.regs 20#5 ∧
      M4.canRead B 8 = true ∧ M4.canRead (B + 8#64) 8 = true ∧
      M4.read64 B = s0.regs.regs 29#5 ∧ M4.read64 (B + 8#64) = s0.regs.regs 30#5) := by
    intro h
    have a6 := hstk M4 _ h 6 (by omega)
    have a7 := hstk M4 _ h 7 (by omega)
    have a2 := hstk M4 _ h 2 (by omega)
    have a3 := hstk M4 _ h 3 (by omega)
    have a0 := hstk M4 _ h 0 (by omega)
    have a1 := hstk M4 _ h 1 (by omega)
    have e6 : B + 0x30#64 = B + BitVec.ofNat 64 (8 * 6) := by bv_omega
    have e7 : B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 (8 * 7) := by bv_omega
    have e2 : B + 0x10#64 = B + BitVec.ofNat 64 (8 * 2) := by bv_omega
    have e3 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 (8 * 3) := by bv_omega
    have e1 : B + 8#64 = B + BitVec.ofNat 64 (8 * 1) := by bv_omega
    rw [e6, e7, e2, e3, e1]
    simp only [Nat.mul_zero, BitVec.add_zero ] at a0
    exact ⟨a6.1, a7.1, a6.2, a7.2, a2.1, a3.1, a2.2, a3.2, a0.1, a1.1, a0.2, a1.2⟩
  refine Reach.trans (blockE hE hrun hC4 hSt4 r3 ps2 halB _ _ _ _ _ _ hsvE) ?_
  rintro s ⟨r4, rfl, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29⟩
  apply Reach.done
  refine AesGcmAllFw.done_of_mkS (s1 := s0) hrun rfl ?_ ?_ (fun k _ _ => rfl) ?_
  · exact hspB
  · intro k h1 h2
    have : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 25#5 ∨ k = 26#5 ∨
        k = 27#5 ∨ k = 28#5 ∨ k = 29#5 := by bv_omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e19
    · exact e20
    · rw [e21, h21]
    · rw [e22, h22]
    · exact e23
    · exact e24
    · rw [e25, h25]
    · rw [e26, h26, kp26, k26]
    · rw [e27, h27, kp27, k27]
    · rw [e28, h28, kp28, k28]
    · exact e29
  · simp only [encryptCSpec]
    obtain ⟨hm, hl1, hl2⟩ := hq4
    have hbl' : buf.length = 16 := by omega
    have hbs4 : splice (splice (splice (splice buf 0 (leBytes 4 w0)) 4 (leBytes 4 w1)) 8 (leBytes 4 w2)) 12
        (leBytes 4 w3) = encrypt key p := by
      rw [splice4 _ _ _ _ _ hbl' (AesGcmAllFw.leBytes_length _ _) (AesGcmAllFw.leBytes_length _ _)
        (AesGcmAllFw.leBytes_length _ _) (AesGcmAllFw.leBytes_length _ _), hw0, hw1, hw2, hw3,
        ← tEncrypt_eq_encrypt key p hkl hpl, tEncrypt_RW key p, hrn]
      have e1 : 4 * (2 * n2) = 8 * n2 := by omega
      rw [e1]
    rw [hbs4] at hm
    have h5 := hpost M4 (encrypt key p) ((B ↦ₛ stackAfter st s0.regs.regs) ∗
      (bytesIn roK X2 ks ∗ (X ↦ᵣ tbl0) ∗ roRest pl ∗ R)) (Satisfies.of_eq hm (by ac_rfl))
    have hsf : (B ↦ₛ stackAfter st s0.regs.regs) ⊢ stackFrame s0 80 := by
      have := bytes_entails_memRegion B (stackAfter st s0.regs.regs)
      rwa [hl1] at this
    rw [roData_eq pl]
    have h6 := sat_sep_mono (Satisfies.of_eq h5 (by ac_rfl) :
      M4 ⊨ (B ↦ₛ stackAfter st s0.regs.regs) ∗ (ioPost io X0 X1 p (encrypt key p) ∗
        (bytesIn roK X2 ks ∗ (X ↦ᵣ tbl0) ∗ roRest pl ∗ R))) hsf
    exact Satisfies.of_eq h6 (by ac_rfl)

end AesGcmDebianAll.CaesEnc

alias AesGcmDebianAll.publicOk_AES_encrypt_dev := AesGcmDebianAll.CaesEnc.encrypt_ok

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "AES_encrypt" (fun _ _ => encryptCSpec) := by
  apply AesGcmDebianAll.publicOk_AES_encrypt_dev <;> assumption

end
