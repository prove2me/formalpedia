-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_AES_set_encrypt_key
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:23:02.709599+00:00
-- url     : https://prove2.me/submissions/b943f5c2-589b-428f-8277-5c42dd9180ba

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref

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

/-- Left commutativity of separating conjunction: `P ∗ (Q ∗ R) = Q ∗ (P ∗ R)`. -/
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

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

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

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

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64

end
end

section
section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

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

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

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

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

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

theorem fetch_adrp {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .adrpHi21)
    (hnr : T.relaxableAt off = false) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x9f000000#32 = 0x90000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.adr true (Reg.fromZRBits (w.extractLsb' 0 5))
        (pageOf (T.target pl r) - pageOf (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [hnr]; rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = adrpWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [ht, hk] at hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_adrp hW hr]

theorem fetch_addlo {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .addLo12)
    (hnr : (decide (4 ≤ off) && T.relaxableAt (off - 4)) = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (hW : w &&& 0xffc00000#32 = 0x91000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) ((T.target pl r).extractLsb' 0 12) false) := by
  obtain ⟨hal, hlen, _⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    unfold CodeBlock.relaxedAt
    rw [← Bool.and_assoc, hnr]; rfl
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = lo12Word 0 w (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [fetch_word hP hCL hal hlen, hpw, decode_addLo12 hW]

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
/-! Code slice of `AES_set_encrypt_key` (aes_core.o, text offset 0x10b20) and fetch lemmas. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll

def words : List (BitVec 32) := [
  
0xd503245f#32,
  0xf100001f#32,
  0xaa0003e7#32,
  0xfa401844#32,
  0x54001aa0#32,
  0x12197820#32,
  0x7102001f#32,
  0x54000dc1#32,
  0xaa0203e3#32,
  0x52800180#32,
  0x7102003f#32,
  0x54001340#32,
  0xb900f040#32,
  0xb94000e5#32,
  0x5ac008a5#32,
  0xb9000045#32,
  0xb94004e4#32,
  0x5ac00884#32,
  0xb9000444#32,
  0xb94008e6#32,
  0x5ac008c6#32,
  0xb9000846#32,
  0xb9400ce0#32,
  0x5ac00800#32,
  0xb9000c40#32,
  0xb94010e8#32,
  0x5ac00908#32,
  0xb9001048#32,
  0xb94014e8#32,
  0x5ac00908#32,
  0xb9001448#32,
  0x7103003f#32,
  0x54000b40#32,
  0xb94018e1#32,
  0x9000000a#32,
  0x90000009#32,
  0x9100014a#32,
  0x5ac00821#32,
  0xb9001841#32,
  0x91000129#32,
  0x9103004e#32,
  0xb9401ce1#32,
  0xd104014a#32,
  0x9110012d#32,
  0x9120012c#32,
  0x5ac00821#32,
  0x9130012b#32,
  0xb9001c41#32,
  0x14000018#32,
  0x53187c08#32,
  0xb8617962#32,
  0xd3505c10#32,
  0xd3483c0f#32,
  0x12001c42#32,
  0xb8687928#32,
  0xb87079a1#32,
  0x12081d08#32,
  0xb86f798f#32,
  0x2a020108#32,
  0x12101c21#32,
  0x29420870#32,
  0x12181def#32,
  0x2a0f0021#32,
  0xb940186f#32,
  0x4a100108#32,
  0x91008063#32,
  0x4a080021#32,
  0x4a020022#32,
  0x29020861#32,
  0x4a0f0041#32,
  0x4a070027#32,
  0x29031c61#32,
  0xb9401c67#32,
  0xb8404550#32,
  0x92401ce2#32,
  0x53187cef#32,
  0xd3505ce1#32,
  0xd3483ce8#32,
  0xb8627982#32,
  0xb86f796f#32,
  0xb8617921#32,
  0x12181c42#32,
  0xb86879a8#32,
  0x12001def#32,
  0x2a0f0042#32,
  0x12081c21#32,
  0x12101d08#32,
  0x4a100042#32,
  0x2a080021#32,
  0x4a020021#32,
  0x4a0100a5#32,
  0x4a050084#32,
  0x29041065#32,
  0x4a0400c6#32,
  0x4a060000#32,
  0x29050066#32,
  0x92401c01#32,
  0xeb0301df#32,
  0x54fff9e1#32,
  0x52800000#32,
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
  0xd65f03c0#32,
  0x7104003f#32,
  0x54000ea1#32,
  0xaa0203e3#32,
  0x528001c0#32,
  0x17ffff93#32,
  0x9000000c#32,
  0x90000009#32,
  0x9100018c#32,
  0x91000129#32,
  0x9102a042#32,
  0xd104018c#32,
  0x91100130#32,
  0x9120012f#32,
  0x9130012e#32,
  0x14000006#32,
  0xb9401067#32,
  0x91006063#32,
  0x4a070007#32,
  0x4a0800e1#32,
  0x29020467#32,
  0xb9401468#32,
  0xb840458d#32,
  0x92401d07#32,
  0x53187d0b#32,
  0xd3505d01#32,
  0xd3483d0a#32,
  0xb86779e7#32,
  0xb86b79cb#32,
  0xb8617921#32,
  0x12181ce7#32,
  0xb86a7a0a#32,
  0x12001d6b#32,
  0x2a0b00e7#32,
  0x12081c21#32,
  0x12101d4a#32,
  0x4a0d00e7#32,
  0x2a0a0021#32,
  0x4a070021#32,
  0x4a0100a5#32,
  0x4a050084#32,
  0x29031065#32,
  0x4a0400c6#32,
  0x4a060000#32,
  0x29040066#32,
  0xeb02007f#32,
  0x54fffc41#32,
  0x52800000#32,
  0x17ffffc0#32,
  0x52800140#32,
  0xb900f040#32,
  0x9102404c#32,
  0x9000000a#32,
  0xb94000e6#32,
  0x9100014a#32,
  0x90000009#32,
  0x91000129#32,
  0x5ac008c6#32,
  0xb9000046#32,
  0xd104014a#32,
  0x9110012f#32,
  0xb94004e5#32,
  0x9120012e#32,
  0x9130012d#32,
  0x5ac008a5#32,
  0xb9000445#32,
  0xb94008e4#32,
  0x5ac00884#32,
  0xb9000844#32,
  0xb9400ce2#32,
  0x5ac00842#32,
  0xb9000c62#32,
  0x14000002#32,
  0x91004063#32,
  0x92401c41#32,
  0x53187c48#32,
  0xd3505c40#32,
  0xd3483c47#32,
  0xb840454b#32,
  0xb86179c1#32,
  0xb86879a8#32,
  0xb8607920#32,
  0x12181c21#32,
  0xb86779e7#32,
  0x12001d08#32,
  0x2a080021#32,
  0x12081c00#32,
  0x12101ce7#32,
  0x4a0b0021#32,
  0x2a070000#32,
  0x4a010000#32,
  0x4a0000c6#32,
  0x4a0600a5#32,
  0x29021466#32,
  0x4a050084#32,
  0x4a040042#32,
  0x29030864#32,
  0xeb03019f#32,
  0x54fffce1#32,
  0x52800000#32,
  0x17ffff8c#32,
  0x12800000#32,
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
  0xd65f03c0#32,
  0x12800020#32,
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
  0xd65f03c0#32,
  0xd503201f#32,
  0xd503201f#32,
  0xd503201f#32]

abbrev F : Nat := 0x10b20

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel


/-- The words with a relocation. -/
def rel : List Nat := [34, 35, 36, 39, 122, 123, 124, 125, 168, 170, 171, 172]

theorem hrn : ∀ k : Nat, k < 256 → k ∉ rel → T.relocAt? (F + 4 * k) = none := by
  unfold rel F T; decide +kernel

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat) (hk : k < 256)
    (hr : T.relocAt? (F + 4 * k) = none)
    (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F + 4 * k)) = some ins := by
  have hk' : k < words.length := hk
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F; omega, by unfold F; omega⟩ hr hd

/-- `pc` at instruction `k` of the function. -/
def A (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

theorem A4 (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

/-- Branch targets. -/
theorem br (k k' : Nat) (off : BitVec 64) (h : BitVec.ofNat 64 (F + 4 * k) + off =
    BitVec.ofNat 64 (F + 4 * k')) : A pl k + off = A pl k' := by
  unfold A; rw [BitVec.add_assoc, h]

/-- The state at instruction `k` with registers `r` and flags `ps`. -/
abbrev St (pl : Placement) (s0 : State) (k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) : State :=
  mkS s0 (A pl k) r s0.sp ps m s0.vregs.regs

end

end AesGcmDebianAll.CaesSetKey

end
end

section
section
/-! # Instruction lemmas for `AES_set_encrypt_key` not in the framework -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll

/-- A 32-bit value held in a 64-bit register. -/
abbrev z (w : BitVec 32) : BitVec 64 := w.zeroExtend 64

theorem tz (w : BitVec 32) : (z w).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- Byte-reversal of a word (`REV w`). -/
def revW (x : BitVec 32) : BitVec 32 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8

theorem rev32_z (x : BitVec 32) : (rev32_64 (z x)).truncate 32 = revW x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rev32_64, revW, z, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and]
  interval_cases i <;> simp

theorem ext_z (w : BitVec 32) (k : Nat) (hk : k ≤ 24) : (z w).extractLsb' k 8 = w.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [z, hi]
  intro h; omega

theorem addr_tbl (D : BitVec 64) (off : Nat) (b : BitVec 8) :
    D + BitVec.ofNat 64 off + (b.zeroExtend 64 <<< 2) = D + BitVec.ofNat 64 (off + 4 * b.toNat) := by
  have := b.isLt
  bv_omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (z ((r n).truncate 32 ^^^ (r k).truncate 32))) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn, hk]

theorem ex_orr32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (z ((r n).truncate 32 ||| (r k).truncate 32))) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn, hk]

theorem ex_and32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64)
    (m32 : BitVec 32) (hm : mask.truncate 32 = m32) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (z ((r n).truncate 32 &&& m32))) sp ps m v := by
  subst hm
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32, hd, hn]

theorem ex_cmp32 (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) (i32 : BitVec 32)
    (hi : (imm.zeroExtend 64).truncate 32 = i32) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry32 ((r n).truncate 32) (~~~i32) true).2 m v := by
  subst hi
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hn]

theorem ex_movz32' (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (z (imm.zeroExtend 32))) sp ps m v := by
  have : ((imm.zeroExtend 64).truncate 32) = imm.zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  simp [execInstWithSvc, State.writeReg, hd, this]

theorem ex_movn32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVN (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (z (~~~(imm.zeroExtend 32)))) sp ps m v := by
  have : ((~~~(imm.zeroExtend 64)).truncate 32) = ~~~(imm.zeroExtend 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  simp [execInstWithSvc, State.writeReg, hd, this]

theorem ex_movz64' (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) 0#16 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_rev32 (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr d)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (z (revW ((r d).truncate 32)))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, tz, rev32_z]

theorem ex_ccmp (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 5) (nzcv : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) imm nzcv c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2
         else PState.ofBits4 nzcv) m v := by
  by_cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, execCondCompare, evalAddSub, State.readReg, State.readReg64, RegFile.read, State.setPState,
      State.advancePC, hn, h, mkS]

theorem ex_lsr24 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 24 31) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).extractLsb' 24 8).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execBitfield, evalBitfield, State.readReg, State.writeReg, State.readReg32,
    hd, hn]
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, if_true]
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]
  interval_cases i <;> simp

theorem ex_ubfx16 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 16 23) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).extractLsb' 16 8).zeroExtend 64)) sp ps m v := by
  have e : ((r n) >>> 16) &&& 0xff#64 = ((r n).extractLsb' 16 8).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
    interval_cases i <;> simp
  simp [execInstWithSvc, execBitfield, evalBitfield, State.readReg, State.writeReg, hd, hn, e]

theorem ex_ubfx8 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 8 15) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).extractLsb' 8 8).zeroExtend 64)) sp ps m v := by
  have e : ((r n) >>> 8) &&& 0xff#64 = ((r n).extractLsb' 8 8).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
    interval_cases i <;> simp
  simp [execInstWithSvc, execBitfield, evalBitfield, State.readReg, State.writeReg, hd, hn, e]

theorem ex_andff (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) 0xff#64) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).extractLsb' 0 8).zeroExtend 64)) sp ps m v := by
  have e : (r n) &&& 0xff#64 = ((r n).extractLsb' 0 8).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
    interval_cases i <;> simp
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn, e]

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (z (m.read32 (r n + off)))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrw_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t (z (m.read32 (r n)))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrw_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + (r k <<< 2)) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 2))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (z (m.read32 (r n + (r k <<< 2))))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strw (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r a).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldpw (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n + off) 4 = true) (h2 : m.canRead (r n + off + 4#64) 4 = true) :
    execInstWithSvc svc (.ldp .W32 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd (upd r a (z (m.read32 (r n + off)))) b (z (m.read32 (r n + off + 4#64)))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, h1, h2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg, MemWidth.bytes]

theorem ex_stpw (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canWrite (r n + off) 4 = true) (h2 : m.canWrite (r n + off + 4#64) 4 = true) :
    execInstWithSvc svc (.stp .W32 (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write32 (r n + off) ((r a).truncate 32)).write32 (r n + off + 4#64)
          ((r b).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, h1, h2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg, MemWidth.bytes]

end exec

end AesGcmDebianAll.CaesSetKey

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

/-- Four consecutive words as a slice of any flattened word list. -/
theorem flatten_slice (f : Nat → Word) (n i m : Nat) (h : ∀ j < n, (f j).length = 4)
    (him : i + m ≤ n) :
    ((((List.range n).map f).flatten).drop (4 * i)).take (4 * m) =
      ((List.range' i m).map f).flatten := by
  have e : List.range n = List.range' 0 i ++ List.range' i m ++ List.range' (i + m) (n - (i + m)) := by
    rw [List.range_eq_range']
    have h1 := List.range'_append (s := 0) (m := i) (n := m) (step := 1)
    have h2 := List.range'_append (s := 0) (m := i + m) (n := n - (i + m)) (step := 1)
    simp only [Nat.zero_add, Nat.one_mul] at h1 h2
    rw [h1, h2]; congr 1; omega
  have l1 : ((List.range' 0 i).map f).flatten.length = 4 * i := by
    rw [← List.range_eq_range']
    exact flatten_map_range_length f i (fun j hj => h j (by omega))
  have l2 : ∀ (s m : Nat), s + m ≤ n → ((List.range' s m).map f).flatten.length = 4 * m := by
    intro s m
    induction m generalizing s with
    | zero => intro; simp
    | succ m ih =>
      intro hs
      rw [List.range'_succ, List.map_cons, List.flatten_cons, List.length_append,
        ih (s + 1) (by omega), h s (by omega)]; omega
  rw [e, List.map_append, List.map_append, List.flatten_append, List.flatten_append,
    List.append_assoc, List.drop_left' l1, List.take_left' (l2 i m him)]

end AesGcmDebianAll.CaesKey

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Fips197

theorem word4_xor (a b c d a' b' c' d' : BitVec 8) :
    word4 a b c d ^^^ word4 a' b' c' d' = word4 (a ^^^ a') (b ^^^ b') (c ^^^ c') (d ^^^ d') := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem extract24 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 24 8 = a := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem extract16 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 16 8 = b := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem extract8 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 8 8 = c := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem extract0 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 0 8 = d := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

end AesGcmDebianAll

end
end

section
section
/-! # `AES_set_encrypt_key`: the key schedule on 32-bit words, and the Te tables -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open AesGcmDebian Fips197 AesGcmDebianAll AesGcmDebianAll.CaesKey

/-- The 4-byte list as a big-endian word. -/
def wl (w : List (BitVec 8)) : BitVec 32 := word4 (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0)

/-- `SUBWORD` on a word. -/
def sb (w : BitVec 32) : BitVec 32 :=
  word4 (sbox (w.extractLsb' 24 8)) (sbox (w.extractLsb' 16 8)) (sbox (w.extractLsb' 8 8))
    (sbox (w.extractLsb' 0 8))

/-- `ROTWORD` on a word. -/
def rotl8 (w : BitVec 32) : BitVec 32 :=
  word4 (w.extractLsb' 16 8) (w.extractLsb' 8 8) (w.extractLsb' 0 8) (w.extractLsb' 24 8)

/-- `Rcon[j]` as a word. -/
def rcW (j : Nat) : BitVec 32 := word4 ((rcon j).getD 0 0) 0 0 0

theorem len4 (p : List (BitVec 8)) (hp : p.length = 4) : ∃ a b c d, p = [a, b, c, d] := by
  match p, hp with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem wl_xor (a b : List (BitVec 8)) (ha : a.length = 4) (hb : b.length = 4) :
    wl (xorBytes a b) = wl a ^^^ wl b := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := len4 _ ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := len4 _ hb
  simp [wl, xorBytes, word4_xor]

theorem wl_cons4 (a b c d : BitVec 8) : wl [a, b, c, d] = word4 a b c d := rfl

theorem wl_temp (nk i : Nat) (p : Word) (hp : p.length = 4) :
    wl (temp nk i p) =
      if i % nk = 0 then sb (rotl8 (wl p)) ^^^ rcW (i / nk)
      else if 6 < nk ∧ i % nk = 4 then sb (wl p) else wl p := by
  obtain ⟨a, b, c, d, rfl⟩ := len4 _ hp
  unfold temp
  split
  · have h4 : (rcon (i / nk)).length = 4 := by simp [rcon]
    rw [wl_xor _ _ (by simp [subWord, rotWord]) h4]
    simp only [wl_cons4, subWord, rotWord, rotl8, sb, rcW, wl, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, extract24, extract16, extract8, extract0, List.getD_cons_zero,
      List.getD_cons_succ, rcon]
  · split
    · simp [wl_cons4, subWord, sb, wl, extract24, extract16, extract8, extract0]
    · rfl

theorem ek_slice (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < (4 * (key.length / 4 + 6) + 4)) :
    ((expandedKey key).drop (4 * i)).take 4 = W key i := by
  have h := flatten_slice (W key) ((4 * (key.length / 4 + 6) + 4)) i 1 (fun j hj => W_length key hk j hj) (by omega)
  rw [← expandedKey_eq key hk] at h
  have l := W_length key hk i hi
  simpa [List.range'_succ] using h

theorem rkWord_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < (4 * (key.length / 4 + 6) + 4)) : rkWord key i = wl (W key i) := by
  have e := ek_slice key hk i hi
  have l := W_length key hk i hi
  simp only [rkWord, wl]
  have g : ∀ j, j < 4 → (expandedKey key).getD (4 * i + j) 0 = (W key i).getD j 0 := by
    intro j hj
    rw [← e]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj]
  have g0 := g 0 (by omega)
  rw [Nat.add_zero] at g0
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]

theorem rkWord_init (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < key.length / 4) :
    rkWord key i = word4 (key.getD (4 * i) 0) (key.getD (4 * i + 1) 0) (key.getD (4 * i + 2) 0)
      (key.getD (4 * i + 3) 0) := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by rcases hk with h | h | h <;> omega
  rw [rkWord_eq key hk i (by omega), W_init key i hi]
  unfold wl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp only [show (0 : Nat) < 4 by omega, show (1 : Nat) < 4 by omega, show (2 : Nat) < 4 by omega,
    show (3 : Nat) < 4 by omega, if_true, Nat.add_zero]

theorem rkWord_rec (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (h1 : key.length / 4 ≤ i) (h2 : i < (4 * (key.length / 4 + 6) + 4)) :
    rkWord key i = rkWord key (i - key.length / 4) ^^^
      (if i % (key.length / 4) = 0 then sb (rotl8 (rkWord key (i - 1))) ^^^ rcW (i / (key.length / 4))
       else if 6 < key.length / 4 ∧ i % (key.length / 4) = 4 then sb (rkWord key (i - 1))
       else rkWord key (i - 1)) := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by rcases hk with h | h | h <;> omega
  rw [rkWord_eq key hk i h2, rkWord_eq key hk (i - key.length / 4) (by omega),
    rkWord_eq key hk (i - 1) (by omega), W_rec key i (by omega) h1,
    wl_xor _ _ (W_length key hk _ (by omega))
      (by
        unfold temp
        have b := W_length key hk (i - 1) (by omega)
        split
        · simp [xorBytes, subWord, rotWord, rcon, b]
        · split
          · simp [subWord, b]
          · exact b),
    wl_temp _ _ _ (W_length key hk _ (by omega))]


abbrev data9 : List (BitVec 8) := opensslDebianAesGcmAllPlacedData9

/-! ## The schedule in the C layout -/

theorem eC_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    expandedKeyC key = ((List.range (4 * (key.length / 4 + 6) + 4)).map
      fun i => (W key i).reverse).flatten := by
  have el := expandedKey_length key hk
  have hk0 : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold expandedKeyC
  simp only []
  rw [show (expandedKey key).length / 4 = 4 * (key.length / 4 + 6) + 4 by omega, List.flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i < 4 * (key.length / 4 + 6) + 4 := List.mem_range.mp hi
  rw [ek_slice key hk i hi']

theorem eC_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (expandedKeyC key).length = 4 * (4 * (key.length / 4 + 6) + 4) := by
  rw [eC_eq key hk, flatten_map_range_length _ _ (fun i hi => by
    rw [List.length_reverse]; exact W_length key hk i hi)]

theorem eC_word (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < 4 * (key.length / 4 + 6) + 4) :
    ((expandedKeyC key).drop (4 * i)).take 4 = leBytes 4 (rkWord key i) := by
  have h := flatten_slice (fun i => (W key i).reverse) (4 * (key.length / 4 + 6) + 4) i 1
    (fun j hj => by rw [List.length_reverse]; exact W_length key hk j hj) (by omega)
  rw [← eC_eq key hk] at h
  have l := W_length key hk i hi
  obtain ⟨a, b, c, d, hw⟩ := len4 _ l
  rw [rkWord_eq key hk i hi, hw]
  simpa [List.range'_succ, List.range_succ, wl_cons4, leBytes, extract24, extract16, extract8, extract0, hw] using h

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open AesGcmDebian Fips197 AesGcmDebianAll AesGcmDebianAll.CaesKey Arm64 Arm64.Obj AesGcmAllFw

/-! ## The tables -/

theorem data9_length : data9.length = 8496 := by
  unfold data9 opensslDebianAesGcmAllPlacedData9; decide +kernel

theorem leBytes_eq_bytesOfWordLE (w : BitVec 32) : leBytes 4 w = bytesOfWordLE w := by
  simp [leBytes, bytesOfWordLE, bytesLE]
  intro a ha
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * a + j < 32 := by omega
  simp [hj, this]
  intro _; omega

theorem slice_of (o n : Nat) (L : List (BitVec 8)) (x : Nat) (hx : 4 * x + 4 ≤ n) :
    (L.drop (o + 4 * x)).take 4 = (((L.drop o).take n).drop (4 * x)).take 4 := by
  rw [List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)]

theorem sl_te2 : (data9.drop 0).take 1024 = (List.range 256).flatMap (fun x => bytesOfWordLE (te2 x)) := by
  unfold data9 opensslDebianAesGcmAllPlacedData9; decide +kernel
theorem sl_te3 : (data9.drop 1024).take 1024 = (List.range 256).flatMap (fun x => bytesOfWordLE (te3 x)) := by
  unfold data9 opensslDebianAesGcmAllPlacedData9; decide +kernel
theorem sl_te0 : (data9.drop 2048).take 1024 = (List.range 256).flatMap (fun x => bytesOfWordLE (te0 x)) := by
  unfold data9 opensslDebianAesGcmAllPlacedData9; decide +kernel
theorem sl_te1 : (data9.drop 3072).take 1024 = (List.range 256).flatMap (fun x => bytesOfWordLE (te1 x)) := by
  unfold data9 opensslDebianAesGcmAllPlacedData9; decide +kernel
theorem sl_rcon : (data9.drop 4096).take 40 = (List.range 10).flatMap (fun x => bytesOfWordLE (rcW (x + 1))) := by
  unfold data9 opensslDebianAesGcmAllPlacedData9 rcW; decide +kernel

theorem tab_gen (g : Nat → BitVec 32) (o N : Nat)
    (h : (data9.drop o).take (4 * N) = (List.range N).flatMap (fun x => bytesOfWordLE (g x)))
    (x : Nat) (hx : x < N) : (data9.drop (o + 4 * x)).take 4 = leBytes 4 (g x) := by
  rw [slice_of o (4 * N) data9 x (by omega), h, leBytes_eq_bytesOfWordLE]
  have := drop_take_flatMap_bytesOfWordLE g (List.range N) x (by simpa using hx)
  simpa using this

theorem tab_te2 : ∀ x : Nat, x < 256 → (data9.drop (0 + 4 * x)).take 4 = leBytes 4 (te2 x) :=
  tab_gen te2 0 256 sl_te2
theorem tab_te3 : ∀ x : Nat, x < 256 → (data9.drop (1024 + 4 * x)).take 4 = leBytes 4 (te3 x) :=
  tab_gen te3 1024 256 sl_te3
theorem tab_te0 : ∀ x : Nat, x < 256 → (data9.drop (2048 + 4 * x)).take 4 = leBytes 4 (te0 x) :=
  tab_gen te0 2048 256 sl_te0
theorem tab_te1 : ∀ x : Nat, x < 256 → (data9.drop (3072 + 4 * x)).take 4 = leBytes 4 (te1 x) :=
  tab_gen te1 3072 256 sl_te1
theorem tab_rcon : ∀ x : Nat, x < 10 → (data9.drop (4096 + 4 * x)).take 4 = leBytes 4 (rcW (x + 1)) :=
  tab_gen (fun x => rcW (x + 1)) 4096 10 sl_rcon

end AesGcmDebianAll.CaesSetKey

end
end

section
section
/-! # Memory of `AES_set_encrypt_key`: the data object, the key buffer, the user key -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebianAll.CaesKey

/-! ## The read-only data object holding the Te tables -/

abbrev asym : String := "libcrypto_lib_aes_core:.rodata"

def roList (pl : Placement) : List SepProp :=
  (opensslDebianAesGcmAllLib.data.filter (·.readOnly)).map fun d =>
    pl.ρ d.sym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl d

theorem sepAll_cons_ne (a : SepProp) (L : List SepProp) (h : L ≠ []) :
    sepAll (a :: L) = a ∗ sepAll L := by
  cases L with
  | nil => exact absurd rfl h
  | cons b bs => rfl

theorem sepAll_ins (x : SepProp) : ∀ (L1 L2 : List SepProp), L1 ++ L2 ≠ [] →
    sepAll (L1 ++ x :: L2) = x ∗ sepAll (L1 ++ L2)
  | [], [], h => absurd rfl h
  | [], y :: ys, _ => by
      simp only [List.nil_append]
      exact sepAll_cons_ne x (y :: ys) (List.cons_ne_nil _ _)
  | a :: L1, L2, h => by
      by_cases h' : L1 ++ L2 = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h'
        simp only [List.nil_append, List.cons_append, sepAll]
        exact sepConj_comm _ _
      · have h2 : L1 ++ x :: L2 ≠ [] := by simp
        rw [List.cons_append, sepAll_cons_ne a _ h2, sepAll_ins x L1 L2 h',
          List.cons_append, sepAll_cons_ne a _ h', sepConj_left_comm]

theorem patched9 (pl : Placement) : opensslDebianAesGcmAllLib.patchedData pl
    { sym := asym, align := 16, bytes := data9 } = data9 := by
  simp [PlacedLib.patchedData]

theorem roList_5 (pl : Placement) : (roList pl)[5]? = some (pl.ρ asym ↦ᵣ data9) := by
  have h : (roList pl)[5]? = some (pl.ρ asym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl
      { sym := asym, align := 16, bytes := data9 }) := rfl
  rw [h, patched9]

theorem roList_len (pl : Placement) : (roList pl).length = 7 := rfl

/-- The other read-only data objects. -/
def roRest (pl : Placement) : SepProp := sepAll ((roList pl).take 5 ++ (roList pl).drop 6)

theorem roData_eq (pl : Placement) :
    roData pl = (pl.ρ asym ↦ᵣ data9) ∗ roRest pl := by
  have e : roData pl = sepAll (roList pl) := rfl
  have l5 : 5 < (roList pl).length := by rw [roList_len]; omega
  have g : (roList pl)[5]'l5 = (pl.ρ asym ↦ᵣ data9) := by
    have := roList_5 pl
    rw [List.getElem?_eq_getElem l5] at this
    exact Option.some.inj this
  have d : (roList pl) = (roList pl).take 5 ++ (pl.ρ asym ↦ᵣ data9) :: (roList pl).drop 6 := by
    calc roList pl = (roList pl).take 5 ++ (roList pl).drop 5 := (List.take_append_drop 5 _).symm
      _ = (roList pl).take 5 ++ (roList pl)[5]'l5 :: (roList pl).drop (5 + 1) := by
          rw [List.getElem_cons_drop l5]
      _ = _ := by rw [g]
  have hne : (roList pl).take 5 ++ (roList pl).drop 6 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [roList_len] at this
  have s := sepAll_ins (pl.ρ asym ↦ᵣ data9) ((roList pl).take 5) ((roList pl).drop 6) hne
  rw [e]
  conv_lhs => rw [d]
  rw [s]
  rfl


/-! ## The fixed data of a run -/

/-- `Placeable`, wrapped so the kernel need not unfold the library to type a structure field. -/
def Plc (pl : Placement) : Prop := opensslDebianAesGcmAllLib.Placeable pl

structure Ctx where
  pl : Placement
  ex : String → Option (State → State)
  s0 : State
  hE : EnvOk pl ex
  hP : Plc pl
  hrun : s0.status = .Running
  /-- user key address, `AES_KEY` address, table object address -/
  U : BitVec 64
  K : BitVec 64
  D : BitVec 64
  ro : Bool
  uk : List (BitVec 8)
  Q : SepProp

def Ctx.Rest (c : Ctx) : SepProp := bytesIn c.ro c.U c.uk ∗ (c.D ↦ᵣ data9) ∗ c.Q

/-- Memory with `kb` at the key buffer. -/
def Ctx.Mem (c : Ctx) (m : Memory) (kb : List (BitVec 8)) : Prop :=
  m ⊨ (c.K ↦ₛ kb) ∗ c.Rest

theorem Ctx.readU {c : Ctx} {m : Memory} {kb : List (BitVec 8)} (h : c.Mem m kb) :
    Readable m c.U c.uk := by
  unfold Ctx.Mem Ctx.Rest at h
  exact readable_of_bytesIn (ro := c.ro) (F := (c.K ↦ₛ kb) ∗ (c.D ↦ᵣ data9) ∗ c.Q)
    (Satisfies.of_eq h (by ac_rfl))

theorem Ctx.readD {c : Ctx} {m : Memory} {kb : List (BitVec 8)} (h : c.Mem m kb) :
    Readable m c.D data9 := by
  unfold Ctx.Mem Ctx.Rest at h
  exact readable_of_ro (F := (c.K ↦ₛ kb) ∗ bytesIn c.ro c.U c.uk ∗ c.Q)
    (Satisfies.of_eq h (by ac_rfl))

theorem Ctx.readK {c : Ctx} {m : Memory} {kb : List (BitVec 8)} (h : c.Mem m kb) :
    Readable m c.K kb := by
  unfold Ctx.Mem at h
  exact readable_of_rw h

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

/-- The key buffer holds `n` words of the schedule and the round count. -/
def KI (c : Ctx) (n : Nat) (kb : List (BitVec 8)) : Prop :=
  kb.length = 244 ∧ kb.drop 240 = leBytes 4 (BitVec.ofNat 32 (rounds c.uk.length)) ∧
    kb.take (4 * n) = (expandedKeyC c.uk).take (4 * n)

theorem Nw_le (n : Nat) (hk : KeyLenOk n) : 4 * (n / 4 + 6) + 4 ≤ 60 := by
  rcases hk with h | h | h <;> omega

/-- Store word `n` of the schedule. -/
theorem Ctx.putW (c : Ctx) (hk : KeyLenOk c.uk.length) {m : Memory} {kb : List (BitVec 8)} {n : Nat}
    (h : c.Mem m kb) (hi : KI c n kb) (hn : n < 4 * (c.uk.length / 4 + 6) + 4) (w : BitVec 32)
    (hw : w = rkWord c.uk n) :
    m.canWrite (c.K + BitVec.ofNat 64 (4 * n)) 4 = true ∧
    ∃ kb', c.Mem (m.write32 (c.K + BitVec.ofNat 64 (4 * n)) w) kb' ∧ KI c (n + 1) kb' := by
  have hb := Nw_le _ hk
  obtain ⟨hl, hd, ht⟩ := hi
  obtain ⟨cw, kb', hm', hl', ht', hv', hd'⟩ :=
    sat_write32 (H := c.Rest) (a := c.K) h (4 * n) (by omega) w
  refine ⟨cw, kb', hm', ?_, ?_, ?_⟩
  · rw [hl', hl]
  · have e2 : kb'.drop 240 = (kb'.drop (4 * n + 4)).drop (240 - (4 * n + 4)) := by
      rw [List.drop_drop]; congr 1; omega
    have e3 : kb.drop 240 = (kb.drop (4 * n + 4)).drop (240 - (4 * n + 4)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e2, hd', ← e3, hd]
  · have e := eC_word c.uk hk n hn
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, List.take_add, List.take_add, ht', ht, hv', e, hw]

/-! ## Reading -/

theorem bv32_ext (x y : BitVec 32)
    (h : ∀ j, j < 4 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 8),
    show 8 * (i / 8) + i % 8 = i by omega] using this

/-- A word read from readable bytes whose 4 bytes are `leBytes 4 w`. -/
theorem read32_of_le {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (w : BitVec 32)
    (e : (bs.drop off).take 4 = leBytes 4 w) :
    m.canRead (a + BitVec.ofNat 64 off) 4 = true ∧ m.read32 (a + BitVec.ofNat 64 off) = w := by
  refine ⟨canRead_slice h off 4 hn, bv32_ext _ _ fun j hj => ?_⟩
  rw [read32_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, List.getElem?_drop, hj, if_true] at this
  have hl : off + j < bs.length := by omega
  rw [List.getElem?_eq_getElem hl] at this
  have h2 : (leBytes 4 w)[j]? = some (w.extractLsb' (8 * j) 8) := by
    simp [leBytes, hj]
  rw [h2] at this
  exact Option.some.inj this

theorem Ctx.rdK (c : Ctx) (hk : KeyLenOk c.uk.length) {m : Memory} {kb : List (BitVec 8)} {n i : Nat}
    (h : c.Mem m kb) (hi : KI c n kb) (hin : i < n) (hn : n ≤ 4 * (c.uk.length / 4 + 6) + 4) :
    m.canRead (c.K + BitVec.ofNat 64 (4 * i)) 4 = true ∧
      m.read32 (c.K + BitVec.ofNat 64 (4 * i)) = rkWord c.uk i := by
  obtain ⟨hl, hd, ht⟩ := hi
  have hk0 : c.uk.length = 16 ∨ c.uk.length = 24 ∨ c.uk.length = 32 := by
    rcases hk with h | h | h <;> omega
  have hNw : 4 * (c.uk.length / 4 + 6) + 4 ≤ 60 := by omega
  refine read32_of_le (c.readK h) (4 * i) (by omega) _ ?_
  have e := eC_word c.uk hk i (by omega)
  rw [← e]
  have t1 : kb.take (4 * i + 4) = (expandedKeyC c.uk).take (4 * i + 4) := by
    have := congrArg (List.take (4 * i + 4)) ht
    rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at this
  have a1 : (kb.drop (4 * i)).take 4 = ((kb.take (4 * i + 4)).drop (4 * i)) := by
    rw [List.drop_take]; simp
  have a2 : ((expandedKeyC c.uk).drop (4 * i)).take 4 =
      ((expandedKeyC c.uk).take (4 * i + 4)).drop (4 * i) := by
    rw [List.drop_take]; simp
  rw [a1, a2, t1]

theorem Ctx.rdU (c : Ctx) (hk : KeyLenOk c.uk.length) {m : Memory} {kb : List (BitVec 8)} {i : Nat}
    (h : c.Mem m kb) (hi : i < c.uk.length / 4) :
    m.canRead (c.U + BitVec.ofNat 64 (4 * i)) 4 = true ∧
      revW (m.read32 (c.U + BitVec.ofNat 64 (4 * i))) = rkWord c.uk i := by
  have hk0 : 4 ≤ c.uk.length / 4 ∧ c.uk.length % 4 = 0 := by rcases hk with h | h | h <;> omega
  have r := c.readU h
  refine ⟨canRead_slice r (4 * i) 4 (by omega), ?_⟩
  rw [rkWord_init c.uk hk i hi]
  have b := fun j (hj : j < 4) => read32_of r (4 * i) (by omega) j hj
  have g : ∀ k, k < 4 → ∀ hh : 4 * i + k < c.uk.length, c.uk.getD (4 * i + k) 0 = c.uk[4 * i + k] := by
    intro k hk' hh
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
  have b0 := b 0 (by omega)
  have b1 := b 1 (by omega)
  have b2 := b 2 (by omega)
  have b3 := b 3 (by omega)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at b0 b1 b2 b3
  simp only [revW, word4]
  have g0 := g 0 (by omega) (by omega)
  simp only [Nat.add_zero] at g0
  rw [b0, b1, b2, b3, g0, g 1 (by omega) (by omega),
    g 2 (by omega) (by omega), g 3 (by omega) (by omega)]

theorem Ctx.rdT (c : Ctx) {m : Memory} {kb : List (BitVec 8)} (h : c.Mem m kb) (off : Nat) (ho : off + 1024 ≤ 8496)
    (f : Nat → BitVec 32) (ht : ∀ x : Nat, x < 256 → (data9.drop (off + 4 * x)).take 4 = leBytes 4 (f x))
    (b : BitVec 8) :
    m.canRead (c.D + BitVec.ofNat 64 off + (b.zeroExtend 64 <<< 2)) 4 = true ∧
      m.read32 (c.D + BitVec.ofNat 64 off + (b.zeroExtend 64 <<< 2)) = f b.toNat := by
  rw [addr_tbl]
  have := b.isLt
  have hl := data9_length
  exact read32_of_le (c.readD h) (off + 4 * b.toNat) (by omega) _ (ht _ (by omega))

theorem Ctx.rdR (c : Ctx) {m : Memory} {kb : List (BitVec 8)} (h : c.Mem m kb) (j : Nat) (hj : j < 10) :
    m.canRead (c.D + BitVec.ofNat 64 (4096 + 4 * j)) 4 = true ∧
      m.read32 (c.D + BitVec.ofNat 64 (4096 + 4 * j)) = rcW (j + 1) := by
  have hl := data9_length
  exact read32_of_le (c.readD h) (4096 + 4 * j) (by omega) _ (tab_rcon j hj)

end AesGcmDebianAll.CaesSetKey

end
end

section
section
open Arm64 AesGcmDebianAll AesGcmDebianAll.CaesSetKey

namespace AesGcmDebianAll.CaesSetKey

theorem w4_and3 (a b c d : BitVec 8) : word4 a b c d &&& 0xff000000#32 = word4 a 0 0 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_ofNat]
  interval_cases i <;> simp <;> (intro _; decide)

theorem w4_and2 (a b c d : BitVec 8) : word4 a b c d &&& 0xff0000#32 = word4 0 b 0 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_ofNat]
  interval_cases i <;> simp <;> (intro _; decide)

theorem w4_and1 (a b c d : BitVec 8) : word4 a b c d &&& 0xff00#32 = word4 0 0 c 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_ofNat]
  interval_cases i <;> simp <;> (intro _; decide)

theorem w4_and0 (a b c d : BitVec 8) : word4 a b c d &&& 0xff#32 = word4 0 0 0 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_ofNat]
  interval_cases i <;> simp <;> (intro _; decide)

theorem w4_or (a b c d a' b' c' d' : BitVec 8) :
    word4 a b c d ||| word4 a' b' c' d' = word4 (a ||| a') (b ||| b') (c ||| c') (d ||| d') := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_or, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem w4_xor' (a b c d a' b' c' d' : BitVec 8) :
    word4 a b c d ^^^ word4 a' b' c' d' = word4 (a ^^^ a') (b ^^^ b') (c ^^^ c') (d ^^^ d') := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem w4_x3 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 24 8 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp
theorem w4_x2 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 16 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp
theorem w4_x1 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 8 8 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp
theorem w4_x0 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 0 8 = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word4, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem tsr (t rc : BitVec 32) :
    ((te2 (t.extractLsb' 16 8).toNat &&& 0xff000000#32) ||| (te3 (t.extractLsb' 8 8).toNat &&& 0xff0000#32)) ^^^
      (((te0 (t.extractLsb' 0 8).toNat &&& 0xff00#32) ||| (te1 (t.extractLsb' 24 8).toNat &&& 0xff#32)) ^^^ rc) =
    sb (rotl8 t) ^^^ rc := by
  rw [← BitVec.xor_assoc]
  congr 1
  simp only [te0, te1, te2, te3, BitVec.ofNat_toNat, BitVec.setWidth_eq, w4_and3, w4_and2, w4_and1,
    w4_and0, w4_or, w4_xor', sb, rotl8, w4_x3, w4_x2, w4_x1, w4_x0]
  simp

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

/-- One non-branching instruction that rewrites registers only. The continuation receives the new
register function abstractly together with its defining equation. -/
theorem goR {pl : Placement} {ex : String → Option (State → State)} {cpu : V2.Cpu}
    (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 256) {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} (ins : Instr) (hd : words[k]?.bind decode = some ins)
    {R : BitVec 5 → BitVec 64}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 k r ps m) =
      mkS s0 (A pl k + 4#64) R s0.sp ps m s0.vregs.regs)
    (h : ∀ r', r' = R → Reach cpu (P pl ex) (St pl s0 (k + 1) r' ps m) Q)
    (hr : T.relocAt? (F + 4 * k) = none := by exact hrn _ (by omega) (by decide))
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r ps m) Q := by
  refine Reach.step hrun (ft hE hC k hk hr ins hd) he ?_ hg
  rw [A4]
  exact h _ rfl

/-- Likewise for an instruction that rewrites the flags. -/
theorem goF {pl : Placement} {ex : String → Option (State → State)} {cpu : V2.Cpu}
    (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 256) {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} (ins : Instr) (hd : words[k]?.bind decode = some ins)
    {ps' : PState}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 k r ps m) =
      mkS s0 (A pl k + 4#64) r s0.sp ps' m s0.vregs.regs)
    (h : Reach cpu (P pl ex) (St pl s0 (k + 1) r ps' m) Q)
    (hr : T.relocAt? (F + 4 * k) = none := by exact hrn _ (by omega) (by decide))
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r ps m) Q := by
  refine Reach.step hrun (ft hE hC k hk hr ins hd) he ?_ hg
  rw [A4]
  exact h

/-- Likewise for a store; the new memory is abstract with its defining equation. -/
theorem goM {pl : Placement} {ex : String → Option (State → State)} {cpu : V2.Cpu}
    (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 256) {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} (ins : Instr) (hd : words[k]?.bind decode = some ins)
    {m' : Memory}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 k r ps m) =
      mkS s0 (A pl k + 4#64) r s0.sp ps m' s0.vregs.regs)
    (h : ∀ m'', m'' = m' → (P pl ex).CodeLoaded m'' → Reach cpu (P pl ex) (St pl s0 (k + 1) r ps m'') Q)
    (hr : T.relocAt? (F + 4 * k) = none := by exact hrn _ (by omega) (by decide))
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r ps m) Q := by
  refine Reach.mkC hrun hC (ft hE hC k hk hr ins hd) (fun hc => ?_) hg
  rw [he] at hc ⊢
  rw [A4]
  exact h _ rfl hc

theorem addrK (K : BitVec 64) (a b n : Nat) (h : a + b = n) :
    K + BitVec.ofNat 64 a + BitVec.ofNat 64 b = K + BitVec.ofNat 64 n := by
  subst h; exact add_add_ofNat ..

theorem Ctx.canW (c : Ctx) {m : Memory} {kb : List (BitVec 8)} {n : Nat} (h : c.Mem m kb)
    (hi : KI c n kb) (i : Nat) (hn : i < 60) :
    m.canWrite (c.K + BitVec.ofNat 64 (4 * i)) 4 = true := by
  have := hi.1
  exact (sat_write32 (H := c.Rest) h (4 * i) (by omega) 0#32).1

theorem rk128 (uk : List (BitVec 8)) (h : uk.length = 16) (i : Nat) (h1 : 4 ≤ i) (h2 : i < 44) :
    rkWord uk i = rkWord uk (i - 4) ^^^
      (if i % 4 = 0 then sb (rotl8 (rkWord uk (i - 1))) ^^^ rcW (i / 4) else rkWord uk (i - 1)) := by
  have hk : KeyLenOk uk.length := Or.inl h
  have e : uk.length / 4 = 4 := by omega
  have := rkWord_rec uk hk i (by omega) (by omega)
  simp only [e] at this
  rw [this]
  simp

variable {cpu : V2.Cpu}

theorem rdTx (c : Ctx) {m : Memory} {kb : List (BitVec 8)} (h : c.Mem m kb) (off : Nat)
    (ho : off + 1024 ≤ 8496) (f : Nat → BitVec 32)
    (ht : ∀ x : Nat, x < 256 → (data9.drop (off + 4 * x)).take 4 = leBytes 4 (f x))
    (a b : BitVec 64) (x : BitVec 8) (ha : a = c.D + BitVec.ofNat 64 off) (hb : b = x.zeroExtend 64) :
    m.canRead (a + (b <<< 2)) 4 = true ∧ m.read32 (a + (b <<< 2)) = f x.toNat := by
  subst ha hb
  exact c.rdT h off ho f ht x


/-! ## Relocated sites, branches -/

theorem reloc_site (off : Nat) (kind : RelocKind) (sym : String) (addend : Int)
    (h : (T.relocAt? off).map (fun r => (r.kind, r.sym, r.addend)) = some (kind, sym, addend)) :
    ∃ r, T.relocAt? off = some r ∧ r.kind = kind ∧ r.sym = sym ∧ r.addend = addend := by
  cases e : T.relocAt? off with
  | none => rw [e] at h; simp at h
  | some r =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨r, rfl, h.1, h.2.1, h.2.2⟩

theorem tgt (pl : Placement) (rr : RelocEntry) (a : Int) (hs : rr.sym = asym) (ha : rr.addend = a) :
    T.target pl rr = addSignedAddr (pl.ρ asym) a := by
  have hl : lookup asym T.symbols = none := by unfold asym; decide +kernel
  unfold CodeBlock.target CodeBlock.resolve
  rw [hs, ha, hl]

theorem goAdrp {pl : Placement} {ex : String → Option (State → State)} {cpu : V2.Cpu}
    (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 256) {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} {rr : RelocEntry} (h : T.relocAt? (F + 4 * k) = some rr)
    (hkind : rr.kind = .adrpHi21) (hnr : T.relaxableAt (F + 4 * k) = false) {w : BitVec 32}
    (hw : T.wordAt (F + 4 * k) = w) (hW : w &&& 0x9f000000#32 = 0x90000000#32) {d : BitVec 5}
    (hd : w.extractLsb' 0 5 = d) (hd31 : d ≠ 31#5)
    (cont : ∀ r', r' = upd r d (pageOf (T.target pl rr)) → Reach cpu (P pl ex) (St pl s0 (k + 1) r' ps m) Q) :
    Reach cpu (P pl ex) (St pl s0 k r ps m) Q := by
  have hf := fetch_adrp (AesGcmAllFw.placeable hE) hC h hkind hnr hw hW
  rw [hd, fromZR_ne hd31] at hf
  refine Reach.step hrun (by exact hf) (ex_adr _ _ _ _ _ _ _ _ _ _ hd31 _) ?_
  rw [A4]
  refine cont _ ?_
  congr 1
  simp only [if_true]
  unfold A
  bv_omega

theorem goAddlo {pl : Placement} {ex : String → Option (State → State)} {cpu : V2.Cpu}
    (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 256) {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} {rr : RelocEntry} (h : T.relocAt? (F + 4 * k) = some rr)
    (hkind : rr.kind = .addLo12) (hnr : (decide (4 ≤ F + 4 * k) && T.relaxableAt (F + 4 * k - 4)) = false)
    {w : BitVec 32} (hw : T.wordAt (F + 4 * k) = w) (hW : w &&& 0xffc00000#32 = 0x91000000#32)
    {d n : BitVec 5} (hd : w.extractLsb' 0 5 = d) (hn : w.extractLsb' 5 5 = n) (hd31 : d ≠ 31#5)
    (hn31 : n ≠ 31#5)
    (cont : ∀ r', r' = upd r d (r n + ((T.target pl rr).extractLsb' 0 12).zeroExtend 64) →
      Reach cpu (P pl ex) (St pl s0 (k + 1) r' ps m) Q) :
    Reach cpu (P pl ex) (St pl s0 k r ps m) Q := by
  have hf := fetch_addlo (AesGcmAllFw.placeable hE) hC h hkind hnr hw hW
  rw [hd, hn, fromSP_ne hd31, fromSP_ne hn31] at hf
  refine Reach.step hrun (by exact hf) (ex_add_imm _ _ hd31 hn31 _) ?_
  rw [A4]
  exact cont _ rfl

theorem goB {pl : Placement} {ex : String → Option (State → State)} {cpu : V2.Cpu}
    (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 256) {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} (off : BitVec 64) (k' : Nat)
    (hd : words[k]?.bind decode = some (.b off))
    (ho : BitVec.ofNat 64 (F + 4 * k) + off = BitVec.ofNat 64 (F + 4 * k'))
    (h : Reach cpu (P pl ex) (St pl s0 k' r ps m) Q)
    (hr : T.relocAt? (F + 4 * k) = none := by exact hrn _ (by omega) (by decide)) :
    Reach cpu (P pl ex) (St pl s0 k r ps m) Q := by
  refine Reach.step hrun (ft hE hC k hk hr _ hd) (ex_b off) ?_
  rw [br k k' off ho]
  exact h

theorem goBc {pl : Placement} {ex : String → Option (State → State)} {cpu : V2.Cpu}
    (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 256) {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} (cc : CondCode) (off : BitVec 64) (k' : Nat)
    (hd : words[k]?.bind decode = some (.bCond cc off))
    (ho : BitVec.ofNat 64 (F + 4 * k) + off = BitVec.ofNat 64 (F + 4 * k'))
    (ht : ConditionHolds cc ps → Reach cpu (P pl ex) (St pl s0 k' r ps m) Q)
    (hf : ¬ ConditionHolds cc ps → Reach cpu (P pl ex) (St pl s0 (k + 1) r ps m) Q)
    (hr : T.relocAt? (F + 4 * k) = none := by exact hrn _ (by omega) (by decide)) :
    Reach cpu (P pl ex) (St pl s0 k r ps m) Q := by
  refine Reach.step hrun (ft hE hC k hk hr _ hd) (ex_bcond cc off) ?_
  by_cases hc : ConditionHolds cc ps
  · rw [if_pos hc, br k k' off ho]; exact ht hc
  · rw [if_neg hc, A4]; exact hf hc


/-! ## Flags -/

theorem cond_eq64 (x y : BitVec 64) : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, res_eq]

theorem cond_ne64 (x y : BitVec 64) : ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  simp only [ConditionHolds, res_eq]

theorem z32 (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  simp only [AddWithCarry32, if_true]
  by_cases e : x = y
  · subst e
    rw [decide_eq_true rfl, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · rw [decide_eq_false e, beq_eq_false_iff_ne]
    intro c; apply e
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat c
    have := x.isLt; have := y.isLt
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_not] at h1
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1
    omega

theorem cond_eq32 (x y : BitVec 32) : ConditionHolds .EQ (AddWithCarry32 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, z32]

theorem cond_ne32 (x y : BitVec 32) : ConditionHolds .NE (AddWithCarry32 x (~~~y) true).2 = !decide (x = y) := by
  simp only [ConditionHolds, z32]

theorem ccmp_eq (a b : BitVec 64) :
    ConditionHolds .EQ (if ConditionHolds .NE (AddWithCarry64 a (~~~(0#64)) true).2
      then (AddWithCarry64 b (~~~(0#64)) true).2 else PState.ofBits4 4#4) = decide (a = 0#64 ∨ b = 0#64) := by
  rw [cond_ne64]
  by_cases h : a = 0#64
  · rw [if_neg (by simp [h])]; simp [h]; decide
  · rw [if_pos (by simp [h]), cond_eq64]; simp [h]


/-! ## The registers x17 and above are never touched -/

def Hi (s0 : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, 17 ≤ i.toNat → r i = s0.regs.regs i

theorem lt17 (i : BitVec 5) (hi : 17 ≤ i.toNat) (k : BitVec 5) (hk : k.toNat < 17) : i ≠ k := by
  intro h; subst h; omega

theorem Hi_upd {s0 : State} {r : BitVec 5 → BitVec 64} (h : Hi s0 r) (k : BitVec 5) (hk : k.toNat < 17)
    (v : BitVec 64) : Hi s0 (upd r k v) := by
  intro i hi
  rw [upd_apply, if_neg (lt17 i hi k hk)]
  exact h i hi


/-! ## The round count, the user key, the adjacent pair -/

theorem Ctx.canW' (c : Ctx) {m : Memory} {kb : List (BitVec 8)} (h : c.Mem m kb)
    (hl : kb.length = 244) (off : Nat) (ho : off + 4 ≤ 244) :
    m.canWrite (c.K + BitVec.ofNat 64 off) 4 = true :=
  (sat_write32 (H := c.Rest) h off (by omega) 0#32).1

theorem Ctx.putNr (c : Ctx) {m : Memory} {kb : List (BitVec 8)} (h : c.Mem m kb)
    (hl : kb.length = 244) (w : BitVec 32) (hw : w = BitVec.ofNat 32 (rounds c.uk.length)) :
    ∃ kb', c.Mem (m.write32 (c.K + BitVec.ofNat 64 240) w) kb' ∧ KI c 0 kb' := by
  obtain ⟨cw, kb', hm', hl', ht', hv', hd'⟩ :=
    sat_write32 (H := c.Rest) (a := c.K) h 240 (by omega) w
  refine ⟨kb', hm', by rw [hl', hl], ?_, by simp⟩
  have e : kb.drop 244 = [] := List.drop_of_length_le (by omega)
  rw [e] at hd'
  have e2 : kb'.drop 240 = (kb'.drop 240).take 4 := by
    apply (List.take_of_length_le _).symm
    simp [List.length_drop, hl', hl]
  rw [e2, hv', hw]

theorem Ctx.rdU' (c : Ctx) (hk : KeyLenOk c.uk.length) {m : Memory} {kb : List (BitVec 8)}
    (h : c.Mem m kb) (i : Nat) (hi : i < c.uk.length / 4) (a off : BitVec 64) (ha : a = c.U)
    (ho : off = BitVec.ofNat 64 (4 * i)) :
    m.canRead (a + off) 4 = true ∧ revW (m.read32 (a + off)) = rkWord c.uk i := by
  subst ha ho; exact c.rdU hk h hi

theorem goAA {pl : Placement} {ex : String → Option (State → State)} {cpu : V2.Cpu}
    (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} {r1 r2 : RelocEntry} (h1 : T.relocAt? (F + 4 * k) = some r1)
    (h2 : T.relocAt? (F + 4 * k + 4) = some r2) (hg : T.relaxableAt (F + 4 * k) = true)
    {n : BitVec 5} {w1 w2 : BitVec 32} (hw1 : T.wordAt (F + 4 * k) = w1)
    (hw2 : T.wordAt (F + 4 * k + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    (cont : ∀ r', r' = upd r n (T.target pl r1) → Reach cpu (P pl ex) (St pl s0 (k + 2) r' ps m) Q) :
    Reach cpu (P pl ex) (St pl s0 k r ps m) Q := by
  refine adrp_add (AesGcmAllFw.placeable hE) h1 h2 hg hw1 hw2 hrd hrun hC ?_
  have := cont _ rfl
  unfold St A at this
  rw [show F + 4 * (k + 2) = F + 4 * k + 8 by omega] at this
  exact this


def wd (k : Nat) : BitVec 32 := words.getD k 0

theorem wordAt_wd (k : Nat) (hk : k < 256) : T.wordAt (F + 4 * k) = wd k := by
  have hk' : k < words.length := hk
  rw [wordAt_of_slice sl k hk']
  simp [wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']


theorem tgt4352 (pl : Placement) (rr : RelocEntry) (hs : rr.sym = asym) (ha : rr.addend = 4352) :
    T.target pl rr = pl.ρ asym + BitVec.ofNat 64 4352 := by
  rw [tgt pl rr 4352 hs ha]; rfl

theorem tgt0 (pl : Placement) (rr : RelocEntry) (hs : rr.sym = asym) (ha : rr.addend = 0) :
    T.target pl rr = pl.ρ asym := by
  rw [tgt pl rr 0 hs ha]; rfl


theorem mask80 (w : BitVec 32) : (w &&& 0xffffffbf#32 = 0x80#32) ↔ (w = 0x80#32 ∨ w = 0xc0#32) := by
  have hw : w = (w &&& 0xffffffbf#32) ||| (w &&& 0x40#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    interval_cases i <;> simp [Nat.testBit]
  constructor
  · intro h
    rw [h] at hw
    by_cases h6 : w[6] = true
    · have : w &&& 0x40#32 = 0x40#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
        interval_cases i <;> simp [h6, Nat.testBit]
      rw [this] at hw; right; rw [hw]; decide
    · have : w &&& 0x40#32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
        interval_cases i <;> simp [h6, Nat.testBit]
      rw [this] at hw; left; rw [hw]; decide
  · rintro (h | h) <;> subst h <;> decide

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem body128 (c : Ctx) (hk4 : c.uk.length = 16) (j : Nat) (hj : j < 10)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hKI : KI c (4 * j + 4) kb)
    (h2 : r 2#5 = z (rkWord c.uk (4 * j + 3))) (h3 : r 3#5 = c.K + BitVec.ofNat 64 (16 * j))
    (h4 : r 4#5 = z (rkWord c.uk (4 * j + 2))) (h5 : r 5#5 = z (rkWord c.uk (4 * j + 1)))
    (h6 : r 6#5 = z (rkWord c.uk (4 * j)))
    (h9 : r 9#5 = c.D + BitVec.ofNat 64 0) (h10 : r 10#5 = c.D + BitVec.ofNat 64 (4096 + 4 * j))
    (h13 : r 13#5 = c.D + BitVec.ofNat 64 3072) (h14 : r 14#5 = c.D + BitVec.ofNat 64 2048)
    (h15 : r 15#5 = c.D + BitVec.ofNat 64 1024) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 190 r ps m) (fun s => ∃ r' m' kb',
      s = St c.pl c.s0 213 r' ps m' ∧ c.Mem m' kb' ∧ KI c (4 * j + 8) kb' ∧ (P c.pl c.ex).CodeLoaded m' ∧
      r' 2#5 = z (rkWord c.uk (4 * j + 7)) ∧ r' 4#5 = z (rkWord c.uk (4 * j + 6)) ∧
      r' 5#5 = z (rkWord c.uk (4 * j + 5)) ∧ r' 6#5 = z (rkWord c.uk (4 * j + 4)) ∧
      r' 10#5 = r 10#5 + 4#64 ∧
      ∀ i, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 → i ≠ 8#5 → i ≠ 10#5 →
        i ≠ 11#5 → r' i = r i) := by
  have hrun := c.hrun
  have hE := c.hE
  refine goR hE hrun hCL (k := 190) (by omega) _ (by decide) (ex_andff 1#5 2#5 (by decide) (by decide)) ?_
  intro r1 e1
  refine goR hE hrun hCL (k := 191) (by omega) _ (by decide) (ex_lsr24 8#5 2#5 (by decide) (by decide)) ?_
  intro r2 e2
  refine goR hE hrun hCL (k := 192) (by omega) _ (by decide) (ex_ubfx16 0#5 2#5 (by decide) (by decide)) ?_
  intro r3 e3
  refine goR hE hrun hCL (k := 193) (by omega) _ (by decide) (ex_ubfx8 7#5 2#5 (by decide) (by decide)) ?_
  intro r4 e4
  have rr := c.rdR hm j hj
  have rc10 : m.canRead (r4 10#5) 4 = true := by simp [e1, e2, e3, e4, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z]; exact rr.1
  refine goR hE hrun hCL (k := 194) (by omega) _ (by decide) (ex_ldrw_post 11#5 10#5 (by decide) (by decide) 4#64 rc10) ?_
  intro r5 e5
  obtain ⟨hc195, hv195⟩ := rdTx c hm 2048 (by omega) te0 tab_te0 (r5 14#5) (r5 1#5) ((rkWord c.uk (4 * j + 3)).extractLsb' 0 8)
    (by simp [e1, e2, e3, e4, e5, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z]) (by simp [e1, e2, e3, e4, e5, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z])
  refine goR hE hrun hCL (k := 195) (by omega) _ (by decide) (ex_ldrw_reg 1#5 14#5 1#5 (by decide) (by decide) (by decide) hc195) ?_
  intro r6 e6
  obtain ⟨hc196, hv196⟩ := rdTx c hm 3072 (by omega) te1 tab_te1 (r6 13#5) (r6 8#5) ((rkWord c.uk (4 * j + 3)).extractLsb' 24 8)
    (by simp [e1, e2, e3, e4, e5, e6, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z])
  refine goR hE hrun hCL (k := 196) (by omega) _ (by decide) (ex_ldrw_reg 8#5 13#5 8#5 (by decide) (by decide) (by decide) hc196) ?_
  intro r7 e7
  obtain ⟨hc197, hv197⟩ := rdTx c hm 0 (by omega) te2 tab_te2 (r7 9#5) (r7 0#5) ((rkWord c.uk (4 * j + 3)).extractLsb' 16 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z])
  refine goR hE hrun hCL (k := 197) (by omega) _ (by decide) (ex_ldrw_reg 0#5 9#5 0#5 (by decide) (by decide) (by decide) hc197) ?_
  intro r8 e8
  refine goR hE hrun hCL (k := 198) (by omega) _ (by decide) (ex_and32 1#5 1#5 (by decide) (by decide) 0xff000000ff00#64 0xff00#32 (by decide)) ?_
  intro r9 e9
  obtain ⟨hc199, hv199⟩ := rdTx c hm 1024 (by omega) te3 tab_te3 (r9 15#5) (r9 7#5) ((rkWord c.uk (4 * j + 3)).extractLsb' 8 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z])
  refine goR hE hrun hCL (k := 199) (by omega) _ (by decide) (ex_ldrw_reg 7#5 15#5 7#5 (by decide) (by decide) (by decide) hc199) ?_
  intro r10 e10
  refine goR hE hrun hCL (k := 200) (by omega) _ (by decide) (ex_and32 8#5 8#5 (by decide) (by decide) 0xff000000ff#64 0xff#32 (by decide)) ?_
  intro r11 e11
  refine goR hE hrun hCL (k := 201) (by omega) _ (by decide) (ex_orr32 1#5 1#5 8#5 (by decide) (by decide) (by decide)) ?_
  intro r12 e12
  refine goR hE hrun hCL (k := 202) (by omega) _ (by decide) (ex_and32 0#5 0#5 (by decide) (by decide) 0xff000000ff000000#64 0xff000000#32 (by decide)) ?_
  intro r13 e13
  refine goR hE hrun hCL (k := 203) (by omega) _ (by decide) (ex_and32 7#5 7#5 (by decide) (by decide) 0xff000000ff0000#64 0xff0000#32 (by decide)) ?_
  intro r14 e14
  refine goR hE hrun hCL (k := 204) (by omega) _ (by decide) (ex_eor32 1#5 1#5 11#5 (by decide) (by decide) (by decide)) ?_
  intro r15 e15
  refine goR hE hrun hCL (k := 205) (by omega) _ (by decide) (ex_orr32 0#5 0#5 7#5 (by decide) (by decide) (by decide)) ?_
  intro r16 e16
  refine goR hE hrun hCL (k := 206) (by omega) _ (by decide) (ex_eor32 0#5 0#5 1#5 (by decide) (by decide) (by decide)) ?_
  intro r17 e17
  refine goR hE hrun hCL (k := 207) (by omega) _ (by decide) (ex_eor32 6#5 6#5 0#5 (by decide) (by decide) (by decide)) ?_
  intro r18 e18
  refine goR hE hrun hCL (k := 208) (by omega) _ (by decide) (ex_eor32 5#5 5#5 6#5 (by decide) (by decide) (by decide)) ?_
  intro r19 e19
  simp [-BitVec.extractLsb'_toNat, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z] at hv195 hv196 hv197 hv199
  have f0 : r17 0#5 = z (sb (rotl8 (rkWord c.uk (4 * j + 3))) ^^^ rcW (j + 1)) := by
    simp [-BitVec.extractLsb'_toNat, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, h2, h3, h4, h5, h6, h9, h10, h13, h14, h15, ext_z, hv195, hv196, hv197, hv199, rr.2, tz]
    have := congrArg z (tsr (rkWord c.uk (4 * j + 3)) (rcW (j + 1)))
    simpa [-BitVec.extractLsb'_toNat] using this
  have a0 := rk128 c.uk hk4 (4 * j + 4) (by omega) (by omega)
  have a1 := rk128 c.uk hk4 (4 * j + 5) (by omega) (by omega)
  have a2 := rk128 c.uk hk4 (4 * j + 6) (by omega) (by omega)
  have a3 := rk128 c.uk hk4 (4 * j + 7) (by omega) (by omega)
  simp only [show (4 * j + 4) % 4 = 0 by omega, show (4 * j + 5) % 4 ≠ 0 by omega,
    show (4 * j + 6) % 4 ≠ 0 by omega, show (4 * j + 7) % 4 ≠ 0 by omega, if_true, if_false,
    show 4 * j + 4 - 4 = 4 * j by omega, show 4 * j + 5 - 4 = 4 * j + 1 by omega,
    show 4 * j + 6 - 4 = 4 * j + 2 by omega, show 4 * j + 7 - 4 = 4 * j + 3 by omega,
    show 4 * j + 4 - 1 = 4 * j + 3 by omega, show 4 * j + 5 - 1 = 4 * j + 4 by omega,
    show 4 * j + 6 - 1 = 4 * j + 5 by omega, show 4 * j + 7 - 1 = 4 * j + 6 by omega,
    show (4 * j + 4) / 4 = j + 1 by omega, ite_false, ite_true, not_true] at a0 a1 a2 a3
  have g6 : r17 6#5 = z (rkWord c.uk (4 * j)) := by
    simp [e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, h6]
  have g5 : r17 5#5 = z (rkWord c.uk (4 * j + 1)) := by
    simp [e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, h5]
  have g4 : r17 4#5 = z (rkWord c.uk (4 * j + 2)) := by
    simp [e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, h4]
  have g2 : r17 2#5 = z (rkWord c.uk (4 * j + 3)) := by
    simp [e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, h2]
  have f6 : r18 6#5 = z (rkWord c.uk (4 * j + 4)) := by
    simp [e18, f0, g6, tz, a0]
  have g5' : r18 5#5 = z (rkWord c.uk (4 * j + 1)) := by simp [e18, g5]
  have f5 : r19 5#5 = z (rkWord c.uk (4 * j + 5)) := by
    simp [e19, g5', f6, tz, a1]
  have hk : KeyLenOk c.uk.length := Or.inl hk4
  have g3 : r19 3#5 = c.K + BitVec.ofNat 64 (16 * j) := by
    simp [e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, h3]
  have g4' : r19 4#5 = z (rkWord c.uk (4 * j + 2)) := by
    simp [e19, e18, g4]
  have g2' : r19 2#5 = z (rkWord c.uk (4 * j + 3)) := by
    simp [e19, e18, g2]
  have f6' : r19 6#5 = z (rkWord c.uk (4 * j + 4)) := by simp [e19, f6]
  have ea1 : r19 3#5 + 16#64 = c.K + BitVec.ofNat 64 (4 * (4 * j + 4)) := by
    rw [g3]; exact addrK c.K (16 * j) 16 _ (by omega)
  have ea2 : r19 3#5 + 16#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (4 * j + 5)) := by
    rw [g3, addrK c.K (16 * j) 16 (16 * j + 16) (by omega)]; exact addrK c.K (16 * j + 16) 4 _ (by omega)
  obtain ⟨cw1, kb1, hm1, hK1⟩ := c.putW hk hm hKI (n := 4 * j + 4) (by omega) (rkWord c.uk (4 * j + 4)) rfl
  obtain ⟨cw2, kb2, hm2, hK2⟩ := c.putW hk hm1 hK1 (n := 4 * j + 5) (by omega) (rkWord c.uk (4 * j + 5)) rfl
  have cw2' := c.canW hm hKI (4 * j + 5) (by omega)
  refine goM hE hrun hCL (k := 209) (by omega) _ (by decide)
    (ex_stpw 6#5 5#5 3#5 (by decide) (by decide) (by decide) 16#64 (by rw [ea1]; exact cw1) (by rw [ea2]; exact cw2')) ?_
  intro m1 em1 hC1
  have hmeq : m1 = (m.write32 (c.K + BitVec.ofNat 64 (4 * (4 * j + 4))) (rkWord c.uk (4 * j + 4))).write32
      (c.K + BitVec.ofNat 64 (4 * (4 * j + 5))) (rkWord c.uk (4 * j + 5)) := by
    rw [em1, ea2, ea1, f6', f5, tz, tz]
  subst hmeq
  refine goR hE hrun hC1 (k := 210) (by omega) _ (by decide) (ex_eor32 4#5 4#5 5#5 (by decide) (by decide) (by decide)) ?_
  intro r20 e20
  refine goR hE hrun hC1 (k := 211) (by omega) _ (by decide) (ex_eor32 2#5 2#5 4#5 (by decide) (by decide) (by decide)) ?_
  intro r21 e21
  have f4 : r20 4#5 = z (rkWord c.uk (4 * j + 6)) := by simp [e20, g4', f5, tz, a2]
  have f4' : r21 4#5 = z (rkWord c.uk (4 * j + 6)) := by simp [e21, f4]
  have g2'' : r20 2#5 = z (rkWord c.uk (4 * j + 3)) := by simp [e20, g2']
  have f2 : r21 2#5 = z (rkWord c.uk (4 * j + 7)) := by
    simp [e21, g2'', f4, tz, a3]
  have g3' : r21 3#5 = c.K + BitVec.ofNat 64 (16 * j) := by simp [e21, e20, g3]
  have f5' : r21 5#5 = z (rkWord c.uk (4 * j + 5)) := by simp [e21, e20, f5]
  have f6'' : r21 6#5 = z (rkWord c.uk (4 * j + 4)) := by simp [e21, e20, f6']
  have eb1 : r21 3#5 + 24#64 = c.K + BitVec.ofNat 64 (4 * (4 * j + 6)) := by
    rw [g3']; exact addrK c.K (16 * j) 24 _ (by omega)
  have eb2 : r21 3#5 + 24#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (4 * j + 7)) := by
    rw [g3', addrK c.K (16 * j) 24 (16 * j + 24) (by omega)]; exact addrK c.K (16 * j + 24) 4 _ (by omega)
  obtain ⟨cw3, kb3, hm3, hK3⟩ := c.putW hk hm2 hK2 (n := 4 * j + 6) (by omega) (rkWord c.uk (4 * j + 6)) rfl
  obtain ⟨cw4, kb4, hm4, hK4⟩ := c.putW hk hm3 hK3 (n := 4 * j + 7) (by omega) (rkWord c.uk (4 * j + 7)) rfl
  have cw3' := c.canW hm2 hK2 (4 * j + 7) (by omega)
  have cw3'' := c.canW hm2 hK2 (4 * j + 6) (by omega)
  refine goM hE hrun hC1 (k := 212) (by omega) _ (by decide)
    (ex_stpw 4#5 2#5 3#5 (by decide) (by decide) (by decide) 24#64 (by rw [eb1]; exact cw3'') (by rw [eb2]; exact cw3')) ?_
  intro m2 em2 hC2
  have hmeq2 : m2 = (((m.write32 (c.K + BitVec.ofNat 64 (4 * (4 * j + 4))) (rkWord c.uk (4 * j + 4))).write32
      (c.K + BitVec.ofNat 64 (4 * (4 * j + 5))) (rkWord c.uk (4 * j + 5))).write32 (c.K + BitVec.ofNat 64 (4 * (4 * j + 6)))
      (rkWord c.uk (4 * j + 6))).write32 (c.K + BitVec.ofNat 64 (4 * (4 * j + 7))) (rkWord c.uk (4 * j + 7)) := by
    rw [em2, eb2, eb1, f4', f2, tz, tz]
  subst hmeq2
  refine Reach.done ⟨r21, _, kb4, rfl, hm4, hK4, hC2, f2, f4', f5', f6'', ?_, ?_⟩
  · simp [e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
  · intro i i0 i1 i2 i4 i5 i6 i7 i8 i10 i11
    simp [e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, i0, i1, i2, i4, i5, i6, i7, i8, i10, i11]

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem exitA (c : Ctx) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (hCL : (P c.pl c.ex).CodeLoaded m) (hHi : Hi c.s0 r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 100 r ps m) (fun s => ∃ r', s = mkS c.s0 (c.s0.regs.regs 30#5) r' c.s0.sp ps m c.s0.vregs.regs ∧
      r' 0#5 = r 0#5 ∧ Hi c.s0 r') := by
  have hrun := c.hrun
  have hE := c.hE
  refine goR hE hrun hCL (k := 100) (by omega) _ (by decide) (ex_movz64' 1#5 (by decide)) ?_
  intro r1 e1
  have hh1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 1#5 (by decide) _
  refine goR hE hrun hCL (k := 101) (by omega) _ (by decide) (ex_movz64' 2#5 (by decide)) ?_
  intro r2 e2
  have hh2 : Hi c.s0 r2 := by rw [e2]; exact Hi_upd hh1 2#5 (by decide) _
  refine goR hE hrun hCL (k := 102) (by omega) _ (by decide) (ex_movz64' 3#5 (by decide)) ?_
  intro r3 e3
  have hh3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hh2 3#5 (by decide) _
  refine goR hE hrun hCL (k := 103) (by omega) _ (by decide) (ex_movz64' 4#5 (by decide)) ?_
  intro r4 e4
  have hh4 : Hi c.s0 r4 := by rw [e4]; exact Hi_upd hh3 4#5 (by decide) _
  refine goR hE hrun hCL (k := 104) (by omega) _ (by decide) (ex_movz64' 5#5 (by decide)) ?_
  intro r5 e5
  have hh5 : Hi c.s0 r5 := by rw [e5]; exact Hi_upd hh4 5#5 (by decide) _
  refine goR hE hrun hCL (k := 105) (by omega) _ (by decide) (ex_movz64' 6#5 (by decide)) ?_
  intro r6 e6
  have hh6 : Hi c.s0 r6 := by rw [e6]; exact Hi_upd hh5 6#5 (by decide) _
  refine goR hE hrun hCL (k := 106) (by omega) _ (by decide) (ex_movz64' 7#5 (by decide)) ?_
  intro r7 e7
  have hh7 : Hi c.s0 r7 := by rw [e7]; exact Hi_upd hh6 7#5 (by decide) _
  refine goR hE hrun hCL (k := 107) (by omega) _ (by decide) (ex_movz64' 8#5 (by decide)) ?_
  intro r8 e8
  have hh8 : Hi c.s0 r8 := by rw [e8]; exact Hi_upd hh7 8#5 (by decide) _
  refine goR hE hrun hCL (k := 108) (by omega) _ (by decide) (ex_movz64' 9#5 (by decide)) ?_
  intro r9 e9
  have hh9 : Hi c.s0 r9 := by rw [e9]; exact Hi_upd hh8 9#5 (by decide) _
  refine goR hE hrun hCL (k := 109) (by omega) _ (by decide) (ex_movz64' 10#5 (by decide)) ?_
  intro r10 e10
  have hh10 : Hi c.s0 r10 := by rw [e10]; exact Hi_upd hh9 10#5 (by decide) _
  refine goR hE hrun hCL (k := 110) (by omega) _ (by decide) (ex_movz64' 11#5 (by decide)) ?_
  intro r11 e11
  have hh11 : Hi c.s0 r11 := by rw [e11]; exact Hi_upd hh10 11#5 (by decide) _
  refine goR hE hrun hCL (k := 111) (by omega) _ (by decide) (ex_movz64' 12#5 (by decide)) ?_
  intro r12 e12
  have hh12 : Hi c.s0 r12 := by rw [e12]; exact Hi_upd hh11 12#5 (by decide) _
  refine goR hE hrun hCL (k := 112) (by omega) _ (by decide) (ex_movz64' 13#5 (by decide)) ?_
  intro r13 e13
  have hh13 : Hi c.s0 r13 := by rw [e13]; exact Hi_upd hh12 13#5 (by decide) _
  refine goR hE hrun hCL (k := 113) (by omega) _ (by decide) (ex_movz64' 14#5 (by decide)) ?_
  intro r14 e14
  have hh14 : Hi c.s0 r14 := by rw [e14]; exact Hi_upd hh13 14#5 (by decide) _
  refine goR hE hrun hCL (k := 114) (by omega) _ (by decide) (ex_movz64' 15#5 (by decide)) ?_
  intro r15 e15
  have hh15 : Hi c.s0 r15 := by rw [e15]; exact Hi_upd hh14 15#5 (by decide) _
  refine goR hE hrun hCL (k := 115) (by omega) _ (by decide) (ex_movz64' 16#5 (by decide)) ?_
  intro r16 e16
  have hh16 : Hi c.s0 r16 := by rw [e16]; exact Hi_upd hh15 16#5 (by decide) _
  refine Reach.step hrun (ft hE hCL 116 (by omega) (hrn _ (by omega) (by decide)) _ (by decide)) ex_ret ?_
  refine Reach.done ⟨r16, ?_, ?_, hh16⟩
  · rw [hh16 30#5 (by decide)]
  · simp [e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]

theorem exitB (c : Ctx) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (hCL : (P c.pl c.ex).CodeLoaded m) (hHi : Hi c.s0 r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 218 r ps m) (fun s => ∃ r', s = mkS c.s0 (c.s0.regs.regs 30#5) r' c.s0.sp ps m c.s0.vregs.regs ∧
      r' 0#5 = r 0#5 ∧ Hi c.s0 r') := by
  have hrun := c.hrun
  have hE := c.hE
  refine goR hE hrun hCL (k := 218) (by omega) _ (by decide) (ex_movz64' 1#5 (by decide)) ?_
  intro r1 e1
  have hh1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 1#5 (by decide) _
  refine goR hE hrun hCL (k := 219) (by omega) _ (by decide) (ex_movz64' 2#5 (by decide)) ?_
  intro r2 e2
  have hh2 : Hi c.s0 r2 := by rw [e2]; exact Hi_upd hh1 2#5 (by decide) _
  refine goR hE hrun hCL (k := 220) (by omega) _ (by decide) (ex_movz64' 3#5 (by decide)) ?_
  intro r3 e3
  have hh3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hh2 3#5 (by decide) _
  refine goR hE hrun hCL (k := 221) (by omega) _ (by decide) (ex_movz64' 4#5 (by decide)) ?_
  intro r4 e4
  have hh4 : Hi c.s0 r4 := by rw [e4]; exact Hi_upd hh3 4#5 (by decide) _
  refine goR hE hrun hCL (k := 222) (by omega) _ (by decide) (ex_movz64' 5#5 (by decide)) ?_
  intro r5 e5
  have hh5 : Hi c.s0 r5 := by rw [e5]; exact Hi_upd hh4 5#5 (by decide) _
  refine goR hE hrun hCL (k := 223) (by omega) _ (by decide) (ex_movz64' 6#5 (by decide)) ?_
  intro r6 e6
  have hh6 : Hi c.s0 r6 := by rw [e6]; exact Hi_upd hh5 6#5 (by decide) _
  refine goR hE hrun hCL (k := 224) (by omega) _ (by decide) (ex_movz64' 7#5 (by decide)) ?_
  intro r7 e7
  have hh7 : Hi c.s0 r7 := by rw [e7]; exact Hi_upd hh6 7#5 (by decide) _
  refine goR hE hrun hCL (k := 225) (by omega) _ (by decide) (ex_movz64' 8#5 (by decide)) ?_
  intro r8 e8
  have hh8 : Hi c.s0 r8 := by rw [e8]; exact Hi_upd hh7 8#5 (by decide) _
  refine goR hE hrun hCL (k := 226) (by omega) _ (by decide) (ex_movz64' 9#5 (by decide)) ?_
  intro r9 e9
  have hh9 : Hi c.s0 r9 := by rw [e9]; exact Hi_upd hh8 9#5 (by decide) _
  refine goR hE hrun hCL (k := 227) (by omega) _ (by decide) (ex_movz64' 10#5 (by decide)) ?_
  intro r10 e10
  have hh10 : Hi c.s0 r10 := by rw [e10]; exact Hi_upd hh9 10#5 (by decide) _
  refine goR hE hrun hCL (k := 228) (by omega) _ (by decide) (ex_movz64' 11#5 (by decide)) ?_
  intro r11 e11
  have hh11 : Hi c.s0 r11 := by rw [e11]; exact Hi_upd hh10 11#5 (by decide) _
  refine goR hE hrun hCL (k := 229) (by omega) _ (by decide) (ex_movz64' 12#5 (by decide)) ?_
  intro r12 e12
  have hh12 : Hi c.s0 r12 := by rw [e12]; exact Hi_upd hh11 12#5 (by decide) _
  refine goR hE hrun hCL (k := 230) (by omega) _ (by decide) (ex_movz64' 13#5 (by decide)) ?_
  intro r13 e13
  have hh13 : Hi c.s0 r13 := by rw [e13]; exact Hi_upd hh12 13#5 (by decide) _
  refine goR hE hrun hCL (k := 231) (by omega) _ (by decide) (ex_movz64' 14#5 (by decide)) ?_
  intro r14 e14
  have hh14 : Hi c.s0 r14 := by rw [e14]; exact Hi_upd hh13 14#5 (by decide) _
  refine goR hE hrun hCL (k := 232) (by omega) _ (by decide) (ex_movz64' 15#5 (by decide)) ?_
  intro r15 e15
  have hh15 : Hi c.s0 r15 := by rw [e15]; exact Hi_upd hh14 15#5 (by decide) _
  refine goR hE hrun hCL (k := 233) (by omega) _ (by decide) (ex_movz64' 16#5 (by decide)) ?_
  intro r16 e16
  have hh16 : Hi c.s0 r16 := by rw [e16]; exact Hi_upd hh15 16#5 (by decide) _
  refine Reach.step hrun (ft hE hCL 234 (by omega) (hrn _ (by omega) (by decide)) _ (by decide)) ex_ret ?_
  refine Reach.done ⟨r16, ?_, ?_, hh16⟩
  · rw [hh16 30#5 (by decide)]
  · simp [e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]

theorem exitC (c : Ctx) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (hCL : (P c.pl c.ex).CodeLoaded m) (hHi : Hi c.s0 r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 236 r ps m) (fun s => ∃ r', s = mkS c.s0 (c.s0.regs.regs 30#5) r' c.s0.sp ps m c.s0.vregs.regs ∧
      r' 0#5 = r 0#5 ∧ Hi c.s0 r') := by
  have hrun := c.hrun
  have hE := c.hE
  refine goR hE hrun hCL (k := 236) (by omega) _ (by decide) (ex_movz64' 1#5 (by decide)) ?_
  intro r1 e1
  have hh1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 1#5 (by decide) _
  refine goR hE hrun hCL (k := 237) (by omega) _ (by decide) (ex_movz64' 2#5 (by decide)) ?_
  intro r2 e2
  have hh2 : Hi c.s0 r2 := by rw [e2]; exact Hi_upd hh1 2#5 (by decide) _
  refine goR hE hrun hCL (k := 238) (by omega) _ (by decide) (ex_movz64' 3#5 (by decide)) ?_
  intro r3 e3
  have hh3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hh2 3#5 (by decide) _
  refine goR hE hrun hCL (k := 239) (by omega) _ (by decide) (ex_movz64' 4#5 (by decide)) ?_
  intro r4 e4
  have hh4 : Hi c.s0 r4 := by rw [e4]; exact Hi_upd hh3 4#5 (by decide) _
  refine goR hE hrun hCL (k := 240) (by omega) _ (by decide) (ex_movz64' 5#5 (by decide)) ?_
  intro r5 e5
  have hh5 : Hi c.s0 r5 := by rw [e5]; exact Hi_upd hh4 5#5 (by decide) _
  refine goR hE hrun hCL (k := 241) (by omega) _ (by decide) (ex_movz64' 6#5 (by decide)) ?_
  intro r6 e6
  have hh6 : Hi c.s0 r6 := by rw [e6]; exact Hi_upd hh5 6#5 (by decide) _
  refine goR hE hrun hCL (k := 242) (by omega) _ (by decide) (ex_movz64' 7#5 (by decide)) ?_
  intro r7 e7
  have hh7 : Hi c.s0 r7 := by rw [e7]; exact Hi_upd hh6 7#5 (by decide) _
  refine goR hE hrun hCL (k := 243) (by omega) _ (by decide) (ex_movz64' 8#5 (by decide)) ?_
  intro r8 e8
  have hh8 : Hi c.s0 r8 := by rw [e8]; exact Hi_upd hh7 8#5 (by decide) _
  refine goR hE hrun hCL (k := 244) (by omega) _ (by decide) (ex_movz64' 9#5 (by decide)) ?_
  intro r9 e9
  have hh9 : Hi c.s0 r9 := by rw [e9]; exact Hi_upd hh8 9#5 (by decide) _
  refine goR hE hrun hCL (k := 245) (by omega) _ (by decide) (ex_movz64' 10#5 (by decide)) ?_
  intro r10 e10
  have hh10 : Hi c.s0 r10 := by rw [e10]; exact Hi_upd hh9 10#5 (by decide) _
  refine goR hE hrun hCL (k := 246) (by omega) _ (by decide) (ex_movz64' 11#5 (by decide)) ?_
  intro r11 e11
  have hh11 : Hi c.s0 r11 := by rw [e11]; exact Hi_upd hh10 11#5 (by decide) _
  refine goR hE hrun hCL (k := 247) (by omega) _ (by decide) (ex_movz64' 12#5 (by decide)) ?_
  intro r12 e12
  have hh12 : Hi c.s0 r12 := by rw [e12]; exact Hi_upd hh11 12#5 (by decide) _
  refine goR hE hrun hCL (k := 248) (by omega) _ (by decide) (ex_movz64' 13#5 (by decide)) ?_
  intro r13 e13
  have hh13 : Hi c.s0 r13 := by rw [e13]; exact Hi_upd hh12 13#5 (by decide) _
  refine goR hE hrun hCL (k := 249) (by omega) _ (by decide) (ex_movz64' 14#5 (by decide)) ?_
  intro r14 e14
  have hh14 : Hi c.s0 r14 := by rw [e14]; exact Hi_upd hh13 14#5 (by decide) _
  refine goR hE hrun hCL (k := 250) (by omega) _ (by decide) (ex_movz64' 15#5 (by decide)) ?_
  intro r15 e15
  have hh15 : Hi c.s0 r15 := by rw [e15]; exact Hi_upd hh14 15#5 (by decide) _
  refine goR hE hrun hCL (k := 251) (by omega) _ (by decide) (ex_movz64' 16#5 (by decide)) ?_
  intro r16 e16
  have hh16 : Hi c.s0 r16 := by rw [e16]; exact Hi_upd hh15 16#5 (by decide) _
  refine Reach.step hrun (ft hE hCL 252 (by omega) (hrn _ (by omega) (by decide)) _ (by decide)) ex_ret ?_
  refine Reach.done ⟨r16, ?_, ?_, hh16⟩
  · rw [hh16 30#5 (by decide)]
  · simp [e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem offEq (K : BitVec 64) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : K + BitVec.ofNat 64 a = K + BitVec.ofNat 64 b) : a = b := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
  have := K.isLt
  omega

/-- The state at the top of round `j` of the 128-bit loop. -/
def Inv128 (c : Ctx) (j : Nat) (r : BitVec 5 → BitVec 64) (m : Memory) (kb : List (BitVec 8)) : Prop :=
  (P c.pl c.ex).CodeLoaded m ∧ c.Mem m kb ∧ KI c (4 * j + 4) kb ∧
  r 2#5 = z (rkWord c.uk (4 * j + 3)) ∧ r 3#5 = c.K + BitVec.ofNat 64 (16 * j) ∧
  r 4#5 = z (rkWord c.uk (4 * j + 2)) ∧ r 5#5 = z (rkWord c.uk (4 * j + 1)) ∧
  r 6#5 = z (rkWord c.uk (4 * j)) ∧ r 9#5 = c.D + BitVec.ofNat 64 0 ∧
  r 10#5 = c.D + BitVec.ofNat 64 (4096 + 4 * j) ∧ r 12#5 = c.K + BitVec.ofNat 64 144 ∧
  r 13#5 = c.D + BitVec.ofNat 64 3072 ∧ r 14#5 = c.D + BitVec.ofNat 64 2048 ∧
  r 15#5 = c.D + BitVec.ofNat 64 1024 ∧ Hi c.s0 r

def Exit128 (c : Ctx) (r : BitVec 5 → BitVec 64) (m : Memory) (kb : List (BitVec 8)) : Prop :=
  (P c.pl c.ex).CodeLoaded m ∧ c.Mem m kb ∧ KI c 44 kb ∧ Hi c.s0 r

theorem iter128 (c : Ctx) (hk4 : c.uk.length = 16) (j : Nat) (hj : j < 10)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hI : Inv128 c j r m kb) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 190 r ps m) (fun s => ∃ r' ps' m' kb',
      (j < 9 ∧ s = St c.pl c.s0 190 r' ps' m' ∧ Inv128 c (j + 1) r' m' kb') ∨
      (j = 9 ∧ s = St c.pl c.s0 215 r' ps' m' ∧ Exit128 c r' m' kb')) := by
  obtain ⟨hCL, hm, hKI, h2, h3, h4, h5, h6, h9, h10, h12, h13, h14, h15, hHi⟩ := hI
  have hrun := c.hrun
  have hE := c.hE
  refine Reach.trans (body128 c hk4 j hj r ps m kb hCL hm hKI h2 h3 h4 h5 h6 h9 h10 h13 h14 h15) ?_
  rintro s ⟨r', m', kb', rfl, hm', hKI', hCL', f2, f4, f5, f6, f10, fr⟩
  have g3 : r' 3#5 = c.K + BitVec.ofNat 64 (16 * j) := by
    rw [fr 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h3]
  have g12 : r' 12#5 = c.K + BitVec.ofNat 64 144 := by
    rw [fr 12#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h12]
  have hHi' : Hi c.s0 r' := by
    intro i hi
    rw [fr i (lt17 i hi 0#5 (by decide)) (lt17 i hi 1#5 (by decide)) (lt17 i hi 2#5 (by decide))
      (lt17 i hi 4#5 (by decide)) (lt17 i hi 5#5 (by decide)) (lt17 i hi 6#5 (by decide))
      (lt17 i hi 7#5 (by decide)) (lt17 i hi 8#5 (by decide)) (lt17 i hi 10#5 (by decide))
      (lt17 i hi 11#5 (by decide))]
    exact hHi i hi
  refine goF hE hrun hCL' (k := 213) (by omega) _ (by decide) (ex_cmp_reg 12#5 3#5 (by decide) (by decide)) ?_
  refine goBc hE hrun hCL' (k := 214) (by omega) .NE 0xffffffffffffff9c#64 189 (by decide) (by decide +kernel) ?_ ?_
  · intro hc
    rw [cond_ne64] at hc
    have hne : j ≠ 9 := by
      intro e; subst e; rw [g12, g3] at hc; simp at hc
    refine goR hE hrun hCL' (k := 189) (by omega) _ (by decide) (ex_add_imm 3#5 3#5 (by decide) (by decide) 0x10#12) ?_
    intro r'' e''
    have i1 : 4 * (j + 1) + 3 = 4 * j + 7 := by omega
    have i2 : 4 * (j + 1) + 2 = 4 * j + 6 := by omega
    have i3 : 4 * (j + 1) + 1 = 4 * j + 5 := by omega
    have i4 : 4 * (j + 1) = 4 * j + 4 := by omega
    have i5 : 4096 + 4 * (j + 1) = 4096 + 4 * j + 4 := by omega
    have i6 : 4 * (j + 1) + 4 = 4 * j + 8 := by omega
    have fr' : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 →
        i ≠ 7#5 → i ≠ 8#5 → i ≠ 10#5 → i ≠ 11#5 → r'' i = r i := by
      intro i a0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a11
      rw [e'', upd_apply, if_neg a3]
      exact fr i a0 a1 a2 a4 a5 a6 a7 a8 a10 a11
    refine Reach.done ⟨r'', _, m', kb', Or.inl ⟨by omega, rfl, hCL', hm', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [i6]; exact hKI'
    · rw [i1, e'', upd_apply, if_neg (by decide)]; exact f2
    · rw [e'', upd_same, g3, show (BitVec.zeroExtend 64 0x10#12 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
      exact addrK c.K (16 * j) 16 _ (by omega)
    · rw [i2, e'', upd_apply, if_neg (by decide)]; exact f4
    · rw [i3, e'', upd_apply, if_neg (by decide)]; exact f5
    · rw [i4, e'', upd_apply, if_neg (by decide)]; exact f6
    · rw [fr' 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9
    · rw [e'', upd_apply, if_neg (by decide), f10, h10, i5]
      exact addrK c.D (4096 + 4 * j) 4 _ (by omega)
    · rw [fr' 12#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12
    · rw [fr' 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13
    · rw [fr' 14#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
    · rw [fr' 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15
    · rw [e'']; exact Hi_upd hHi' 3#5 (by decide) _
  · intro hc
    rw [cond_ne64] at hc
    have hj9 : j = 9 := by
      have hh : r' 12#5 = r' 3#5 := by simpa using hc
      rw [g12, g3] at hh
      have := offEq c.K 144 (16 * j) (by omega) (by omega) hh
      omega
    subst hj9
    exact Reach.done ⟨r', _, m', kb', Or.inr ⟨rfl, rfl, hCL', hm', hKI', hHi'⟩⟩

theorem loop128 (c : Ctx) (hk4 : c.uk.length = 16) (n : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (kb : List (BitVec 8)), j + n = 9 → Inv128 c j r m kb →
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 190 r ps m) (fun s => ∃ r' ps' m' kb',
      s = St c.pl c.s0 215 r' ps' m' ∧ Exit128 c r' m' kb') := by
  induction n with
  | zero =>
    intro j r ps m kb hj hI
    refine Reach.trans (iter128 c hk4 j (by omega) r ps m kb hI) ?_
    rintro s ⟨r', ps', m', kb', h | h⟩
    · omega
    · obtain ⟨_, rfl, hx⟩ := h
      exact Reach.done ⟨r', ps', m', kb', rfl, hx⟩
  | succ n ih =>
    intro j r ps m kb hj hI
    refine Reach.trans (iter128 c hk4 j (by omega) r ps m kb hI) ?_
    rintro s ⟨r', ps', m', kb', h | h⟩
    · obtain ⟨_, rfl, hx⟩ := h
      exact ih (j + 1) r' ps' m' kb' (by omega) hx
    · omega

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem setup128 (c : Ctx) (hk4 : c.uk.length = 16) (hD : c.D = c.pl.ρ asym)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hl : kb.length = 244)
    (h2 : r 2#5 = c.K) (h3 : r 3#5 = c.K) (h7 : r 7#5 = c.U) (hHi : Hi c.s0 r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 165 r ps m) (fun s => ∃ r' ps' m' kb',
      s = St c.pl c.s0 190 r' ps' m' ∧ Inv128 c 0 r' m' kb') := by
  have hrun := c.hrun
  have hE := c.hE
  refine goR hE hrun hCL (k := 165) (by omega) _ (by decide) (ex_movz32' 0#5 (by decide) 10#16) ?_
  intro r1 e1
  have hh1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 0#5 (by decide) _
  have hw0 : (r1 0#5).truncate 32 = 10#32 := by simp [e1] <;> rfl
  have ea166 : r1 2#5 + 0xf0#64 = c.K + BitVec.ofNat 64 240 := by simp [e1, h2] <;> rfl
  obtain ⟨kb1, hm1, hKI1⟩ := c.putNr hm hl 10#32 (by simp [rounds, hk4])
  refine goM hE hrun hCL (k := 166) (by omega) _ (by decide) (ex_strw 0#5 2#5 (by decide) (by decide) 0xf0#64 (by rw [ea166]; exact c.canW' hm hl 240 (by omega))) ?_
  intro m1 em1 hC1
  have hm1' : c.Mem m1 kb1 := by rw [em1, ea166, hw0]; exact hm1
  refine goR hE hrun hC1 (k := 167) (by omega) _ (by decide) (ex_add_imm 12#5 2#5 (by decide) (by decide) 0x90#12) ?_
  intro r2 e2
  have hh2 : Hi c.s0 r2 := by rw [e2]; exact Hi_upd hh1 12#5 (by decide) _
  have g1_2 : r1 2#5 = c.K := by simp [e1, h2]
  have f2_12 : r2 12#5 = c.K + BitVec.ofNat 64 144 := by simp [e2, g1_2]
  obtain ⟨rr168, hrr168, hkd168, hs168, ha168⟩ := reloc_site (F + 4 * 168) .adrpHi21 asym 4352 (by decide +kernel)
  refine goAdrp hE hrun hC1 (k := 168) (by omega) hrr168 hkd168 (by decide +kernel) (wordAt_wd 168 (by omega)) (by decide +kernel) (d := 10#5) (by decide +kernel) (by decide) ?_
  intro r3 e3
  have hh3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hh2 10#5 (by decide) _
  have tg168 := tgt4352 c.pl rr168 hs168 ha168
  have f3_10 : r3 10#5 = pageOf (T.target c.pl rr168) := by simp [e3, ]
  obtain ⟨hcU169, huU169⟩ := c.rdU' (Or.inl hk4) hm1' 0 (by omega) c.U 0#64 rfl (by simp)
  rw [BitVec.add_zero] at hcU169 huU169
  have g3_7 : r3 7#5 = c.U := by simp [e1, e2, e3, h7]
  have eU169 : r3 7#5 = c.U := g3_7
  refine goR hE hrun hC1 (k := 169) (by omega) _ (by decide) (ex_ldrw 6#5 7#5 (by decide) (by decide) 0#64 (by rw [eU169]; first | exact hcU169 | simpa using hcU169)) ?_
  intro r4 e4
  have hh4 : Hi c.s0 r4 := by rw [e4]; exact Hi_upd hh3 6#5 (by decide) _
  have f4_6 : r4 6#5 = z (m1.read32 c.U) := by simp [e4, g3_7, huU169]
  have gu169 : r4 6#5 = z (m1.read32 c.U) := f4_6
  obtain ⟨rr170, hrr170, hkd170, hs170, ha170⟩ := reloc_site (F + 4 * 170) .addLo12 asym 4352 (by decide +kernel)
  refine goAddlo hE hrun hC1 (k := 170) (by omega) hrr170 hkd170 (by decide +kernel) (wordAt_wd 170 (by omega)) (by decide +kernel) (d := 10#5) (n := 10#5) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  intro r5 e5
  have hh5 : Hi c.s0 r5 := by rw [e5]; exact Hi_upd hh4 10#5 (by decide) _
  have tg170 := tgt4352 c.pl rr170 hs170 ha170
  have g4_10 : r4 10#5 = pageOf (T.target c.pl rr168) := by simp [e4, f3_10]
  have f5_10 : r5 10#5 = c.D + BitVec.ofNat 64 4352 := by simp [e5, g4_10, tg168, tg170, hD, page_add_lo]
  obtain ⟨rr171, hrr171, hkd171, hs171, ha171⟩ := reloc_site (F + 4 * 171) .adrpHi21 asym 0 (by decide +kernel)
  obtain ⟨rr172, hrr172, hkd172, hs172, ha172⟩ := reloc_site (F + 4 * 171 + 4) .addLo12 asym 0 (by decide +kernel)
  refine goAA hE hrun hC1 (k := 171) hrr171 hrr172 (by
    unfold CodeBlock.relaxableAt
    rw [hrr171, hrr172, wordAt_wd 171 (by omega), show F + 4 * 171 + 4 = F + 4 * 172 from by omega,
      wordAt_wd 172 (by omega)]
    simp only [hkd171, hkd172, hs171, hs172, ha171, ha172]
    decide) (wordAt_wd 171 (by omega)) ((congrArg T.wordAt (by omega : F + 4 * 171 + 4 = F + 4 * 172)).trans (wordAt_wd 172 (by omega))) (n := 9#5) (by decide +kernel) ?_
  intro r6 e6
  have hh6 : Hi c.s0 r6 := by rw [e6]; exact Hi_upd hh5 9#5 (by decide) _
  have tg171 := tgt0 c.pl rr171 hs171 ha171
  have f6_9 : r6 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e6, tg171, hD]
  refine goR hE hrun hC1 (k := 173) (by omega) _ (by decide) (ex_rev32 6#5 (by decide)) ?_
  intro r7 e7
  have hh7 : Hi c.s0 r7 := by rw [e7]; exact Hi_upd hh6 6#5 (by decide) _
  have g6_6 : r6 6#5 = z (m1.read32 c.U) := by simp [e5, e6, f4_6]
  have f7_6 : r7 6#5 = z (rkWord c.uk 0) := by simp [e7, g6_6, huU169]
  have g7_2 : r7 2#5 = c.K := by simp [e2, e3, e4, e5, e6, e7, g1_2]
  have ea174 : r7 2#5 + 0#64 = c.K + BitVec.ofNat 64 (4 * 0) := by simp [g7_2]
  have hv174 : (r7 6#5).truncate 32 = rkWord c.uk 0 := by simp [f7_6]
  obtain ⟨cw174, kb2, hm2, hKI2⟩ := c.putW (Or.inl hk4) hm1' hKI1 (n := 0) (by omega) (rkWord c.uk 0) rfl
  refine goM hE hrun hC1 (k := 174) (by omega) _ (by decide) (ex_strw 6#5 2#5 (by decide) (by decide) 0#64 (by rw [ea174]; exact cw174)) ?_
  intro m2 em2 hC2
  have hm2' : c.Mem m2 kb2 := by rw [em2, ea174, hv174]; exact hm2
  refine goR hE hrun hC2 (k := 175) (by omega) _ (by decide) (ex_sub_imm 10#5 10#5 (by decide) (by decide) 0x100#12) ?_
  intro r8 e8
  have hh8 : Hi c.s0 r8 := by rw [e8]; exact Hi_upd hh7 10#5 (by decide) _
  have g7_10 : r7 10#5 = c.D + BitVec.ofNat 64 4352 := by simp [e6, e7, f5_10]
  have f8_10 : r8 10#5 = c.D + BitVec.ofNat 64 4096 := by simp [e8, g7_10] <;> bv_omega
  refine goR hE hrun hC2 (k := 176) (by omega) _ (by decide) (ex_add_imm 15#5 9#5 (by decide) (by decide) 0x400#12) ?_
  intro r9 e9
  have hh9 : Hi c.s0 r9 := by rw [e9]; exact Hi_upd hh8 15#5 (by decide) _
  have g8_9 : r8 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e7, e8, f6_9]
  have f9_15 : r9 15#5 = c.D + BitVec.ofNat 64 1024 := by simp [e9, g8_9]
  obtain ⟨hcU177, huU177⟩ := c.rdU' (Or.inl hk4) hm2' 1 (by omega) c.U 4#64 rfl (by simp)
  have g9_7 : r9 7#5 = c.U := by simp [e4, e5, e6, e7, e8, e9, g3_7]
  have eU177 : r9 7#5 = c.U := g9_7
  refine goR hE hrun hC2 (k := 177) (by omega) _ (by decide) (ex_ldrw 5#5 7#5 (by decide) (by decide) 4#64 (by rw [eU177]; first | exact hcU177 | simpa using hcU177)) ?_
  intro r10 e10
  have hh10 : Hi c.s0 r10 := by rw [e10]; exact Hi_upd hh9 5#5 (by decide) _
  have f10_5 : r10 5#5 = z (m2.read32 (c.U + 4#64)) := by simp [e10, g9_7, huU177]
  refine goR hE hrun hC2 (k := 178) (by omega) _ (by decide) (ex_add_imm 14#5 9#5 (by decide) (by decide) 0x800#12) ?_
  intro r11 e11
  have hh11 : Hi c.s0 r11 := by rw [e11]; exact Hi_upd hh10 14#5 (by decide) _
  have g10_9 : r10 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e9, e10, g8_9]
  have f11_14 : r11 14#5 = c.D + BitVec.ofNat 64 2048 := by simp [e11, g10_9]
  refine goR hE hrun hC2 (k := 179) (by omega) _ (by decide) (ex_add_imm 13#5 9#5 (by decide) (by decide) 0xc00#12) ?_
  intro r12 e12
  have hh12 : Hi c.s0 r12 := by rw [e12]; exact Hi_upd hh11 13#5 (by decide) _
  have g11_9 : r11 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e11, g10_9]
  have f12_13 : r12 13#5 = c.D + BitVec.ofNat 64 3072 := by simp [e12, g11_9]
  refine goR hE hrun hC2 (k := 180) (by omega) _ (by decide) (ex_rev32 5#5 (by decide)) ?_
  intro r13 e13
  have hh13 : Hi c.s0 r13 := by rw [e13]; exact Hi_upd hh12 5#5 (by decide) _
  have g12_5 : r12 5#5 = z (m2.read32 (c.U + 4#64)) := by simp [e11, e12, f10_5]
  have f13_5 : r13 5#5 = z (rkWord c.uk 1) := by simp [e13, g12_5, huU177]
  have g13_2 : r13 2#5 = c.K := by simp [e8, e9, e10, e11, e12, e13, g7_2]
  have ea181 : r13 2#5 + 4#64 = c.K + BitVec.ofNat 64 (4 * 1) := by simp [g13_2]
  have hv181 : (r13 5#5).truncate 32 = rkWord c.uk 1 := by simp [f13_5]
  obtain ⟨cw181, kb3, hm3, hKI3⟩ := c.putW (Or.inl hk4) hm2' hKI2 (n := 1) (by omega) (rkWord c.uk 1) rfl
  refine goM hE hrun hC2 (k := 181) (by omega) _ (by decide) (ex_strw 5#5 2#5 (by decide) (by decide) 4#64 (by rw [ea181]; exact cw181)) ?_
  intro m3 em3 hC3
  have hm3' : c.Mem m3 kb3 := by rw [em3, ea181, hv181]; exact hm3
  obtain ⟨hcU182, huU182⟩ := c.rdU' (Or.inl hk4) hm3' 2 (by omega) c.U 8#64 rfl (by simp)
  have g13_7 : r13 7#5 = c.U := by simp [e10, e11, e12, e13, g9_7]
  have eU182 : r13 7#5 = c.U := g13_7
  refine goR hE hrun hC3 (k := 182) (by omega) _ (by decide) (ex_ldrw 4#5 7#5 (by decide) (by decide) 8#64 (by rw [eU182]; first | exact hcU182 | simpa using hcU182)) ?_
  intro r14 e14
  have hh14 : Hi c.s0 r14 := by rw [e14]; exact Hi_upd hh13 4#5 (by decide) _
  have f14_4 : r14 4#5 = z (m3.read32 (c.U + 8#64)) := by simp [e14, g13_7, huU182]
  refine goR hE hrun hC3 (k := 183) (by omega) _ (by decide) (ex_rev32 4#5 (by decide)) ?_
  intro r15 e15
  have hh15 : Hi c.s0 r15 := by rw [e15]; exact Hi_upd hh14 4#5 (by decide) _
  have f15_4 : r15 4#5 = z (rkWord c.uk 2) := by simp [e15, f14_4, huU182]
  have g15_2 : r15 2#5 = c.K := by simp [e14, e15, g13_2]
  have ea184 : r15 2#5 + 8#64 = c.K + BitVec.ofNat 64 (4 * 2) := by simp [g15_2]
  have hv184 : (r15 4#5).truncate 32 = rkWord c.uk 2 := by simp [f15_4]
  obtain ⟨cw184, kb4, hm4, hKI4⟩ := c.putW (Or.inl hk4) hm3' hKI3 (n := 2) (by omega) (rkWord c.uk 2) rfl
  refine goM hE hrun hC3 (k := 184) (by omega) _ (by decide) (ex_strw 4#5 2#5 (by decide) (by decide) 8#64 (by rw [ea184]; exact cw184)) ?_
  intro m4 em4 hC4
  have hm4' : c.Mem m4 kb4 := by rw [em4, ea184, hv184]; exact hm4
  obtain ⟨hcU185, huU185⟩ := c.rdU' (Or.inl hk4) hm4' 3 (by omega) c.U 12#64 rfl (by simp)
  have g15_7 : r15 7#5 = c.U := by simp [e14, e15, g13_7]
  have eU185 : r15 7#5 = c.U := g15_7
  refine goR hE hrun hC4 (k := 185) (by omega) _ (by decide) (ex_ldrw 2#5 7#5 (by decide) (by decide) 12#64 (by rw [eU185]; first | exact hcU185 | simpa using hcU185)) ?_
  intro r16 e16
  have hh16 : Hi c.s0 r16 := by rw [e16]; exact Hi_upd hh15 2#5 (by decide) _
  have f16_2 : r16 2#5 = z (m4.read32 (c.U + 12#64)) := by simp [e16, g15_7, huU185]
  refine goR hE hrun hC4 (k := 186) (by omega) _ (by decide) (ex_rev32 2#5 (by decide)) ?_
  intro r17 e17
  have hh17 : Hi c.s0 r17 := by rw [e17]; exact Hi_upd hh16 2#5 (by decide) _
  have f17_2 : r17 2#5 = z (rkWord c.uk 3) := by simp [e17, f16_2, huU185]
  have g17_3 : r17 3#5 = c.K := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, h3]
  have ea187 : r17 3#5 + 12#64 = c.K + BitVec.ofNat 64 (4 * 3) := by simp [g17_3]
  have hv187 : (r17 2#5).truncate 32 = rkWord c.uk 3 := by simp [f17_2]
  obtain ⟨cw187, kb5, hm5, hKI5⟩ := c.putW (Or.inl hk4) hm4' hKI4 (n := 3) (by omega) (rkWord c.uk 3) rfl
  refine goM hE hrun hC4 (k := 187) (by omega) _ (by decide) (ex_strw 2#5 3#5 (by decide) (by decide) 12#64 (by rw [ea187]; exact cw187)) ?_
  intro m5 em5 hC5
  have hm5' : c.Mem m5 kb5 := by rw [em5, ea187, hv187]; exact hm5
  refine goB hE hrun hC5 (k := 188) (by omega) 0x8#64 190 (by decide) (by decide +kernel) ?_
  refine Reach.done ⟨r17, _, m5, kb5, rfl, hC5, hm5', hKI5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using f17_2
  · simpa using g17_3
  have g17_4 : r17 4#5 = z (rkWord c.uk 2) := by simp [e16, e17, f15_4]
  · simpa using g17_4
  have g17_5 : r17 5#5 = z (rkWord c.uk 1) := by simp [e14, e15, e16, e17, f13_5]
  · simpa using g17_5
  have g17_6 : r17 6#5 = z (rkWord c.uk 0) := by simp [e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, f7_6]
  · simpa using g17_6
  have g17_9 : r17 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e12, e13, e14, e15, e16, e17, g11_9]
  · simpa using g17_9
  have g17_10 : r17 10#5 = c.D + BitVec.ofNat 64 4096 := by simp [e9, e10, e11, e12, e13, e14, e15, e16, e17, f8_10]
  · simpa using g17_10
  have g17_12 : r17 12#5 = c.K + BitVec.ofNat 64 144 := by simp [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, f2_12]
  · simpa using g17_12
  have g17_13 : r17 13#5 = c.D + BitVec.ofNat 64 3072 := by simp [e13, e14, e15, e16, e17, f12_13]
  · simpa using g17_13
  have g17_14 : r17 14#5 = c.D + BitVec.ofNat 64 2048 := by simp [e12, e13, e14, e15, e16, e17, f11_14]
  · simpa using g17_14
  have g17_15 : r17 15#5 = c.D + BitVec.ofNat 64 1024 := by simp [e10, e11, e12, e13, e14, e15, e16, e17, f9_15]
  · simpa using g17_15
  · exact hh17

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

/-- After the prologue common to the 192- and 256-bit paths: words `0..5` stored. -/
def QP (c : Ctx) (r : BitVec 5 → BitVec 64) (m : Memory) (kb : List (BitVec 8)) : Prop :=
  (P c.pl c.ex).CodeLoaded m ∧ c.Mem m kb ∧ KI c 6 kb ∧
  r 5#5 = z (rkWord c.uk 0) ∧ r 4#5 = z (rkWord c.uk 1) ∧ r 6#5 = z (rkWord c.uk 2) ∧
  r 0#5 = z (rkWord c.uk 3) ∧ r 8#5 = z (rkWord c.uk 5) ∧ r 2#5 = c.K ∧ r 3#5 = c.K ∧
  r 7#5 = c.U ∧ Hi c.s0 r

theorem pro (c : Ctx) (hk : KeyLenOk c.uk.length) (hge : 24 ≤ c.uk.length) (hle : c.uk.length ≤ 32)
    (w : BitVec 32) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hl : kb.length = 244)
    (h2 : r 2#5 = c.K) (h3 : r 3#5 = c.K) (h7 : r 7#5 = c.U) (h1 : (r 1#5).truncate 32 = w)
    (hn : (r 0#5).truncate 32 = BitVec.ofNat 32 (rounds c.uk.length)) (hHi : Hi c.s0 r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 12 r ps m) (fun s => ∃ r' ps' m' kb',
      (w = 0xc0#32 ∧ s = St c.pl c.s0 122 r' ps' m' ∧ QP c r' m' kb' ∧ (r' 1#5).truncate 32 = w) ∨
      (w ≠ 0xc0#32 ∧ s = St c.pl c.s0 33 r' ps' m' ∧ QP c r' m' kb' ∧ (r' 1#5).truncate 32 = w)) := by
  have hrun := c.hrun
  have hE := c.hE
  have ea12 : r 2#5 + 0xf0#64 = c.K + BitVec.ofNat 64 240 := by simp [h2] <;> rfl
  obtain ⟨kb1, hm1, hKI1⟩ := c.putNr hm hl (BitVec.ofNat 32 (rounds c.uk.length)) rfl
  refine goM hE hrun hCL (k := 12) (by omega) _ (by decide) (ex_strw 0#5 2#5 (by decide) (by decide) 0xf0#64 (by rw [ea12]; exact c.canW' hm hl 240 (by omega))) ?_
  intro m1 em1 hC1
  have hm1' : c.Mem m1 kb1 := by rw [em1, ea12, hn]; exact hm1
  obtain ⟨hcU13, huU13⟩ := c.rdU' hk hm1' 0 (by omega) c.U 0#64 rfl (by simp)
  rw [BitVec.add_zero] at hcU13 huU13
  have eU13 : r 7#5 = c.U := h7
  refine goR hE hrun hC1 (k := 13) (by omega) _ (by decide) (ex_ldrw 5#5 7#5 (by decide) (by decide) 0#64 (by rw [eU13]; first | exact hcU13 | simpa using hcU13)) ?_
  intro r1 e1
  have hh1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 5#5 (by decide) _
  have f1_5 : r1 5#5 = z (m1.read32 c.U) := by simp [e1, h7, huU13]
  refine goR hE hrun hC1 (k := 14) (by omega) _ (by decide) (ex_rev32 5#5 (by decide)) ?_
  intro r2 e2
  have hh2 : Hi c.s0 r2 := by rw [e2]; exact Hi_upd hh1 5#5 (by decide) _
  have f2_5 : r2 5#5 = z (rkWord c.uk 0) := by simp [e2, f1_5, huU13]
  have g2_2 : r2 2#5 = c.K := by simp [e1, e2, h2]
  have ea15 : r2 2#5 + 0#64 = c.K + BitVec.ofNat 64 (4 * 0) := by simp [g2_2]
  have hv15 : (r2 5#5).truncate 32 = rkWord c.uk 0 := by simp [f2_5]
  obtain ⟨cw15, kb2, hm2, hKI2⟩ := c.putW hk hm1' hKI1 (n := 0) (by omega) (rkWord c.uk 0) rfl
  refine goM hE hrun hC1 (k := 15) (by omega) _ (by decide) (ex_strw 5#5 2#5 (by decide) (by decide) 0#64 (by rw [ea15]; exact cw15)) ?_
  intro m2 em2 hC2
  have hm2' : c.Mem m2 kb2 := by rw [em2, ea15, hv15]; exact hm2
  obtain ⟨hcU16, huU16⟩ := c.rdU' hk hm2' 1 (by omega) c.U 4#64 rfl (by simp)
  have g2_7 : r2 7#5 = c.U := by simp [e1, e2, h7]
  have eU16 : r2 7#5 = c.U := g2_7
  refine goR hE hrun hC2 (k := 16) (by omega) _ (by decide) (ex_ldrw 4#5 7#5 (by decide) (by decide) 4#64 (by rw [eU16]; first | exact hcU16 | simpa using hcU16)) ?_
  intro r3 e3
  have hh3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hh2 4#5 (by decide) _
  have f3_4 : r3 4#5 = z (m2.read32 (c.U + 4#64)) := by simp [e3, g2_7, huU16]
  refine goR hE hrun hC2 (k := 17) (by omega) _ (by decide) (ex_rev32 4#5 (by decide)) ?_
  intro r4 e4
  have hh4 : Hi c.s0 r4 := by rw [e4]; exact Hi_upd hh3 4#5 (by decide) _
  have f4_4 : r4 4#5 = z (rkWord c.uk 1) := by simp [e4, f3_4, huU16]
  have g4_2 : r4 2#5 = c.K := by simp [e3, e4, g2_2]
  have ea18 : r4 2#5 + 4#64 = c.K + BitVec.ofNat 64 (4 * 1) := by simp [g4_2]
  have hv18 : (r4 4#5).truncate 32 = rkWord c.uk 1 := by simp [f4_4]
  obtain ⟨cw18, kb3, hm3, hKI3⟩ := c.putW hk hm2' hKI2 (n := 1) (by omega) (rkWord c.uk 1) rfl
  refine goM hE hrun hC2 (k := 18) (by omega) _ (by decide) (ex_strw 4#5 2#5 (by decide) (by decide) 4#64 (by rw [ea18]; exact cw18)) ?_
  intro m3 em3 hC3
  have hm3' : c.Mem m3 kb3 := by rw [em3, ea18, hv18]; exact hm3
  obtain ⟨hcU19, huU19⟩ := c.rdU' hk hm3' 2 (by omega) c.U 8#64 rfl (by simp)
  have g4_7 : r4 7#5 = c.U := by simp [e3, e4, g2_7]
  have eU19 : r4 7#5 = c.U := g4_7
  refine goR hE hrun hC3 (k := 19) (by omega) _ (by decide) (ex_ldrw 6#5 7#5 (by decide) (by decide) 8#64 (by rw [eU19]; first | exact hcU19 | simpa using hcU19)) ?_
  intro r5 e5
  have hh5 : Hi c.s0 r5 := by rw [e5]; exact Hi_upd hh4 6#5 (by decide) _
  have f5_6 : r5 6#5 = z (m3.read32 (c.U + 8#64)) := by simp [e5, g4_7, huU19]
  refine goR hE hrun hC3 (k := 20) (by omega) _ (by decide) (ex_rev32 6#5 (by decide)) ?_
  intro r6 e6
  have hh6 : Hi c.s0 r6 := by rw [e6]; exact Hi_upd hh5 6#5 (by decide) _
  have f6_6 : r6 6#5 = z (rkWord c.uk 2) := by simp [e6, f5_6, huU19]
  have g6_2 : r6 2#5 = c.K := by simp [e5, e6, g4_2]
  have ea21 : r6 2#5 + 8#64 = c.K + BitVec.ofNat 64 (4 * 2) := by simp [g6_2]
  have hv21 : (r6 6#5).truncate 32 = rkWord c.uk 2 := by simp [f6_6]
  obtain ⟨cw21, kb4, hm4, hKI4⟩ := c.putW hk hm3' hKI3 (n := 2) (by omega) (rkWord c.uk 2) rfl
  refine goM hE hrun hC3 (k := 21) (by omega) _ (by decide) (ex_strw 6#5 2#5 (by decide) (by decide) 8#64 (by rw [ea21]; exact cw21)) ?_
  intro m4 em4 hC4
  have hm4' : c.Mem m4 kb4 := by rw [em4, ea21, hv21]; exact hm4
  obtain ⟨hcU22, huU22⟩ := c.rdU' hk hm4' 3 (by omega) c.U 12#64 rfl (by simp)
  have g6_7 : r6 7#5 = c.U := by simp [e5, e6, g4_7]
  have eU22 : r6 7#5 = c.U := g6_7
  refine goR hE hrun hC4 (k := 22) (by omega) _ (by decide) (ex_ldrw 0#5 7#5 (by decide) (by decide) 12#64 (by rw [eU22]; first | exact hcU22 | simpa using hcU22)) ?_
  intro r7 e7
  have hh7 : Hi c.s0 r7 := by rw [e7]; exact Hi_upd hh6 0#5 (by decide) _
  have f7_0 : r7 0#5 = z (m4.read32 (c.U + 12#64)) := by simp [e7, g6_7, huU22]
  refine goR hE hrun hC4 (k := 23) (by omega) _ (by decide) (ex_rev32 0#5 (by decide)) ?_
  intro r8 e8
  have hh8 : Hi c.s0 r8 := by rw [e8]; exact Hi_upd hh7 0#5 (by decide) _
  have f8_0 : r8 0#5 = z (rkWord c.uk 3) := by simp [e8, f7_0, huU22]
  have g8_2 : r8 2#5 = c.K := by simp [e7, e8, g6_2]
  have ea24 : r8 2#5 + 12#64 = c.K + BitVec.ofNat 64 (4 * 3) := by simp [g8_2]
  have hv24 : (r8 0#5).truncate 32 = rkWord c.uk 3 := by simp [f8_0]
  obtain ⟨cw24, kb5, hm5, hKI5⟩ := c.putW hk hm4' hKI4 (n := 3) (by omega) (rkWord c.uk 3) rfl
  refine goM hE hrun hC4 (k := 24) (by omega) _ (by decide) (ex_strw 0#5 2#5 (by decide) (by decide) 12#64 (by rw [ea24]; exact cw24)) ?_
  intro m5 em5 hC5
  have hm5' : c.Mem m5 kb5 := by rw [em5, ea24, hv24]; exact hm5
  obtain ⟨hcU25, huU25⟩ := c.rdU' hk hm5' 4 (by omega) c.U 16#64 rfl (by simp)
  have g8_7 : r8 7#5 = c.U := by simp [e7, e8, g6_7]
  have eU25 : r8 7#5 = c.U := g8_7
  refine goR hE hrun hC5 (k := 25) (by omega) _ (by decide) (ex_ldrw 8#5 7#5 (by decide) (by decide) 16#64 (by rw [eU25]; first | exact hcU25 | simpa using hcU25)) ?_
  intro r9 e9
  have hh9 : Hi c.s0 r9 := by rw [e9]; exact Hi_upd hh8 8#5 (by decide) _
  have f9_8 : r9 8#5 = z (m5.read32 (c.U + 16#64)) := by simp [e9, g8_7, huU25]
  refine goR hE hrun hC5 (k := 26) (by omega) _ (by decide) (ex_rev32 8#5 (by decide)) ?_
  intro r10 e10
  have hh10 : Hi c.s0 r10 := by rw [e10]; exact Hi_upd hh9 8#5 (by decide) _
  have f10_8 : r10 8#5 = z (rkWord c.uk 4) := by simp [e10, f9_8, huU25]
  have g10_2 : r10 2#5 = c.K := by simp [e9, e10, g8_2]
  have ea27 : r10 2#5 + 16#64 = c.K + BitVec.ofNat 64 (4 * 4) := by simp [g10_2]
  have hv27 : (r10 8#5).truncate 32 = rkWord c.uk 4 := by simp [f10_8]
  obtain ⟨cw27, kb6, hm6, hKI6⟩ := c.putW hk hm5' hKI5 (n := 4) (by omega) (rkWord c.uk 4) rfl
  refine goM hE hrun hC5 (k := 27) (by omega) _ (by decide) (ex_strw 8#5 2#5 (by decide) (by decide) 16#64 (by rw [ea27]; exact cw27)) ?_
  intro m6 em6 hC6
  have hm6' : c.Mem m6 kb6 := by rw [em6, ea27, hv27]; exact hm6
  obtain ⟨hcU28, huU28⟩ := c.rdU' hk hm6' 5 (by omega) c.U 20#64 rfl (by simp)
  have g10_7 : r10 7#5 = c.U := by simp [e9, e10, g8_7]
  have eU28 : r10 7#5 = c.U := g10_7
  refine goR hE hrun hC6 (k := 28) (by omega) _ (by decide) (ex_ldrw 8#5 7#5 (by decide) (by decide) 20#64 (by rw [eU28]; first | exact hcU28 | simpa using hcU28)) ?_
  intro r11 e11
  have hh11 : Hi c.s0 r11 := by rw [e11]; exact Hi_upd hh10 8#5 (by decide) _
  have f11_8 : r11 8#5 = z (m6.read32 (c.U + 20#64)) := by simp [e11, g10_7, huU28]
  refine goR hE hrun hC6 (k := 29) (by omega) _ (by decide) (ex_rev32 8#5 (by decide)) ?_
  intro r12 e12
  have hh12 : Hi c.s0 r12 := by rw [e12]; exact Hi_upd hh11 8#5 (by decide) _
  have f12_8 : r12 8#5 = z (rkWord c.uk 5) := by simp [e12, f11_8, huU28]
  have g12_2 : r12 2#5 = c.K := by simp [e11, e12, g10_2]
  have ea30 : r12 2#5 + 20#64 = c.K + BitVec.ofNat 64 (4 * 5) := by simp [g12_2]
  have hv30 : (r12 8#5).truncate 32 = rkWord c.uk 5 := by simp [f12_8]
  obtain ⟨cw30, kb7, hm7, hKI7⟩ := c.putW hk hm6' hKI6 (n := 5) (by omega) (rkWord c.uk 5) rfl
  refine goM hE hrun hC6 (k := 30) (by omega) _ (by decide) (ex_strw 8#5 2#5 (by decide) (by decide) 20#64 (by rw [ea30]; exact cw30)) ?_
  intro m7 em7 hC7
  have hm7' : c.Mem m7 kb7 := by rw [em7, ea30, hv30]; exact hm7
  refine goF hE hrun hC7 (k := 31) (by omega) _ (by decide) (ex_cmp32 1#5 (by decide) 0xc0#12 0xc0#32 (by decide)) ?_
  have g12_5 : r12 5#5 = z (rkWord c.uk 0) := by simp [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, f2_5]
  have g12_4 : r12 4#5 = z (rkWord c.uk 1) := by simp [e5, e6, e7, e8, e9, e10, e11, e12, f4_4]
  have g12_6 : r12 6#5 = z (rkWord c.uk 2) := by simp [e7, e8, e9, e10, e11, e12, f6_6]
  have g12_0 : r12 0#5 = z (rkWord c.uk 3) := by simp [e9, e10, e11, e12, f8_0]
  have g12_3 : r12 3#5 = c.K := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h3]
  have g12_7 : r12 7#5 = c.U := by simp [e11, e12, g10_7]
  have g1 : r12 1#5 = r 1#5 := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  have hh : Hi c.s0 r12 := hh12
  refine goBc hE hrun hC7 (k := 32) (by omega) .EQ 0x168#64 122 (by decide) (by decide +kernel) ?_ ?_
  · intro hc
    rw [g1, h1, cond_eq32] at hc
    exact Reach.done ⟨r12, _, m7, kb7, Or.inl ⟨by simpa using hc, rfl, ⟨hC7, hm7', hKI7, g12_5, g12_4, g12_6, g12_0, f12_8, g12_2, g12_3, g12_7, hh⟩, by rw [g1, h1]⟩⟩
  · intro hc
    rw [g1, h1, cond_eq32] at hc
    exact Reach.done ⟨r12, _, m7, kb7, Or.inr ⟨by simpa using hc, rfl, ⟨hC7, hm7', hKI7, g12_5, g12_4, g12_6, g12_0, f12_8, g12_2, g12_3, g12_7, hh⟩, by rw [g1, h1]⟩⟩

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

theorem rk192a (uk : List (BitVec 8)) (h : uk.length = 24) (i a b q : Nat) (h1 : 6 ≤ i) (h2 : i < 52)
    (h3 : i % 6 = 0) (ha : a + 6 = i) (hb : b + 1 = i) (hq : i / 6 = q) :
    rkWord uk i = rkWord uk a ^^^ (sb (rotl8 (rkWord uk b)) ^^^ rcW q) := by
  have hk : KeyLenOk uk.length := Or.inr (Or.inl h)
  have e : uk.length / 4 = 6 := by omega
  have := rkWord_rec uk hk i (by omega) (by omega)
  simp only [e] at this
  rw [this]
  have e3 : i - 6 = a := by omega
  have e4 : i - 1 = b := by omega
  simp [h3, e3, e4, hq]

theorem rk192b (uk : List (BitVec 8)) (h : uk.length = 24) (i a b : Nat) (h1 : 6 ≤ i) (h2 : i < 52)
    (h3 : i % 6 ≠ 0) (ha : a + 6 = i) (hb : b + 1 = i) :
    rkWord uk i = rkWord uk a ^^^ rkWord uk b := by
  have hk : KeyLenOk uk.length := Or.inr (Or.inl h)
  have e : uk.length / 4 = 6 := by omega
  have := rkWord_rec uk hk i (by omega) (by omega)
  simp only [e] at this
  rw [this]
  have e3 : i - 6 = a := by omega
  have e4 : i - 1 = b := by omega
  simp [h3, e3, e4]

theorem rk256a (uk : List (BitVec 8)) (h : uk.length = 32) (i a b q : Nat) (h1 : 8 ≤ i) (h2 : i < 60)
    (h3 : i % 8 = 0) (ha : a + 8 = i) (hb : b + 1 = i) (hq : i / 8 = q) :
    rkWord uk i = rkWord uk a ^^^ (sb (rotl8 (rkWord uk b)) ^^^ rcW q) := by
  have hk : KeyLenOk uk.length := Or.inr (Or.inr h)
  have e : uk.length / 4 = 8 := by omega
  have := rkWord_rec uk hk i (by omega) (by omega)
  simp only [e] at this
  rw [this]
  have e3 : i - 8 = a := by omega
  have e4 : i - 1 = b := by omega
  simp [h3, e3, e4, hq]

theorem rk256b (uk : List (BitVec 8)) (h : uk.length = 32) (i a b : Nat) (h1 : 8 ≤ i) (h2 : i < 60)
    (h3 : i % 8 ≠ 0) (h4 : i % 8 ≠ 4) (ha : a + 8 = i) (hb : b + 1 = i) :
    rkWord uk i = rkWord uk a ^^^ rkWord uk b := by
  have hk : KeyLenOk uk.length := Or.inr (Or.inr h)
  have e : uk.length / 4 = 8 := by omega
  have := rkWord_rec uk hk i (by omega) (by omega)
  simp only [e] at this
  rw [this]
  have e3 : i - 8 = a := by omega
  have e4 : i - 1 = b := by omega
  simp [h3, h4, e3, e4]

theorem rk256c (uk : List (BitVec 8)) (h : uk.length = 32) (i a b : Nat) (h1 : 8 ≤ i) (h2 : i < 60)
    (h4 : i % 8 = 4) (ha : a + 8 = i) (hb : b + 1 = i) :
    rkWord uk i = rkWord uk a ^^^ sb (rkWord uk b) := by
  have hk : KeyLenOk uk.length := Or.inr (Or.inr h)
  have e : uk.length / 4 = 8 := by omega
  have := rkWord_rec uk hk i (by omega) (by omega)
  simp only [e] at this
  rw [this]
  have e3 : i - 8 = a := by omega
  have e4 : i - 1 = b := by omega
  have h3 : ¬ i % 8 = 0 := by omega
  simp [h3, h4, e3, e4]

theorem tsr2 (t kp : BitVec 32) :
    ((te3 (t.extractLsb' 16 8).toNat &&& 0xff0000#32) ||| (te0 (t.extractLsb' 8 8).toNat &&& 0xff00#32)) ^^^
      (((te2 (t.extractLsb' 24 8).toNat &&& 0xff000000#32) ||| (te1 (t.extractLsb' 0 8).toNat &&& 0xff#32)) ^^^ kp) =
    sb t ^^^ kp := by
  rw [← BitVec.xor_assoc]
  congr 1
  simp only [te0, te1, te2, te3, BitVec.ofNat_toNat, BitVec.setWidth_eq, w4_and3, w4_and2, w4_and1,
    w4_and0, w4_or, w4_xor', sb]
  simp

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem top256 (c : Ctx) (hk8 : c.uk.length = 32) (j : Nat) (hj : j < 7)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hKI : KI c (8 * j + 8) kb)
    (h0 : r 0#5 = z (rkWord c.uk (8 * j + 3))) (h3 : r 3#5 = c.K + BitVec.ofNat 64 (32 * j))
    (h4 : r 4#5 = z (rkWord c.uk (8 * j + 1))) (h5 : r 5#5 = z (rkWord c.uk (8 * j)))
    (h6 : r 6#5 = z (rkWord c.uk (8 * j + 2)))
    (h9 : r 9#5 = c.D + BitVec.ofNat 64 0) (h10 : r 10#5 = c.D + BitVec.ofNat 64 (4096 + 4 * j))
    (h11 : r 11#5 = c.D + BitVec.ofNat 64 3072) (h12 : r 12#5 = c.D + BitVec.ofNat 64 2048)
    (h13 : r 13#5 = c.D + BitVec.ofNat 64 1024) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 72 r ps m) (fun s => ∃ r' m' kb',
      s = St c.pl c.s0 97 r' ps m' ∧ c.Mem m' kb' ∧ KI c (8 * j + 12) kb' ∧ (P c.pl c.ex).CodeLoaded m' ∧
      r' 5#5 = z (rkWord c.uk (8 * j + 8)) ∧ r' 4#5 = z (rkWord c.uk (8 * j + 9)) ∧
      r' 6#5 = z (rkWord c.uk (8 * j + 10)) ∧ r' 0#5 = z (rkWord c.uk (8 * j + 11)) ∧
      r' 7#5 = z (rkWord c.uk (8 * j + 7)) ∧
      r' 1#5 = BitVec.zeroExtend 64 ((rkWord c.uk (8 * j + 11)).extractLsb' 0 8) ∧
      r' 10#5 = r 10#5 + 4#64 ∧
      ∀ i, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 → i ≠ 8#5 →
        i ≠ 10#5 → i ≠ 15#5 → i ≠ 16#5 → r' i = r i) := by
  have hrun := c.hrun
  have hE := c.hE
  have hk : KeyLenOk c.uk.length := Or.inr (Or.inr hk8)
  have rr := c.rdR hm j (by omega)
  have ea72 : r 3#5 + 0x1c#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 7)) := by
    rw [h3]; exact addrK c.K (32 * j) 28 _ (by omega)
  obtain ⟨hc72, hv72⟩ := c.rdK hk hm hKI (i := 8 * j + 7) (by omega) (by omega)
  refine goR hE hrun hCL (k := 72) (by omega) _ (by decide) (ex_ldrw 7#5 3#5 (by decide) (by decide) 0x1c#64 (by rw [ea72]; exact hc72)) ?_
  intro r1 e1raw
  have e1 : r1 = upd r 7#5 (z (rkWord c.uk (8 * j + 7))) := by rw [e1raw, ea72, hv72]
  have rc10 : m.canRead (r1 10#5) 4 = true := by simp [e1, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]; exact rr.1
  refine goR hE hrun hCL (k := 73) (by omega) _ (by decide) (ex_ldrw_post 16#5 10#5 (by decide) (by decide) 4#64 rc10) ?_
  intro r2 e2
  refine goR hE hrun hCL (k := 74) (by omega) _ (by decide) (ex_andff 2#5 7#5 (by decide) (by decide)) ?_
  intro r3 e3
  refine goR hE hrun hCL (k := 75) (by omega) _ (by decide) (ex_lsr24 15#5 7#5 (by decide) (by decide)) ?_
  intro r4 e4
  refine goR hE hrun hCL (k := 76) (by omega) _ (by decide) (ex_ubfx16 1#5 7#5 (by decide) (by decide)) ?_
  intro r5 e5
  refine goR hE hrun hCL (k := 77) (by omega) _ (by decide) (ex_ubfx8 8#5 7#5 (by decide) (by decide)) ?_
  intro r6 e6
  obtain ⟨hc78, hv78⟩ := rdTx c hm 2048 (by omega) te0 tab_te0 (r6 12#5) (r6 2#5) ((rkWord c.uk (8 * j + 7)).extractLsb' 0 8)
    (by simp [e1, e2, e3, e4, e5, e6, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z])
  refine goR hE hrun hCL (k := 78) (by omega) _ (by decide) (ex_ldrw_reg 2#5 12#5 2#5 (by decide) (by decide) (by decide) hc78) ?_
  intro r7 e7
  obtain ⟨hc79, hv79⟩ := rdTx c hm 3072 (by omega) te1 tab_te1 (r7 11#5) (r7 15#5) ((rkWord c.uk (8 * j + 7)).extractLsb' 24 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z])
  refine goR hE hrun hCL (k := 79) (by omega) _ (by decide) (ex_ldrw_reg 15#5 11#5 15#5 (by decide) (by decide) (by decide) hc79) ?_
  intro r8 e8
  obtain ⟨hc80, hv80⟩ := rdTx c hm 0 (by omega) te2 tab_te2 (r8 9#5) (r8 1#5) ((rkWord c.uk (8 * j + 7)).extractLsb' 16 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, e8, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z])
  refine goR hE hrun hCL (k := 80) (by omega) _ (by decide) (ex_ldrw_reg 1#5 9#5 1#5 (by decide) (by decide) (by decide) hc80) ?_
  intro r9 e9
  refine goR hE hrun hCL (k := 81) (by omega) _ (by decide) (ex_and32 2#5 2#5 (by decide) (by decide) 0xff000000ff00#64 0xff00#32 (by decide)) ?_
  intro r10 e10
  obtain ⟨hc82, hv82⟩ := rdTx c hm 1024 (by omega) te3 tab_te3 (r10 13#5) (r10 8#5) ((rkWord c.uk (8 * j + 7)).extractLsb' 8 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z])
  refine goR hE hrun hCL (k := 82) (by omega) _ (by decide) (ex_ldrw_reg 8#5 13#5 8#5 (by decide) (by decide) (by decide) hc82) ?_
  intro r11 e11
  refine goR hE hrun hCL (k := 83) (by omega) _ (by decide) (ex_and32 15#5 15#5 (by decide) (by decide) 0xff000000ff#64 0xff#32 (by decide)) ?_
  intro r12 e12
  refine goR hE hrun hCL (k := 84) (by omega) _ (by decide) (ex_orr32 2#5 2#5 15#5 (by decide) (by decide) (by decide)) ?_
  intro r13 e13
  refine goR hE hrun hCL (k := 85) (by omega) _ (by decide) (ex_and32 1#5 1#5 (by decide) (by decide) 0xff000000ff000000#64 0xff000000#32 (by decide)) ?_
  intro r14 e14
  refine goR hE hrun hCL (k := 86) (by omega) _ (by decide) (ex_and32 8#5 8#5 (by decide) (by decide) 0xff000000ff0000#64 0xff0000#32 (by decide)) ?_
  intro r15 e15
  refine goR hE hrun hCL (k := 87) (by omega) _ (by decide) (ex_eor32 2#5 2#5 16#5 (by decide) (by decide) (by decide)) ?_
  intro r16 e16
  refine goR hE hrun hCL (k := 88) (by omega) _ (by decide) (ex_orr32 1#5 1#5 8#5 (by decide) (by decide) (by decide)) ?_
  intro r17 e17
  refine goR hE hrun hCL (k := 89) (by omega) _ (by decide) (ex_eor32 1#5 1#5 2#5 (by decide) (by decide) (by decide)) ?_
  intro r18 e18
  refine goR hE hrun hCL (k := 90) (by omega) _ (by decide) (ex_eor32 5#5 5#5 1#5 (by decide) (by decide) (by decide)) ?_
  intro r19 e19
  refine goR hE hrun hCL (k := 91) (by omega) _ (by decide) (ex_eor32 4#5 4#5 5#5 (by decide) (by decide) (by decide)) ?_
  intro r20 e20
  simp [-BitVec.extractLsb'_toNat, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z] at hv78 hv79 hv80 hv82
  have f0 : r18 1#5 = z (sb (rotl8 (rkWord c.uk (8 * j + 7))) ^^^ rcW (j + 1)) := by
    simp [-BitVec.extractLsb'_toNat, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z, hv78, hv79, hv80, hv82, rr.2, tz]
    have := congrArg z (tsr (rkWord c.uk (8 * j + 7)) (rcW (j + 1)))
    simpa [-BitVec.extractLsb'_toNat] using this
  have a0 := rk256a c.uk hk8 (8 * j + 8) (8 * j) (8 * j + 7) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a1 := rk256b c.uk hk8 (8 * j + 9) (8 * j + 1) (8 * j + 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a2 := rk256b c.uk hk8 (8 * j + 10) (8 * j + 2) (8 * j + 9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a3 := rk256b c.uk hk8 (8 * j + 11) (8 * j + 3) (8 * j + 10) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g5 : r18 5#5 = z (rkWord c.uk (8 * j)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]
  have g4 : r18 4#5 = z (rkWord c.uk (8 * j + 1)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]
  have g6 : r18 6#5 = z (rkWord c.uk (8 * j + 2)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]
  have g0 : r18 0#5 = z (rkWord c.uk (8 * j + 3)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]
  have g3 : r18 3#5 = c.K + BitVec.ofNat 64 (32 * j) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]
  have f5 : r19 5#5 = z (rkWord c.uk (8 * j + 8)) := by simp [e19, g5, f0, tz, a0]
  have g4' : r19 4#5 = z (rkWord c.uk (8 * j + 1)) := by simp [e19, g4]
  have f4 : r20 4#5 = z (rkWord c.uk (8 * j + 9)) := by simp [e20, g4', f5, tz, a1]
  have f5' : r20 5#5 = z (rkWord c.uk (8 * j + 8)) := by simp [e20, f5]
  have g3' : r20 3#5 = c.K + BitVec.ofNat 64 (32 * j) := by simp [e20, e19, g3]
  have ea1 : r20 3#5 + 32#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 8)) := by
    rw [g3']; exact addrK c.K (32 * j) 32 _ (by omega)
  have ea2 : r20 3#5 + 32#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 9)) := by
    rw [g3', addrK c.K (32 * j) 32 (32 * j + 32) (by omega)]; exact addrK c.K (32 * j + 32) 4 _ (by omega)
  obtain ⟨cw1, kb1, hm1, hK1⟩ := c.putW hk hm hKI (n := 8 * j + 8) (by omega) (rkWord c.uk (8 * j + 8)) rfl
  obtain ⟨cw2, kb2, hm2, hK2⟩ := c.putW hk hm1 hK1 (n := 8 * j + 9) (by omega) (rkWord c.uk (8 * j + 9)) rfl
  have cw2' := c.canW hm hKI (8 * j + 9) (by omega)
  refine goM hE hrun hCL (k := 92) (by omega) _ (by decide)
    (ex_stpw 5#5 4#5 3#5 (by decide) (by decide) (by decide) 32#64 (by rw [ea1]; exact cw1) (by rw [ea2]; exact cw2')) ?_
  intro m1 em1 hC1
  have hmeq : m1 = (m.write32 (c.K + BitVec.ofNat 64 (4 * (8 * j + 8))) (rkWord c.uk (8 * j + 8))).write32
      (c.K + BitVec.ofNat 64 (4 * (8 * j + 9))) (rkWord c.uk (8 * j + 9)) := by
    rw [em1, ea2, ea1, f5', f4, tz, tz]
  subst hmeq
  refine goR hE hrun hC1 (k := 93) (by omega) _ (by decide) (ex_eor32 6#5 6#5 4#5 (by decide) (by decide) (by decide)) ?_
  intro r21 e21
  refine goR hE hrun hC1 (k := 94) (by omega) _ (by decide) (ex_eor32 0#5 0#5 6#5 (by decide) (by decide) (by decide)) ?_
  intro r22 e22
  have g6' : r20 6#5 = z (rkWord c.uk (8 * j + 2)) := by simp [e20, e19, g6]
  have g0' : r20 0#5 = z (rkWord c.uk (8 * j + 3)) := by simp [e20, e19, g0]
  have f6 : r21 6#5 = z (rkWord c.uk (8 * j + 10)) := by simp [e21, g6', f4, tz, a2]
  have f4' : r21 4#5 = z (rkWord c.uk (8 * j + 9)) := by simp [e21, f4]
  have g0'' : r21 0#5 = z (rkWord c.uk (8 * j + 3)) := by simp [e21, g0']
  have f0' : r22 0#5 = z (rkWord c.uk (8 * j + 11)) := by simp [e22, g0'', f6, tz, a3]
  have f6' : r22 6#5 = z (rkWord c.uk (8 * j + 10)) := by simp [e22, f6]
  have g3'' : r22 3#5 = c.K + BitVec.ofNat 64 (32 * j) := by simp [e22, e21, g3']
  have f5'' : r22 5#5 = z (rkWord c.uk (8 * j + 8)) := by simp [e22, e21, f5']
  have f4'' : r22 4#5 = z (rkWord c.uk (8 * j + 9)) := by simp [e22, e21, f4]
  have g7' : r22 7#5 = z (rkWord c.uk (8 * j + 7)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z]
  have eb1 : r22 3#5 + 40#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 10)) := by
    rw [g3'']; exact addrK c.K (32 * j) 40 _ (by omega)
  have eb2 : r22 3#5 + 40#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 11)) := by
    rw [g3'', addrK c.K (32 * j) 40 (32 * j + 40) (by omega)]; exact addrK c.K (32 * j + 40) 4 _ (by omega)
  obtain ⟨cw3, kb3, hm3, hK3⟩ := c.putW hk hm2 hK2 (n := 8 * j + 10) (by omega) (rkWord c.uk (8 * j + 10)) rfl
  obtain ⟨cw4, kb4, hm4, hK4⟩ := c.putW hk hm3 hK3 (n := 8 * j + 11) (by omega) (rkWord c.uk (8 * j + 11)) rfl
  have cw3' := c.canW hm2 hK2 (8 * j + 11) (by omega)
  have cw3'' := c.canW hm2 hK2 (8 * j + 10) (by omega)
  refine goM hE hrun hC1 (k := 95) (by omega) _ (by decide)
    (ex_stpw 6#5 0#5 3#5 (by decide) (by decide) (by decide) 40#64 (by rw [eb1]; exact cw3'') (by rw [eb2]; exact cw3')) ?_
  intro m2 em2 hC2
  have hmeq2 : m2 = (((m.write32 (c.K + BitVec.ofNat 64 (4 * (8 * j + 8))) (rkWord c.uk (8 * j + 8))).write32
      (c.K + BitVec.ofNat 64 (4 * (8 * j + 9))) (rkWord c.uk (8 * j + 9))).write32 (c.K + BitVec.ofNat 64 (4 * (8 * j + 10)))
      (rkWord c.uk (8 * j + 10))).write32 (c.K + BitVec.ofNat 64 (4 * (8 * j + 11))) (rkWord c.uk (8 * j + 11)) := by
    rw [em2, eb2, eb1, f6', f0', tz, tz]
  subst hmeq2
  refine goR hE hrun hC2 (k := 96) (by omega) _ (by decide) (ex_andff 1#5 0#5 (by decide) (by decide)) ?_
  intro r23 e23
  refine Reach.done ⟨r23, _, kb4, rfl, hm4, hK4, hC2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [e23, f5'']
  · simp [e23, f4'']
  · simp [e23, f6']
  · simp [e23, f0']
  · simp [e23, g7']
  · rw [e23, upd_same, f0', ext_z _ 0 (by omega)]
  · simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z, e23]
  · intro i i0 i1 i2 i4 i5 i6 i7 i8 i10 i15 i16
    simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, ext_z, e23, i0, i1, i2, i4, i5, i6, i7, i8, i10, i15, i16]

theorem sec256 (c : Ctx) (hk8 : c.uk.length = 32) (j : Nat) (hj : j < 6)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hKI : KI c (8 * j + 12) kb)
    (h0 : r 0#5 = z (rkWord c.uk (8 * j + 11)))
    (h1 : r 1#5 = BitVec.zeroExtend 64 ((rkWord c.uk (8 * j + 11)).extractLsb' 0 8))
    (h3 : r 3#5 = c.K + BitVec.ofNat 64 (32 * j)) (h7 : r 7#5 = z (rkWord c.uk (8 * j + 7)))
    (h9 : r 9#5 = c.D + BitVec.ofNat 64 0) (h11 : r 11#5 = c.D + BitVec.ofNat 64 3072)
    (h12 : r 12#5 = c.D + BitVec.ofNat 64 2048) (h13 : r 13#5 = c.D + BitVec.ofNat 64 1024) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 49 r ps m) (fun s => ∃ r' m' kb',
      s = St c.pl c.s0 72 r' ps m' ∧ c.Mem m' kb' ∧ KI c (8 * (j + 1) + 8) kb' ∧
      (P c.pl c.ex).CodeLoaded m' ∧ r' 3#5 = c.K + BitVec.ofNat 64 (32 * (j + 1)) ∧
      r' 7#5 = z (rkWord c.uk (8 * j + 15)) ∧
      ∀ i, i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 7#5 → i ≠ 8#5 → i ≠ 15#5 → i ≠ 16#5 → r' i = r i) := by
  have hrun := c.hrun
  have hE := c.hE
  have hk : KeyLenOk c.uk.length := Or.inr (Or.inr hk8)
  refine goR hE hrun hCL (k := 49) (by omega) _ (by decide) (ex_lsr24 8#5 0#5 (by decide) (by decide)) ?_
  intro r1 e1
  obtain ⟨hc50, hv50⟩ := rdTx c hm 3072 (by omega) te1 tab_te1 (r1 11#5) (r1 1#5) ((rkWord c.uk (8 * j + 11)).extractLsb' 0 8)
    (by simp [e1, h0, h1, h3, h7, h9, h11, h12, h13, ext_z]) (by simp [e1, h0, h1, h3, h7, h9, h11, h12, h13, ext_z])
  refine goR hE hrun hCL (k := 50) (by omega) _ (by decide) (ex_ldrw_reg 2#5 11#5 1#5 (by decide) (by decide) (by decide) hc50) ?_
  intro r2 e2
  refine goR hE hrun hCL (k := 51) (by omega) _ (by decide) (ex_ubfx16 16#5 0#5 (by decide) (by decide)) ?_
  intro r3 e3
  refine goR hE hrun hCL (k := 52) (by omega) _ (by decide) (ex_ubfx8 15#5 0#5 (by decide) (by decide)) ?_
  intro r4 e4
  refine goR hE hrun hCL (k := 53) (by omega) _ (by decide) (ex_and32 2#5 2#5 (by decide) (by decide) 0xff000000ff#64 0xff#32 (by decide)) ?_
  intro r5 e5
  obtain ⟨hc54, hv54⟩ := rdTx c hm 0 (by omega) te2 tab_te2 (r5 9#5) (r5 8#5) ((rkWord c.uk (8 * j + 11)).extractLsb' 24 8)
    (by simp [e1, e2, e3, e4, e5, h0, h1, h3, h7, h9, h11, h12, h13, ext_z]) (by simp [e1, e2, e3, e4, e5, h0, h1, h3, h7, h9, h11, h12, h13, ext_z])
  refine goR hE hrun hCL (k := 54) (by omega) _ (by decide) (ex_ldrw_reg 8#5 9#5 8#5 (by decide) (by decide) (by decide) hc54) ?_
  intro r6 e6
  obtain ⟨hc55, hv55⟩ := rdTx c hm 1024 (by omega) te3 tab_te3 (r6 13#5) (r6 16#5) ((rkWord c.uk (8 * j + 11)).extractLsb' 16 8)
    (by simp [e1, e2, e3, e4, e5, e6, h0, h1, h3, h7, h9, h11, h12, h13, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, h0, h1, h3, h7, h9, h11, h12, h13, ext_z])
  refine goR hE hrun hCL (k := 55) (by omega) _ (by decide) (ex_ldrw_reg 1#5 13#5 16#5 (by decide) (by decide) (by decide) hc55) ?_
  intro r7 e7
  refine goR hE hrun hCL (k := 56) (by omega) _ (by decide) (ex_and32 8#5 8#5 (by decide) (by decide) 0xff000000ff000000#64 0xff000000#32 (by decide)) ?_
  intro r8 e8
  obtain ⟨hc57, hv57⟩ := rdTx c hm 2048 (by omega) te0 tab_te0 (r8 12#5) (r8 15#5) ((rkWord c.uk (8 * j + 11)).extractLsb' 8 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8, h0, h1, h3, h7, h9, h11, h12, h13, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, e8, h0, h1, h3, h7, h9, h11, h12, h13, ext_z])
  refine goR hE hrun hCL (k := 57) (by omega) _ (by decide) (ex_ldrw_reg 15#5 12#5 15#5 (by decide) (by decide) (by decide) hc57) ?_
  intro r9 e9
  refine goR hE hrun hCL (k := 58) (by omega) _ (by decide) (ex_orr32 8#5 8#5 2#5 (by decide) (by decide) (by decide)) ?_
  intro r10 e10
  refine goR hE hrun hCL (k := 59) (by omega) _ (by decide) (ex_and32 1#5 1#5 (by decide) (by decide) 0xff000000ff0000#64 0xff0000#32 (by decide)) ?_
  intro r11 e11
  have g3_11 : r11 3#5 = c.K + BitVec.ofNat 64 (32 * j) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, h0, h1, h3, h7, h9, h11, h12, h13, ext_z]
  have ea60 : r11 3#5 + 0x10#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 4)) := by
    rw [g3_11]; exact addrK c.K (32 * j) 16 _ (by omega)
  have ea60b : r11 3#5 + 0x10#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 5)) := by
    rw [g3_11, addrK c.K (32 * j) 16 (32 * j + 16) (by omega)]; exact addrK c.K (32 * j + 16) 4 _ (by omega)
  obtain ⟨hc60, hv60⟩ := c.rdK hk hm hKI (i := 8 * j + 4) (by omega) (by omega)
  obtain ⟨hc60b, hv60b⟩ := c.rdK hk hm hKI (i := 8 * j + 5) (by omega) (by omega)
  refine goR hE hrun hCL (k := 60) (by omega) _ (by decide) (ex_ldpw 16#5 2#5 3#5 (by decide) (by decide) (by decide) 0x10#64 (by rw [ea60]; exact hc60) (by rw [ea60b]; exact hc60b)) ?_
  intro r12 e12raw
  have e12 : r12 = upd (upd r11 16#5 (z (rkWord c.uk (8 * j + 4)))) 2#5 (z (rkWord c.uk (8 * j + 5))) := by rw [e12raw, ea60b, ea60, hv60, hv60b]
  refine goR hE hrun hCL (k := 61) (by omega) _ (by decide) (ex_and32 15#5 15#5 (by decide) (by decide) 0xff000000ff00#64 0xff00#32 (by decide)) ?_
  intro r13 e13
  refine goR hE hrun hCL (k := 62) (by omega) _ (by decide) (ex_orr32 1#5 1#5 15#5 (by decide) (by decide) (by decide)) ?_
  intro r14 e14
  have g3_14 : r14 3#5 = c.K + BitVec.ofNat 64 (32 * j) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, h0, h1, h3, h7, h9, h11, h12, h13, ext_z]
  have ea63 : r14 3#5 + 0x18#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 6)) := by
    rw [g3_14]; exact addrK c.K (32 * j) 24 _ (by omega)
  obtain ⟨hc63, hv63⟩ := c.rdK hk hm hKI (i := 8 * j + 6) (by omega) (by omega)
  refine goR hE hrun hCL (k := 63) (by omega) _ (by decide) (ex_ldrw 15#5 3#5 (by decide) (by decide) 0x18#64 (by rw [ea63]; exact hc63)) ?_
  intro r15 e15raw
  have e15 : r15 = upd r14 15#5 (z (rkWord c.uk (8 * j + 6))) := by rw [e15raw, ea63, hv63]
  refine goR hE hrun hCL (k := 64) (by omega) _ (by decide) (ex_eor32 8#5 8#5 16#5 (by decide) (by decide) (by decide)) ?_
  intro r16 e16
  refine goR hE hrun hCL (k := 65) (by omega) _ (by decide) (ex_add_imm 3#5 3#5 (by decide) (by decide) 0x20#12) ?_
  intro r17 e17
  refine goR hE hrun hCL (k := 66) (by omega) _ (by decide) (ex_eor32 1#5 1#5 8#5 (by decide) (by decide) (by decide)) ?_
  intro r18 e18
  refine goR hE hrun hCL (k := 67) (by omega) _ (by decide) (ex_eor32 2#5 1#5 2#5 (by decide) (by decide) (by decide)) ?_
  intro r19 e19
  simp [-BitVec.extractLsb'_toNat, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, h0, h1, h3, h7, h9, h11, h12, h13, ext_z] at hv50 hv54 hv55 hv57
  have a0 : rkWord c.uk (8 * j + 12) = sb (rkWord c.uk (8 * j + 11)) ^^^ (rkWord c.uk (8 * j + 4)) := by
    rw [rk256c c.uk hk8 (8 * j + 12) (8 * j + 4) (8 * j + 11) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact BitVec.xor_comm _ _
  have a1 : rkWord c.uk (8 * j + 13) = rkWord c.uk (8 * j + 12) ^^^ rkWord c.uk (8 * j + 5) := by
    rw [rk256b c.uk hk8 (8 * j + 13) (8 * j + 5) (8 * j + 12) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact BitVec.xor_comm _ _
  have a2 : rkWord c.uk (8 * j + 14) = rkWord c.uk (8 * j + 13) ^^^ rkWord c.uk (8 * j + 6) := by
    rw [rk256b c.uk hk8 (8 * j + 14) (8 * j + 6) (8 * j + 13) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact BitVec.xor_comm _ _
  have a3 : rkWord c.uk (8 * j + 15) = rkWord c.uk (8 * j + 14) ^^^ rkWord c.uk (8 * j + 7) := by
    rw [rk256b c.uk hk8 (8 * j + 15) (8 * j + 7) (8 * j + 14) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact BitVec.xor_comm _ _
  have f1 : r18 1#5 = z (rkWord c.uk (8 * j + 12)) := by
    rw [a0]
    simp [-BitVec.extractLsb'_toNat, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h1, h3, h7, h9, h11, h12, h13, ext_z, hv50, hv54, hv55, hv57, tz]
    have := congrArg z (tsr2 (rkWord c.uk (8 * j + 11)) (rkWord c.uk (8 * j + 4)))
    simpa [-BitVec.extractLsb'_toNat] using this
  have g2 : r18 2#5 = z (rkWord c.uk (8 * j + 5)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h1, h3, h7, h9, h11, h12, h13, ext_z]
  have f2 : r19 2#5 = z (rkWord c.uk (8 * j + 13)) := by simp [e19, f1, g2, tz, a1]
  have f1' : r19 1#5 = z (rkWord c.uk (8 * j + 12)) := by simp [e19, f1]
  have g3n : r17 3#5 = c.K + BitVec.ofNat 64 (32 * (j + 1)) := by
    rw [e17, upd_same, show r16 3#5 = c.K + BitVec.ofNat 64 (32 * j) by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, h0, h1, h3, h7, h9, h11, h12, h13, ext_z],
      show (BitVec.zeroExtend 64 0x20#12 : BitVec 64) = BitVec.ofNat 64 32 from rfl]
    exact addrK c.K (32 * j) 32 _ (by omega)
  have g3n' : r19 3#5 = c.K + BitVec.ofNat 64 (32 * (j + 1)) := by simp [e19, e18, g3n]
  have ea1 : r19 3#5 + 16#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 12)) := by
    rw [g3n']; exact addrK c.K (32 * (j + 1)) 16 _ (by omega)
  have ea2 : r19 3#5 + 16#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 13)) := by
    rw [g3n', addrK c.K (32 * (j + 1)) 16 (32 * (j + 1) + 16) (by omega)]; exact addrK c.K (32 * (j + 1) + 16) 4 _ (by omega)
  obtain ⟨cw1, kb1, hm1, hK1⟩ := c.putW hk hm hKI (n := 8 * j + 12) (by omega) (rkWord c.uk (8 * j + 12)) rfl
  obtain ⟨cw2, kb2, hm2, hK2⟩ := c.putW hk hm1 hK1 (n := 8 * j + 13) (by omega) (rkWord c.uk (8 * j + 13)) rfl
  have cw2' := c.canW hm hKI (8 * j + 13) (by omega)
  refine goM hE hrun hCL (k := 68) (by omega) _ (by decide)
    (ex_stpw 1#5 2#5 3#5 (by decide) (by decide) (by decide) 16#64 (by rw [ea1]; exact cw1) (by rw [ea2]; exact cw2')) ?_
  intro m1 em1 hC1
  have hmeq : m1 = (m.write32 (c.K + BitVec.ofNat 64 (4 * (8 * j + 12))) (rkWord c.uk (8 * j + 12))).write32
      (c.K + BitVec.ofNat 64 (4 * (8 * j + 13))) (rkWord c.uk (8 * j + 13)) := by
    rw [em1, ea2, ea1, f1', f2, tz, tz]
  subst hmeq
  refine goR hE hrun hC1 (k := 69) (by omega) _ (by decide) (ex_eor32 1#5 2#5 15#5 (by decide) (by decide) (by decide)) ?_
  intro r20 e20
  refine goR hE hrun hC1 (k := 70) (by omega) _ (by decide) (ex_eor32 7#5 1#5 7#5 (by decide) (by decide) (by decide)) ?_
  intro r21 e21
  have g15 : r19 15#5 = z (rkWord c.uk (8 * j + 6)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, h0, h1, h3, h7, h9, h11, h12, h13, ext_z]
  have f1n : r20 1#5 = z (rkWord c.uk (8 * j + 14)) := by simp [e20, f2, g15, tz, a2]
  have g7 : r20 7#5 = z (rkWord c.uk (8 * j + 7)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, h0, h1, h3, h7, h9, h11, h12, h13, ext_z, e20]
  have f7 : r21 7#5 = z (rkWord c.uk (8 * j + 15)) := by simp [e21, f1n, g7, tz, a3]
  have g3f : r21 3#5 = c.K + BitVec.ofNat 64 (32 * (j + 1)) := by simp [e21, e20, g3n']
  have f1f : r21 1#5 = z (rkWord c.uk (8 * j + 14)) := by simp [e21, f1n]
  have eb1 : r21 3#5 + 24#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 14)) := by
    rw [g3f]; exact addrK c.K (32 * (j + 1)) 24 _ (by omega)
  have eb2 : r21 3#5 + 24#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (8 * j + 15)) := by
    rw [g3f, addrK c.K (32 * (j + 1)) 24 (32 * (j + 1) + 24) (by omega)]; exact addrK c.K (32 * (j + 1) + 24) 4 _ (by omega)
  obtain ⟨cw3, kb3, hm3, hK3⟩ := c.putW hk hm2 hK2 (n := 8 * j + 14) (by omega) (rkWord c.uk (8 * j + 14)) rfl
  obtain ⟨cw4, kb4, hm4, hK4⟩ := c.putW hk hm3 hK3 (n := 8 * j + 15) (by omega) (rkWord c.uk (8 * j + 15)) rfl
  have cw3' := c.canW hm2 hK2 (8 * j + 15) (by omega)
  have cw3'' := c.canW hm2 hK2 (8 * j + 14) (by omega)
  refine goM hE hrun hC1 (k := 71) (by omega) _ (by decide)
    (ex_stpw 1#5 7#5 3#5 (by decide) (by decide) (by decide) 24#64 (by rw [eb1]; exact cw3'') (by rw [eb2]; exact cw3')) ?_
  intro m2 em2 hC2
  have hmeq2 : m2 = (((m.write32 (c.K + BitVec.ofNat 64 (4 * (8 * j + 12))) (rkWord c.uk (8 * j + 12))).write32
      (c.K + BitVec.ofNat 64 (4 * (8 * j + 13))) (rkWord c.uk (8 * j + 13))).write32 (c.K + BitVec.ofNat 64 (4 * (8 * j + 14)))
      (rkWord c.uk (8 * j + 14))).write32 (c.K + BitVec.ofNat 64 (4 * (8 * j + 15))) (rkWord c.uk (8 * j + 15)) := by
    rw [em2, eb2, eb1, f1f, f7, tz, tz]
  subst hmeq2
  refine Reach.done ⟨r21, _, kb4, rfl, hm4, ?_, hC2, g3f, f7, ?_⟩
  · rw [show 8 * (j + 1) + 8 = 8 * j + 16 by omega]; exact hK4
  · intro i i1 i2 i3 i7 i8 i15 i16
    simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, h0, h1, h3, h7, h9, h11, h12, h13, ext_z, e20, e21, i1, i2, i3, i7, i8, i15, i16]

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

/-- The state at the top (word 72) of round `j` of the 256-bit loop. -/
def Inv256 (c : Ctx) (j : Nat) (r : BitVec 5 → BitVec 64) (m : Memory) (kb : List (BitVec 8)) : Prop :=
  (P c.pl c.ex).CodeLoaded m ∧ c.Mem m kb ∧ KI c (8 * j + 8) kb ∧
  r 0#5 = z (rkWord c.uk (8 * j + 3)) ∧ r 3#5 = c.K + BitVec.ofNat 64 (32 * j) ∧
  r 4#5 = z (rkWord c.uk (8 * j + 1)) ∧ r 5#5 = z (rkWord c.uk (8 * j)) ∧
  r 6#5 = z (rkWord c.uk (8 * j + 2)) ∧ r 9#5 = c.D + BitVec.ofNat 64 0 ∧
  r 10#5 = c.D + BitVec.ofNat 64 (4096 + 4 * j) ∧ r 11#5 = c.D + BitVec.ofNat 64 3072 ∧
  r 12#5 = c.D + BitVec.ofNat 64 2048 ∧ r 13#5 = c.D + BitVec.ofNat 64 1024 ∧
  r 14#5 = c.K + BitVec.ofNat 64 192 ∧ Hi c.s0 r

def Exit256 (c : Ctx) (r : BitVec 5 → BitVec 64) (m : Memory) (kb : List (BitVec 8)) : Prop :=
  (P c.pl c.ex).CodeLoaded m ∧ c.Mem m kb ∧ KI c 60 kb ∧ Hi c.s0 r

theorem iter256 (c : Ctx) (hk8 : c.uk.length = 32) (j : Nat) (hj : j < 7)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hI : Inv256 c j r m kb) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 72 r ps m) (fun s => ∃ r' ps' m' kb',
      (j < 6 ∧ s = St c.pl c.s0 72 r' ps' m' ∧ Inv256 c (j + 1) r' m' kb') ∨
      (j = 6 ∧ s = St c.pl c.s0 99 r' ps' m' ∧ Exit256 c r' m' kb')) := by
  obtain ⟨hCL, hm, hKI, h0, h3, h4, h5, h6, h9, h10, h11, h12, h13, h14, hHi⟩ := hI
  have hrun := c.hrun
  have hE := c.hE
  refine Reach.trans (top256 c hk8 j hj r ps m kb hCL hm hKI h0 h3 h4 h5 h6 h9 h10 h11 h12 h13) ?_
  rintro s ⟨r', m', kb', rfl, hm', hKI', hCL', f5, f4, f6, f0, f7, f1, f10, fr⟩
  have frd : ∀ x : BitVec 5, (x = 3#5 ∨ x = 9#5 ∨ x = 11#5 ∨ x = 12#5 ∨ x = 13#5 ∨ x = 14#5) → r' x = r x := by
    intro x hx
    have hx' : x ≠ 0#5 ∧ x ≠ 1#5 ∧ x ≠ 2#5 ∧ x ≠ 4#5 ∧ x ≠ 5#5 ∧ x ≠ 6#5 ∧ x ≠ 7#5 ∧ x ≠ 8#5 ∧
        x ≠ 10#5 ∧ x ≠ 15#5 ∧ x ≠ 16#5 := by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨a0, a1, a2, a4, a5, a6, a7, a8, a10, a15, a16⟩ := hx'
    exact fr x a0 a1 a2 a4 a5 a6 a7 a8 a10 a15 a16
  have g3 : r' 3#5 = c.K + BitVec.ofNat 64 (32 * j) := by rw [frd 3#5 (by decide), h3]
  have g14 : r' 14#5 = c.K + BitVec.ofNat 64 192 := by rw [frd 14#5 (by decide), h14]
  have g9 : r' 9#5 = c.D + BitVec.ofNat 64 0 := by rw [frd 9#5 (by decide), h9]
  have g11 : r' 11#5 = c.D + BitVec.ofNat 64 3072 := by rw [frd 11#5 (by decide), h11]
  have g12 : r' 12#5 = c.D + BitVec.ofNat 64 2048 := by rw [frd 12#5 (by decide), h12]
  have g13 : r' 13#5 = c.D + BitVec.ofNat 64 1024 := by rw [frd 13#5 (by decide), h13]
  have hHi' : Hi c.s0 r' := by
    intro i hi
    rw [fr i (lt17 i hi 0#5 (by decide)) (lt17 i hi 1#5 (by decide)) (lt17 i hi 2#5 (by decide))
      (lt17 i hi 4#5 (by decide)) (lt17 i hi 5#5 (by decide)) (lt17 i hi 6#5 (by decide))
      (lt17 i hi 7#5 (by decide)) (lt17 i hi 8#5 (by decide)) (lt17 i hi 10#5 (by decide))
      (lt17 i hi 15#5 (by decide)) (lt17 i hi 16#5 (by decide))]
    exact hHi i hi
  refine goF hE hrun hCL' (k := 97) (by omega) _ (by decide) (ex_cmp_reg 14#5 3#5 (by decide) (by decide)) ?_
  refine goBc hE hrun hCL' (k := 98) (by omega) .NE 0xffffffffffffff3c#64 49 (by decide) (by decide +kernel) ?_ ?_
  · intro hc
    rw [cond_ne64] at hc
    have hne : j ≠ 6 := by
      intro e; subst e; rw [g3, g14] at hc; simp at hc
    refine Reach.trans (sec256 c hk8 j (by omega) r' _ m' kb' hCL' hm' hKI' f0
      (by rw [f1]) g3 f7 g9 g11 g12 g13) ?_
    rintro s ⟨r'', m'', kb'', rfl, hm'', hKI'', hCL'', g3'', f7'', fr''⟩
    have hHi'' : Hi c.s0 r'' := by
      intro i hi
      rw [fr'' i (lt17 i hi 1#5 (by decide)) (lt17 i hi 2#5 (by decide)) (lt17 i hi 3#5 (by decide))
        (lt17 i hi 7#5 (by decide)) (lt17 i hi 8#5 (by decide)) (lt17 i hi 15#5 (by decide))
        (lt17 i hi 16#5 (by decide))]
      exact hHi' i hi
    have q : ∀ x : BitVec 5, (x = 0#5 ∨ x = 4#5 ∨ x = 5#5 ∨ x = 6#5 ∨ x = 9#5 ∨ x = 10#5 ∨ x = 11#5 ∨
        x = 12#5 ∨ x = 13#5 ∨ x = 14#5) → r'' x = r' x := by
      intro x hx
      have hx' : x ≠ 1#5 ∧ x ≠ 2#5 ∧ x ≠ 3#5 ∧ x ≠ 7#5 ∧ x ≠ 8#5 ∧ x ≠ 15#5 ∧ x ≠ 16#5 := by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨a1, a2, a3, a7, a8, a15, a16⟩ := hx'
      exact fr'' x a1 a2 a3 a7 a8 a15 a16
    have i1 : 8 * (j + 1) + 3 = 8 * j + 11 := by omega
    have i2 : 8 * (j + 1) + 1 = 8 * j + 9 := by omega
    have i3 : 8 * (j + 1) = 8 * j + 8 := by omega
    have i4 : 8 * (j + 1) + 2 = 8 * j + 10 := by omega
    have i5 : 4096 + 4 * (j + 1) = 4096 + 4 * j + 4 := by omega
    refine Reach.done ⟨r'', _, m'', kb'', Or.inl ⟨by omega, rfl, hCL'', hm'', hKI'', ?_, g3'', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hHi''⟩⟩
    · rw [i1, q 0#5 (by decide)]; exact f0
    · rw [i2, q 4#5 (by decide)]; exact f4
    · rw [i3, q 5#5 (by decide)]; exact f5
    · rw [i4, q 6#5 (by decide)]; exact f6
    · rw [q 9#5 (by decide)]; exact g9
    · rw [q 10#5 (by decide), f10, h10, i5]
      exact addrK c.D (4096 + 4 * j) 4 _ (by omega)
    · rw [q 11#5 (by decide)]; exact g11
    · rw [q 12#5 (by decide)]; exact g12
    · rw [q 13#5 (by decide)]; exact g13
    · rw [q 14#5 (by decide)]; exact g14
  · intro hc
    rw [cond_ne64] at hc
    have hj6 : j = 6 := by
      have hh : r' 14#5 = r' 3#5 := by simpa using hc
      rw [g3, g14] at hh
      have := offEq c.K 192 (32 * j) (by omega) (by omega) hh
      omega
    subst hj6
    exact Reach.done ⟨r', _, m', kb', Or.inr ⟨rfl, rfl, hCL', hm', hKI', hHi'⟩⟩

theorem loop256 (c : Ctx) (hk8 : c.uk.length = 32) (n : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (kb : List (BitVec 8)), j + n = 6 → Inv256 c j r m kb →
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 72 r ps m) (fun s => ∃ r' ps' m' kb',
      s = St c.pl c.s0 99 r' ps' m' ∧ Exit256 c r' m' kb') := by
  induction n with
  | zero =>
    intro j r ps m kb hj hI
    refine Reach.trans (iter256 c hk8 j (by omega) r ps m kb hI) ?_
    rintro s ⟨r', ps', m', kb', h | h⟩
    · omega
    · obtain ⟨_, rfl, hx⟩ := h
      exact Reach.done ⟨r', ps', m', kb', rfl, hx⟩
  | succ n ih =>
    intro j r ps m kb hj hI
    refine Reach.trans (iter256 c hk8 j (by omega) r ps m kb hI) ?_
    rintro s ⟨r', ps', m', kb', h | h⟩
    · obtain ⟨_, rfl, hx⟩ := h
      exact ih (j + 1) r' ps' m' kb' (by omega) hx
    · omega

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem setup256 (c : Ctx) (hk8 : c.uk.length = 32) (hD : c.D = c.pl.ρ asym)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hKI : KI c 6 kb)
    (h0 : r 0#5 = z (rkWord c.uk 3)) (h2 : r 2#5 = c.K) (h3 : r 3#5 = c.K)
    (h4 : r 4#5 = z (rkWord c.uk 1)) (h5 : r 5#5 = z (rkWord c.uk 0))
    (h6 : r 6#5 = z (rkWord c.uk 2)) (h7 : r 7#5 = c.U) (hHi : Hi c.s0 r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 33 r ps m) (fun s => ∃ r' ps' m' kb',
      s = St c.pl c.s0 72 r' ps' m' ∧ Inv256 c 0 r' m' kb') := by
  have hrun := c.hrun
  have hE := c.hE
  have hk : KeyLenOk c.uk.length := Or.inr (Or.inr hk8)
  obtain ⟨hcU33, huU33⟩ := c.rdU' hk hm 6 (by omega) c.U 24#64 rfl (by simp)
  have eU33 : r 7#5 = c.U := h7
  refine goR hE hrun hCL (k := 33) (by omega) _ (by decide) (ex_ldrw 1#5 7#5 (by decide) (by decide) 24#64 (by rw [eU33]; first | exact hcU33 | simpa using hcU33)) ?_
  intro r1 e1
  have hh1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 1#5 (by decide) _
  have f1_1 : r1 1#5 = z (m.read32 (c.U + 24#64)) := by simp [e1, h7, huU33]
  obtain ⟨rr34, hrr34, hkd34, hs34, ha34⟩ := reloc_site (F + 4 * 34) .adrpHi21 asym 4352 (by decide +kernel)
  refine goAdrp hE hrun hCL (k := 34) (by omega) hrr34 hkd34 (by decide +kernel) (wordAt_wd 34 (by omega)) (by decide +kernel) (d := 10#5) (by decide +kernel) (by decide) ?_
  intro r2 e2
  have hh2 : Hi c.s0 r2 := by rw [e2]; exact Hi_upd hh1 10#5 (by decide) _
  have tg34 := tgt4352 c.pl rr34 hs34 ha34
  have f2_10 : r2 10#5 = pageOf (T.target c.pl rr34) := by simp [e2, ]
  obtain ⟨rr35, hrr35, hkd35, hs35, ha35⟩ := reloc_site (F + 4 * 35) .adrpHi21 asym 0 (by decide +kernel)
  refine goAdrp hE hrun hCL (k := 35) (by omega) hrr35 hkd35 (by decide +kernel) (wordAt_wd 35 (by omega)) (by decide +kernel) (d := 9#5) (by decide +kernel) (by decide) ?_
  intro r3 e3
  have hh3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hh2 9#5 (by decide) _
  have tg35 := tgt0 c.pl rr35 hs35 ha35
  have f3_9 : r3 9#5 = pageOf (T.target c.pl rr35) := by simp [e3, ]
  obtain ⟨rr36, hrr36, hkd36, hs36, ha36⟩ := reloc_site (F + 4 * 36) .addLo12 asym 4352 (by decide +kernel)
  refine goAddlo hE hrun hCL (k := 36) (by omega) hrr36 hkd36 (by decide +kernel) (wordAt_wd 36 (by omega)) (by decide +kernel) (d := 10#5) (n := 10#5) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  intro r4 e4
  have hh4 : Hi c.s0 r4 := by rw [e4]; exact Hi_upd hh3 10#5 (by decide) _
  have tg36 := tgt4352 c.pl rr36 hs36 ha36
  have g3_10 : r3 10#5 = pageOf (T.target c.pl rr34) := by simp [e3, f2_10]
  have f4_10 : r4 10#5 = c.D + BitVec.ofNat 64 4352 := by simp [e4, g3_10, tg34, tg36, hD, page_add_lo]
  refine goR hE hrun hCL (k := 37) (by omega) _ (by decide) (ex_rev32 1#5 (by decide)) ?_
  intro r5 e5
  have hh5 : Hi c.s0 r5 := by rw [e5]; exact Hi_upd hh4 1#5 (by decide) _
  have g4_1 : r4 1#5 = z (m.read32 (c.U + 24#64)) := by simp [e2, e3, e4, f1_1]
  have f5_1 : r5 1#5 = z (rkWord c.uk 6) := by simp [e5, g4_1, huU33]
  have g5_2 : r5 2#5 = c.K := by simp [e1, e2, e3, e4, e5, h2]
  have ea38 : r5 2#5 + 24#64 = c.K + BitVec.ofNat 64 (4 * 6) := by simp [g5_2]
  have hv38 : (r5 1#5).truncate 32 = rkWord c.uk 6 := by simp [f5_1]
  obtain ⟨cw38, kb1, hm1, hKI1⟩ := c.putW hk hm hKI (n := 6) (by omega) (rkWord c.uk 6) rfl
  refine goM hE hrun hCL (k := 38) (by omega) _ (by decide) (ex_strw 1#5 2#5 (by decide) (by decide) 24#64 (by rw [ea38]; exact cw38)) ?_
  intro m1 em1 hC1
  have hm1' : c.Mem m1 kb1 := by rw [em1, ea38, hv38]; exact hm1
  obtain ⟨rr39, hrr39, hkd39, hs39, ha39⟩ := reloc_site (F + 4 * 39) .addLo12 asym 0 (by decide +kernel)
  refine goAddlo hE hrun hC1 (k := 39) (by omega) hrr39 hkd39 (by decide +kernel) (wordAt_wd 39 (by omega)) (by decide +kernel) (d := 9#5) (n := 9#5) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  intro r6 e6
  have hh6 : Hi c.s0 r6 := by rw [e6]; exact Hi_upd hh5 9#5 (by decide) _
  have tg39 := tgt0 c.pl rr39 hs39 ha39
  have g5_9 : r5 9#5 = pageOf (T.target c.pl rr35) := by simp [e4, e5, f3_9]
  have f6_9 : r6 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e6, g5_9, tg35, tg39, hD, page_add_lo]
  refine goR hE hrun hC1 (k := 40) (by omega) _ (by decide) (ex_add_imm 14#5 2#5 (by decide) (by decide) 0xc0#12) ?_
  intro r7 e7
  have hh7 : Hi c.s0 r7 := by rw [e7]; exact Hi_upd hh6 14#5 (by decide) _
  have g6_2 : r6 2#5 = c.K := by simp [e6, g5_2]
  have f7_14 : r7 14#5 = c.K + BitVec.ofNat 64 192 := by simp [e7, g6_2]
  obtain ⟨hcU41, huU41⟩ := c.rdU' hk hm1' 7 (by omega) c.U 28#64 rfl (by simp)
  have g7_7 : r7 7#5 = c.U := by simp [e1, e2, e3, e4, e5, e6, e7, h7]
  have eU41 : r7 7#5 = c.U := g7_7
  refine goR hE hrun hC1 (k := 41) (by omega) _ (by decide) (ex_ldrw 1#5 7#5 (by decide) (by decide) 28#64 (by rw [eU41]; first | exact hcU41 | simpa using hcU41)) ?_
  intro r8 e8
  have hh8 : Hi c.s0 r8 := by rw [e8]; exact Hi_upd hh7 1#5 (by decide) _
  have f8_1 : r8 1#5 = z (m1.read32 (c.U + 28#64)) := by simp [e8, g7_7, huU41]
  refine goR hE hrun hC1 (k := 42) (by omega) _ (by decide) (ex_sub_imm 10#5 10#5 (by decide) (by decide) 0x100#12) ?_
  intro r9 e9
  have hh9 : Hi c.s0 r9 := by rw [e9]; exact Hi_upd hh8 10#5 (by decide) _
  have g8_10 : r8 10#5 = c.D + BitVec.ofNat 64 4352 := by simp [e5, e6, e7, e8, f4_10]
  have f9_10 : r9 10#5 = c.D + BitVec.ofNat 64 4096 := by simp [e9, g8_10] <;> bv_omega
  refine goR hE hrun hC1 (k := 43) (by omega) _ (by decide) (ex_add_imm 13#5 9#5 (by decide) (by decide) 0x400#12) ?_
  intro r10 e10
  have hh10 : Hi c.s0 r10 := by rw [e10]; exact Hi_upd hh9 13#5 (by decide) _
  have g9_9 : r9 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e7, e8, e9, f6_9]
  have f10_13 : r10 13#5 = c.D + BitVec.ofNat 64 1024 := by simp [e10, g9_9]
  refine goR hE hrun hC1 (k := 44) (by omega) _ (by decide) (ex_add_imm 12#5 9#5 (by decide) (by decide) 0x800#12) ?_
  intro r11 e11
  have hh11 : Hi c.s0 r11 := by rw [e11]; exact Hi_upd hh10 12#5 (by decide) _
  have g10_9 : r10 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e10, g9_9]
  have f11_12 : r11 12#5 = c.D + BitVec.ofNat 64 2048 := by simp [e11, g10_9]
  refine goR hE hrun hC1 (k := 45) (by omega) _ (by decide) (ex_rev32 1#5 (by decide)) ?_
  intro r12 e12
  have hh12 : Hi c.s0 r12 := by rw [e12]; exact Hi_upd hh11 1#5 (by decide) _
  have g11_1 : r11 1#5 = z (m1.read32 (c.U + 28#64)) := by simp [e9, e10, e11, f8_1]
  have f12_1 : r12 1#5 = z (rkWord c.uk 7) := by simp [e12, g11_1, huU41]
  refine goR hE hrun hC1 (k := 46) (by omega) _ (by decide) (ex_add_imm 11#5 9#5 (by decide) (by decide) 0xc00#12) ?_
  intro r13 e13
  have hh13 : Hi c.s0 r13 := by rw [e13]; exact Hi_upd hh12 11#5 (by decide) _
  have g12_9 : r12 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e11, e12, g10_9]
  have f13_11 : r13 11#5 = c.D + BitVec.ofNat 64 3072 := by simp [e13, g12_9]
  have g13_2 : r13 2#5 = c.K := by simp [e7, e8, e9, e10, e11, e12, e13, g6_2]
  have g13_1 : r13 1#5 = z (rkWord c.uk 7) := by simp [e13, f12_1]
  have ea47 : r13 2#5 + 28#64 = c.K + BitVec.ofNat 64 (4 * 7) := by simp [g13_2]
  have hv47 : (r13 1#5).truncate 32 = rkWord c.uk 7 := by simp [g13_1]
  obtain ⟨cw47, kb2, hm2, hKI2⟩ := c.putW hk hm1' hKI1 (n := 7) (by omega) (rkWord c.uk 7) rfl
  refine goM hE hrun hC1 (k := 47) (by omega) _ (by decide) (ex_strw 1#5 2#5 (by decide) (by decide) 28#64 (by rw [ea47]; exact cw47)) ?_
  intro m2 em2 hC2
  have hm2' : c.Mem m2 kb2 := by rw [em2, ea47, hv47]; exact hm2
  refine goB hE hrun hC2 (k := 48) (by omega) 0x60#64 72 (by decide) (by decide +kernel) ?_
  refine Reach.done ⟨r13, _, m2, kb2, rfl, hC2, hm2', hKI2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  have g13_0 : r13 0#5 = z (rkWord c.uk 3) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, h0]
  · simpa using g13_0
  have g13_3 : r13 3#5 = c.K := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, h3]
  · simpa using g13_3
  have g13_4 : r13 4#5 = z (rkWord c.uk 1) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, h4]
  · simpa using g13_4
  have g13_5 : r13 5#5 = z (rkWord c.uk 0) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, h5]
  · simpa using g13_5
  have g13_6 : r13 6#5 = z (rkWord c.uk 2) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, h6]
  · simpa using g13_6
  have g13_9 : r13 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e13, g12_9]
  · simpa using g13_9
  have g13_10 : r13 10#5 = c.D + BitVec.ofNat 64 4096 := by simp [e10, e11, e12, e13, f9_10]
  · simpa using g13_10
  · simpa using f13_11
  have g13_12 : r13 12#5 = c.D + BitVec.ofNat 64 2048 := by simp [e12, e13, f11_12]
  · simpa using g13_12
  have g13_13 : r13 13#5 = c.D + BitVec.ofNat 64 1024 := by simp [e11, e12, e13, f10_13]
  · simpa using g13_13
  have g13_14 : r13 14#5 = c.K + BitVec.ofNat 64 192 := by simp [e8, e9, e10, e11, e12, e13, f7_14]
  · simpa using g13_14
  · exact hh13

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem body192 (c : Ctx) (hk6 : c.uk.length = 24) (j : Nat) (hj : j < 8)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hKI : KI c (6 * j + 6) kb)
    (h0 : r 0#5 = z (rkWord c.uk (6 * j + 3))) (h3 : r 3#5 = c.K + BitVec.ofNat 64 (24 * j))
    (h4 : r 4#5 = z (rkWord c.uk (6 * j + 1))) (h5 : r 5#5 = z (rkWord c.uk (6 * j)))
    (h6 : r 6#5 = z (rkWord c.uk (6 * j + 2)))
    (h9 : r 9#5 = c.D + BitVec.ofNat 64 0) (h12 : r 12#5 = c.D + BitVec.ofNat 64 (4096 + 4 * j))
    (h14 : r 14#5 = c.D + BitVec.ofNat 64 3072) (h15 : r 15#5 = c.D + BitVec.ofNat 64 2048)
    (h16 : r 16#5 = c.D + BitVec.ofNat 64 1024) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 137 r ps m) (fun s => ∃ r' m' kb',
      s = St c.pl c.s0 161 r' ps m' ∧ c.Mem m' kb' ∧ KI c (6 * j + 10) kb' ∧ (P c.pl c.ex).CodeLoaded m' ∧
      r' 5#5 = z (rkWord c.uk (6 * j + 6)) ∧ r' 4#5 = z (rkWord c.uk (6 * j + 7)) ∧
      r' 6#5 = z (rkWord c.uk (6 * j + 8)) ∧ r' 0#5 = z (rkWord c.uk (6 * j + 9)) ∧
      r' 8#5 = z (rkWord c.uk (6 * j + 5)) ∧ r' 12#5 = r 12#5 + 4#64 ∧
      ∀ i, i ≠ 0#5 → i ≠ 1#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 → i ≠ 8#5 → i ≠ 10#5 →
        i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → r' i = r i) := by
  have hrun := c.hrun
  have hE := c.hE
  have hk : KeyLenOk c.uk.length := Or.inr (Or.inl hk6)
  have rr := c.rdR hm j (by omega)
  have ea137 : r 3#5 + 0x14#64 = c.K + BitVec.ofNat 64 (4 * (6 * j + 5)) := by
    rw [h3]; exact addrK c.K (24 * j) 20 _ (by omega)
  obtain ⟨hc137, hv137⟩ := c.rdK hk hm hKI (i := 6 * j + 5) (by omega) (by omega)
  refine goR hE hrun hCL (k := 137) (by omega) _ (by decide) (ex_ldrw 8#5 3#5 (by decide) (by decide) 0x14#64 (by rw [ea137]; exact hc137)) ?_
  intro r1 e1raw
  have e1 : r1 = upd r 8#5 (z (rkWord c.uk (6 * j + 5))) := by rw [e1raw, ea137, hv137]
  have rc12 : m.canRead (r1 12#5) 4 = true := by simp [e1, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]; exact rr.1
  refine goR hE hrun hCL (k := 138) (by omega) _ (by decide) (ex_ldrw_post 13#5 12#5 (by decide) (by decide) 4#64 rc12) ?_
  intro r2 e2
  refine goR hE hrun hCL (k := 139) (by omega) _ (by decide) (ex_andff 7#5 8#5 (by decide) (by decide)) ?_
  intro r3 e3
  refine goR hE hrun hCL (k := 140) (by omega) _ (by decide) (ex_lsr24 11#5 8#5 (by decide) (by decide)) ?_
  intro r4 e4
  refine goR hE hrun hCL (k := 141) (by omega) _ (by decide) (ex_ubfx16 1#5 8#5 (by decide) (by decide)) ?_
  intro r5 e5
  refine goR hE hrun hCL (k := 142) (by omega) _ (by decide) (ex_ubfx8 10#5 8#5 (by decide) (by decide)) ?_
  intro r6 e6
  obtain ⟨hc143, hv143⟩ := rdTx c hm 2048 (by omega) te0 tab_te0 (r6 15#5) (r6 7#5) ((rkWord c.uk (6 * j + 5)).extractLsb' 0 8)
    (by simp [e1, e2, e3, e4, e5, e6, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z])
  refine goR hE hrun hCL (k := 143) (by omega) _ (by decide) (ex_ldrw_reg 7#5 15#5 7#5 (by decide) (by decide) (by decide) hc143) ?_
  intro r7 e7
  obtain ⟨hc144, hv144⟩ := rdTx c hm 3072 (by omega) te1 tab_te1 (r7 14#5) (r7 11#5) ((rkWord c.uk (6 * j + 5)).extractLsb' 24 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z])
  refine goR hE hrun hCL (k := 144) (by omega) _ (by decide) (ex_ldrw_reg 11#5 14#5 11#5 (by decide) (by decide) (by decide) hc144) ?_
  intro r8 e8
  obtain ⟨hc145, hv145⟩ := rdTx c hm 0 (by omega) te2 tab_te2 (r8 9#5) (r8 1#5) ((rkWord c.uk (6 * j + 5)).extractLsb' 16 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, e8, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z])
  refine goR hE hrun hCL (k := 145) (by omega) _ (by decide) (ex_ldrw_reg 1#5 9#5 1#5 (by decide) (by decide) (by decide) hc145) ?_
  intro r9 e9
  refine goR hE hrun hCL (k := 146) (by omega) _ (by decide) (ex_and32 7#5 7#5 (by decide) (by decide) 0xff000000ff00#64 0xff00#32 (by decide)) ?_
  intro r10 e10
  obtain ⟨hc147, hv147⟩ := rdTx c hm 1024 (by omega) te3 tab_te3 (r10 16#5) (r10 10#5) ((rkWord c.uk (6 * j + 5)).extractLsb' 8 8)
    (by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]) (by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z])
  refine goR hE hrun hCL (k := 147) (by omega) _ (by decide) (ex_ldrw_reg 10#5 16#5 10#5 (by decide) (by decide) (by decide) hc147) ?_
  intro r11 e11
  refine goR hE hrun hCL (k := 148) (by omega) _ (by decide) (ex_and32 11#5 11#5 (by decide) (by decide) 0xff000000ff#64 0xff#32 (by decide)) ?_
  intro r12 e12
  refine goR hE hrun hCL (k := 149) (by omega) _ (by decide) (ex_orr32 7#5 7#5 11#5 (by decide) (by decide) (by decide)) ?_
  intro r13 e13
  refine goR hE hrun hCL (k := 150) (by omega) _ (by decide) (ex_and32 1#5 1#5 (by decide) (by decide) 0xff000000ff000000#64 0xff000000#32 (by decide)) ?_
  intro r14 e14
  refine goR hE hrun hCL (k := 151) (by omega) _ (by decide) (ex_and32 10#5 10#5 (by decide) (by decide) 0xff000000ff0000#64 0xff0000#32 (by decide)) ?_
  intro r15 e15
  refine goR hE hrun hCL (k := 152) (by omega) _ (by decide) (ex_eor32 7#5 7#5 13#5 (by decide) (by decide) (by decide)) ?_
  intro r16 e16
  refine goR hE hrun hCL (k := 153) (by omega) _ (by decide) (ex_orr32 1#5 1#5 10#5 (by decide) (by decide) (by decide)) ?_
  intro r17 e17
  refine goR hE hrun hCL (k := 154) (by omega) _ (by decide) (ex_eor32 1#5 1#5 7#5 (by decide) (by decide) (by decide)) ?_
  intro r18 e18
  refine goR hE hrun hCL (k := 155) (by omega) _ (by decide) (ex_eor32 5#5 5#5 1#5 (by decide) (by decide) (by decide)) ?_
  intro r19 e19
  refine goR hE hrun hCL (k := 156) (by omega) _ (by decide) (ex_eor32 4#5 4#5 5#5 (by decide) (by decide) (by decide)) ?_
  intro r20 e20
  simp [-BitVec.extractLsb'_toNat, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z] at hv143 hv144 hv145 hv147
  have f0 : r18 1#5 = z (sb (rotl8 (rkWord c.uk (6 * j + 5))) ^^^ rcW (j + 1)) := by
    simp [-BitVec.extractLsb'_toNat, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z, hv143, hv144, hv145, hv147, rr.2, tz]
    have := congrArg z (tsr (rkWord c.uk (6 * j + 5)) (rcW (j + 1)))
    simpa [-BitVec.extractLsb'_toNat] using this
  have a0 := rk192a c.uk hk6 (6 * j + 6) (6 * j) (6 * j + 5) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a1 := rk192b c.uk hk6 (6 * j + 7) (6 * j + 1) (6 * j + 6) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a2 := rk192b c.uk hk6 (6 * j + 8) (6 * j + 2) (6 * j + 7) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a3 := rk192b c.uk hk6 (6 * j + 9) (6 * j + 3) (6 * j + 8) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g5 : r18 5#5 = z (rkWord c.uk (6 * j)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]
  have g4 : r18 4#5 = z (rkWord c.uk (6 * j + 1)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]
  have g6 : r18 6#5 = z (rkWord c.uk (6 * j + 2)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]
  have g0 : r18 0#5 = z (rkWord c.uk (6 * j + 3)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]
  have g8 : r18 8#5 = z (rkWord c.uk (6 * j + 5)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]
  have g3 : r18 3#5 = c.K + BitVec.ofNat 64 (24 * j) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]
  have f5 : r19 5#5 = z (rkWord c.uk (6 * j + 6)) := by simp [e19, g5, f0, tz, a0]
  have g4' : r19 4#5 = z (rkWord c.uk (6 * j + 1)) := by simp [e19, g4]
  have f4 : r20 4#5 = z (rkWord c.uk (6 * j + 7)) := by simp [e20, g4', f5, tz, a1]
  have f5' : r20 5#5 = z (rkWord c.uk (6 * j + 6)) := by simp [e20, f5]
  have g3' : r20 3#5 = c.K + BitVec.ofNat 64 (24 * j) := by simp [e20, e19, g3]
  have ea1 : r20 3#5 + 24#64 = c.K + BitVec.ofNat 64 (4 * (6 * j + 6)) := by
    rw [g3']; exact addrK c.K (24 * j) 24 _ (by omega)
  have ea2 : r20 3#5 + 24#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (6 * j + 7)) := by
    rw [g3', addrK c.K (24 * j) 24 (24 * j + 24) (by omega)]; exact addrK c.K (24 * j + 24) 4 _ (by omega)
  obtain ⟨cw1, kb1, hm1, hK1⟩ := c.putW hk hm hKI (n := 6 * j + 6) (by omega) (rkWord c.uk (6 * j + 6)) rfl
  obtain ⟨cw2, kb2, hm2, hK2⟩ := c.putW hk hm1 hK1 (n := 6 * j + 7) (by omega) (rkWord c.uk (6 * j + 7)) rfl
  have cw2' := c.canW hm hKI (6 * j + 7) (by omega)
  refine goM hE hrun hCL (k := 157) (by omega) _ (by decide)
    (ex_stpw 5#5 4#5 3#5 (by decide) (by decide) (by decide) 24#64 (by rw [ea1]; exact cw1) (by rw [ea2]; exact cw2')) ?_
  intro m1 em1 hC1
  have hmeq : m1 = (m.write32 (c.K + BitVec.ofNat 64 (4 * (6 * j + 6))) (rkWord c.uk (6 * j + 6))).write32
      (c.K + BitVec.ofNat 64 (4 * (6 * j + 7))) (rkWord c.uk (6 * j + 7)) := by
    rw [em1, ea2, ea1, f5', f4, tz, tz]
  subst hmeq
  refine goR hE hrun hC1 (k := 158) (by omega) _ (by decide) (ex_eor32 6#5 6#5 4#5 (by decide) (by decide) (by decide)) ?_
  intro r21 e21
  refine goR hE hrun hC1 (k := 159) (by omega) _ (by decide) (ex_eor32 0#5 0#5 6#5 (by decide) (by decide) (by decide)) ?_
  intro r22 e22
  have g6' : r20 6#5 = z (rkWord c.uk (6 * j + 2)) := by simp [e20, e19, g6]
  have g0' : r20 0#5 = z (rkWord c.uk (6 * j + 3)) := by simp [e20, e19, g0]
  have f6 : r21 6#5 = z (rkWord c.uk (6 * j + 8)) := by simp [e21, g6', f4, tz, a2]
  have f4' : r21 4#5 = z (rkWord c.uk (6 * j + 7)) := by simp [e21, f4]
  have g0'' : r21 0#5 = z (rkWord c.uk (6 * j + 3)) := by simp [e21, g0']
  have f0' : r22 0#5 = z (rkWord c.uk (6 * j + 9)) := by simp [e22, g0'', f6, tz, a3]
  have f6' : r22 6#5 = z (rkWord c.uk (6 * j + 8)) := by simp [e22, f6]
  have g3'' : r22 3#5 = c.K + BitVec.ofNat 64 (24 * j) := by simp [e22, e21, g3']
  have f5'' : r22 5#5 = z (rkWord c.uk (6 * j + 6)) := by simp [e22, e21, f5']
  have f4'' : r22 4#5 = z (rkWord c.uk (6 * j + 7)) := by simp [e22, e21, f4]
  have g8' : r22 8#5 = z (rkWord c.uk (6 * j + 5)) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]
  have eb1 : r22 3#5 + 32#64 = c.K + BitVec.ofNat 64 (4 * (6 * j + 8)) := by
    rw [g3'']; exact addrK c.K (24 * j) 32 _ (by omega)
  have eb2 : r22 3#5 + 32#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (6 * j + 9)) := by
    rw [g3'', addrK c.K (24 * j) 32 (24 * j + 32) (by omega)]; exact addrK c.K (24 * j + 32) 4 _ (by omega)
  obtain ⟨cw3, kb3, hm3, hK3⟩ := c.putW hk hm2 hK2 (n := 6 * j + 8) (by omega) (rkWord c.uk (6 * j + 8)) rfl
  obtain ⟨cw4, kb4, hm4, hK4⟩ := c.putW hk hm3 hK3 (n := 6 * j + 9) (by omega) (rkWord c.uk (6 * j + 9)) rfl
  have cw3' := c.canW hm2 hK2 (6 * j + 9) (by omega)
  have cw3'' := c.canW hm2 hK2 (6 * j + 8) (by omega)
  refine goM hE hrun hC1 (k := 160) (by omega) _ (by decide)
    (ex_stpw 6#5 0#5 3#5 (by decide) (by decide) (by decide) 32#64 (by rw [eb1]; exact cw3'') (by rw [eb2]; exact cw3')) ?_
  intro m2 em2 hC2
  have hmeq2 : m2 = (((m.write32 (c.K + BitVec.ofNat 64 (4 * (6 * j + 6))) (rkWord c.uk (6 * j + 6))).write32
      (c.K + BitVec.ofNat 64 (4 * (6 * j + 7))) (rkWord c.uk (6 * j + 7))).write32 (c.K + BitVec.ofNat 64 (4 * (6 * j + 8)))
      (rkWord c.uk (6 * j + 8))).write32 (c.K + BitVec.ofNat 64 (4 * (6 * j + 9))) (rkWord c.uk (6 * j + 9)) := by
    rw [em2, eb2, eb1, f6', f0', tz, tz]
  subst hmeq2
  refine Reach.done ⟨r22, _, kb4, rfl, hm4, hK4, hC2, f5'', f4'', f6', f0', g8', ?_, ?_⟩
  · simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z]
  · intro i i0 i1 i4 i5 i6 i7 i8 i10 i11 i12 i13
    simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, h0, h3, h4, h5, h6, h9, h12, h14, h15, h16, ext_z, i0, i1, i4, i5, i6, i7, i8, i10, i11, i12, i13]

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem pre192 (c : Ctx) (hk6 : c.uk.length = 24) (j : Nat) (hj : j < 7)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hKI : KI c (6 * j + 10) kb)
    (h0 : r 0#5 = z (rkWord c.uk (6 * j + 9))) (h3 : r 3#5 = c.K + BitVec.ofNat 64 (24 * j))
    (h8 : r 8#5 = z (rkWord c.uk (6 * j + 5))) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 132 r ps m) (fun s => ∃ r' m' kb',
      s = St c.pl c.s0 137 r' ps m' ∧ c.Mem m' kb' ∧ KI c (6 * (j + 1) + 6) kb' ∧
      (P c.pl c.ex).CodeLoaded m' ∧ r' 3#5 = c.K + BitVec.ofNat 64 (24 * (j + 1)) ∧
      ∀ i, i ≠ 1#5 → i ≠ 3#5 → i ≠ 7#5 → r' i = r i) := by
  have hrun := c.hrun
  have hE := c.hE
  have hk : KeyLenOk c.uk.length := Or.inr (Or.inl hk6)
  have ea132 : r 3#5 + 0x10#64 = c.K + BitVec.ofNat 64 (4 * (6 * j + 4)) := by
    rw [h3]; exact addrK c.K (24 * j) 16 _ (by omega)
  obtain ⟨hc132, hv132⟩ := c.rdK hk hm hKI (i := 6 * j + 4) (by omega) (by omega)
  refine goR hE hrun hCL (k := 132) (by omega) _ (by decide) (ex_ldrw 7#5 3#5 (by decide) (by decide) 0x10#64 (by rw [ea132]; exact hc132)) ?_
  intro r1 e1raw
  have e1 : r1 = upd r 7#5 (z (rkWord c.uk (6 * j + 4))) := by rw [e1raw, ea132, hv132]
  refine goR hE hrun hCL (k := 133) (by omega) _ (by decide) (ex_add_imm 3#5 3#5 (by decide) (by decide) 0x18#12) ?_
  intro r2 e2
  refine goR hE hrun hCL (k := 134) (by omega) _ (by decide) (ex_eor32 7#5 0#5 7#5 (by decide) (by decide) (by decide)) ?_
  intro r3 e3
  refine goR hE hrun hCL (k := 135) (by omega) _ (by decide) (ex_eor32 1#5 7#5 8#5 (by decide) (by decide) (by decide)) ?_
  intro r4 e4
  have a4 : rkWord c.uk (6 * j + 10) = rkWord c.uk (6 * j + 9) ^^^ rkWord c.uk (6 * j + 4) := by
    rw [rk192b c.uk hk6 (6 * j + 10) (6 * j + 4) (6 * j + 9) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact BitVec.xor_comm _ _
  have a5 : rkWord c.uk (6 * j + 11) = rkWord c.uk (6 * j + 10) ^^^ rkWord c.uk (6 * j + 5) := by
    rw [rk192b c.uk hk6 (6 * j + 11) (6 * j + 5) (6 * j + 10) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact BitVec.xor_comm _ _
  have g3 : r2 3#5 = c.K + BitVec.ofNat 64 (24 * (j + 1)) := by
    rw [e2, upd_same, e1, upd_apply, if_neg (by decide), h3,
      show (BitVec.zeroExtend 64 0x18#12 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
    exact addrK c.K (24 * j) 24 _ (by omega)
  have g0 : r2 0#5 = z (rkWord c.uk (6 * j + 9)) := by simp [e2, e1, h0]
  have g7 : r2 7#5 = z (rkWord c.uk (6 * j + 4)) := by simp [e2, e1]
  have g8 : r2 8#5 = z (rkWord c.uk (6 * j + 5)) := by simp [e2, e1, h8]
  have f7 : r3 7#5 = z (rkWord c.uk (6 * j + 10)) := by simp [e3, g0, g7, tz, a4]
  have g8' : r3 8#5 = z (rkWord c.uk (6 * j + 5)) := by simp [e3, g8]
  have f1 : r4 1#5 = z (rkWord c.uk (6 * j + 11)) := by simp [e4, f7, g8', tz, a5]
  have f7' : r4 7#5 = z (rkWord c.uk (6 * j + 10)) := by simp [e4, f7]
  have g3' : r4 3#5 = c.K + BitVec.ofNat 64 (24 * (j + 1)) := by simp [e4, e3, g3]
  have ea1 : r4 3#5 + 16#64 = c.K + BitVec.ofNat 64 (4 * (6 * j + 10)) := by
    rw [g3']; exact addrK c.K (24 * (j + 1)) 16 _ (by omega)
  have ea2 : r4 3#5 + 16#64 + 4#64 = c.K + BitVec.ofNat 64 (4 * (6 * j + 11)) := by
    rw [g3', addrK c.K (24 * (j + 1)) 16 (24 * (j + 1) + 16) (by omega)]
    exact addrK c.K (24 * (j + 1) + 16) 4 _ (by omega)
  obtain ⟨cw1, kb1, hm1, hK1⟩ := c.putW hk hm hKI (n := 6 * j + 10) (by omega) (rkWord c.uk (6 * j + 10)) rfl
  obtain ⟨cw2, kb2, hm2, hK2⟩ := c.putW hk hm1 hK1 (n := 6 * j + 11) (by omega) (rkWord c.uk (6 * j + 11)) rfl
  have cw2' := c.canW hm hKI (6 * j + 11) (by omega)
  refine goM hE hrun hCL (k := 136) (by omega) _ (by decide)
    (ex_stpw 7#5 1#5 3#5 (by decide) (by decide) (by decide) 16#64 (by rw [ea1]; exact cw1) (by rw [ea2]; exact cw2')) ?_
  intro m1 em1 hC1
  have hmeq : m1 = (m.write32 (c.K + BitVec.ofNat 64 (4 * (6 * j + 10))) (rkWord c.uk (6 * j + 10))).write32
      (c.K + BitVec.ofNat 64 (4 * (6 * j + 11))) (rkWord c.uk (6 * j + 11)) := by
    rw [em1, ea2, ea1, f7', f1, tz, tz]
  subst hmeq
  refine Reach.done ⟨r4, _, kb2, rfl, hm2, ?_, hC1, g3', ?_⟩
  · rw [show 6 * (j + 1) + 6 = 6 * j + 12 by omega]; exact hK2
  · intro i i1 i3 i7
    simp [e4, e3, e2, e1, i1, i3, i7]

/-- The state at the top of round `j` of the 192-bit loop. -/
def Inv192 (c : Ctx) (j : Nat) (r : BitVec 5 → BitVec 64) (m : Memory) (kb : List (BitVec 8)) : Prop :=
  (P c.pl c.ex).CodeLoaded m ∧ c.Mem m kb ∧ KI c (6 * j + 6) kb ∧
  r 0#5 = z (rkWord c.uk (6 * j + 3)) ∧ r 3#5 = c.K + BitVec.ofNat 64 (24 * j) ∧
  r 4#5 = z (rkWord c.uk (6 * j + 1)) ∧ r 5#5 = z (rkWord c.uk (6 * j)) ∧
  r 6#5 = z (rkWord c.uk (6 * j + 2)) ∧ r 2#5 = c.K + BitVec.ofNat 64 168 ∧
  r 9#5 = c.D + BitVec.ofNat 64 0 ∧ r 12#5 = c.D + BitVec.ofNat 64 (4096 + 4 * j) ∧
  r 14#5 = c.D + BitVec.ofNat 64 3072 ∧ r 15#5 = c.D + BitVec.ofNat 64 2048 ∧
  r 16#5 = c.D + BitVec.ofNat 64 1024 ∧ Hi c.s0 r

def Exit192 (c : Ctx) (r : BitVec 5 → BitVec 64) (m : Memory) (kb : List (BitVec 8)) : Prop :=
  (P c.pl c.ex).CodeLoaded m ∧ c.Mem m kb ∧ KI c 52 kb ∧ Hi c.s0 r

theorem iter192 (c : Ctx) (hk6 : c.uk.length = 24) (j : Nat) (hj : j < 8)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hI : Inv192 c j r m kb) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 137 r ps m) (fun s => ∃ r' ps' m' kb',
      (j < 7 ∧ s = St c.pl c.s0 137 r' ps' m' ∧ Inv192 c (j + 1) r' m' kb') ∨
      (j = 7 ∧ s = St c.pl c.s0 163 r' ps' m' ∧ Exit192 c r' m' kb')) := by
  obtain ⟨hCL, hm, hKI, h0, h3, h4, h5, h6, h2, h9, h12, h14, h15, h16, hHi⟩ := hI
  have hrun := c.hrun
  have hE := c.hE
  refine Reach.trans (body192 c hk6 j hj r ps m kb hCL hm hKI h0 h3 h4 h5 h6 h9 h12 h14 h15 h16) ?_
  rintro s ⟨r', m', kb', rfl, hm', hKI', hCL', f5, f4, f6, f0, f8, f12, fr⟩
  have g3 : r' 3#5 = c.K + BitVec.ofNat 64 (24 * j) := by
    rw [fr 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h3]
  have g2 : r' 2#5 = c.K + BitVec.ofNat 64 168 := by
    rw [fr 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h2]
  have hHi' : Hi c.s0 r' := by
    intro i hi
    rw [fr i (lt17 i hi 0#5 (by decide)) (lt17 i hi 1#5 (by decide)) (lt17 i hi 4#5 (by decide))
      (lt17 i hi 5#5 (by decide)) (lt17 i hi 6#5 (by decide)) (lt17 i hi 7#5 (by decide))
      (lt17 i hi 8#5 (by decide)) (lt17 i hi 10#5 (by decide)) (lt17 i hi 11#5 (by decide))
      (lt17 i hi 12#5 (by decide)) (lt17 i hi 13#5 (by decide))]
    exact hHi i hi
  have frr : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 → i ≠ 8#5 →
      i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → r' i = r i := fr
  refine goF hE hrun hCL' (k := 161) (by omega) _ (by decide) (ex_cmp_reg 3#5 2#5 (by decide) (by decide)) ?_
  refine goBc hE hrun hCL' (k := 162) (by omega) .NE 0xffffffffffffff88#64 132 (by decide) (by decide +kernel) ?_ ?_
  · intro hc
    rw [cond_ne64] at hc
    have hne : j ≠ 7 := by
      intro e; subst e; rw [g3, g2] at hc; simp at hc
    refine Reach.trans (pre192 c hk6 j (by omega) r' _ m' kb' hCL' hm' hKI' (by simpa using f0) g3 f8) ?_
    rintro s ⟨r'', m'', kb'', rfl, hm'', hKI'', hCL'', g3'', fr''⟩
    have hHi'' : Hi c.s0 r'' := by
      intro i hi
      rw [fr'' i (lt17 i hi 1#5 (by decide)) (lt17 i hi 3#5 (by decide)) (lt17 i hi 7#5 (by decide))]
      exact hHi' i hi
    have q : ∀ x : BitVec 5, x ≠ 0#5 → x ≠ 1#5 → x ≠ 3#5 → x ≠ 4#5 → x ≠ 5#5 → x ≠ 6#5 → x ≠ 7#5 → x ≠ 8#5 →
        x ≠ 10#5 → x ≠ 11#5 → x ≠ 12#5 → x ≠ 13#5 → r'' x = r x := by
      intro x a0 a1 a3 a4 a5 a6 a7 a8 a10 a11 a12 a13
      rw [fr'' x a1 a3 a7]; exact frr x a0 a1 a4 a5 a6 a7 a8 a10 a11 a12 a13
    have i1 : 6 * (j + 1) + 3 = 6 * j + 9 := by omega
    have i2 : 6 * (j + 1) + 1 = 6 * j + 7 := by omega
    have i3 : 6 * (j + 1) = 6 * j + 6 := by omega
    have i4 : 6 * (j + 1) + 2 = 6 * j + 8 := by omega
    have i5 : 4096 + 4 * (j + 1) = 4096 + 4 * j + 4 := by omega
    refine Reach.done ⟨r'', _, m'', kb'', Or.inl ⟨by omega, rfl, hCL'', hm'', hKI'', ?_, g3'', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hHi''⟩⟩
    · rw [i1, fr'' 0#5 (by decide) (by decide) (by decide)]; exact f0
    · rw [i2, fr'' 4#5 (by decide) (by decide) (by decide)]; exact f4
    · rw [i3, fr'' 5#5 (by decide) (by decide) (by decide)]; exact f5
    · rw [i4, fr'' 6#5 (by decide) (by decide) (by decide)]; exact f6
    · rw [q 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
    · rw [q 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9
    · rw [fr'' 12#5 (by decide) (by decide) (by decide), f12, h12, i5]
      exact addrK c.D (4096 + 4 * j) 4 _ (by omega)
    · rw [q 14#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
    · rw [q 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15
    · rw [q 16#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16
  · intro hc
    rw [cond_ne64] at hc
    have hj7 : j = 7 := by
      have hh : r' 3#5 = r' 2#5 := by simpa using hc
      rw [g3, g2] at hh
      have := offEq c.K (24 * j) 168 (by omega) (by omega) hh
      omega
    subst hj7
    exact Reach.done ⟨r', _, m', kb', Or.inr ⟨rfl, rfl, hCL', hm', hKI', hHi'⟩⟩

theorem loop192 (c : Ctx) (hk6 : c.uk.length = 24) (n : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (kb : List (BitVec 8)), j + n = 7 → Inv192 c j r m kb →
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 137 r ps m) (fun s => ∃ r' ps' m' kb',
      s = St c.pl c.s0 163 r' ps' m' ∧ Exit192 c r' m' kb') := by
  induction n with
  | zero =>
    intro j r ps m kb hj hI
    refine Reach.trans (iter192 c hk6 j (by omega) r ps m kb hI) ?_
    rintro s ⟨r', ps', m', kb', h | h⟩
    · omega
    · obtain ⟨_, rfl, hx⟩ := h
      exact Reach.done ⟨r', ps', m', kb', rfl, hx⟩
  | succ n ih =>
    intro j r ps m kb hj hI
    refine Reach.trans (iter192 c hk6 j (by omega) r ps m kb hI) ?_
    rintro s ⟨r', ps', m', kb', h | h⟩
    · obtain ⟨_, rfl, hx⟩ := h
      exact ih (j + 1) r' ps' m' kb' (by omega) hx
    · omega

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem setup192 (c : Ctx) (hk6 : c.uk.length = 24) (hD : c.D = c.pl.ρ asym)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hKI : KI c 6 kb)
    (h0 : r 0#5 = z (rkWord c.uk 3)) (h2 : r 2#5 = c.K) (h3 : r 3#5 = c.K)
    (h4 : r 4#5 = z (rkWord c.uk 1)) (h5 : r 5#5 = z (rkWord c.uk 0))
    (h6 : r 6#5 = z (rkWord c.uk 2)) (hHi : Hi c.s0 r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 122 r ps m) (fun s => ∃ r' ps' m' kb',
      s = St c.pl c.s0 137 r' ps' m' ∧ Inv192 c 0 r' m' kb') := by
  have hrun := c.hrun
  have hE := c.hE
  obtain ⟨rr122, hrr122, hkd122, hs122, ha122⟩ := reloc_site (F + 4 * 122) .adrpHi21 asym 4352 (by decide +kernel)
  refine goAdrp hE hrun hCL (k := 122) (by omega) hrr122 hkd122 (by decide +kernel) (wordAt_wd 122 (by omega)) (by decide +kernel) (d := 12#5) (by decide +kernel) (by decide) ?_
  intro r1 e1
  have hh1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 12#5 (by decide) _
  have tg122 := tgt4352 c.pl rr122 hs122 ha122
  have f1_12 : r1 12#5 = pageOf (T.target c.pl rr122) := by simp [e1, ]
  obtain ⟨rr123, hrr123, hkd123, hs123, ha123⟩ := reloc_site (F + 4 * 123) .adrpHi21 asym 0 (by decide +kernel)
  refine goAdrp hE hrun hCL (k := 123) (by omega) hrr123 hkd123 (by decide +kernel) (wordAt_wd 123 (by omega)) (by decide +kernel) (d := 9#5) (by decide +kernel) (by decide) ?_
  intro r2 e2
  have hh2 : Hi c.s0 r2 := by rw [e2]; exact Hi_upd hh1 9#5 (by decide) _
  have tg123 := tgt0 c.pl rr123 hs123 ha123
  have f2_9 : r2 9#5 = pageOf (T.target c.pl rr123) := by simp [e2, ]
  obtain ⟨rr124, hrr124, hkd124, hs124, ha124⟩ := reloc_site (F + 4 * 124) .addLo12 asym 4352 (by decide +kernel)
  refine goAddlo hE hrun hCL (k := 124) (by omega) hrr124 hkd124 (by decide +kernel) (wordAt_wd 124 (by omega)) (by decide +kernel) (d := 12#5) (n := 12#5) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  intro r3 e3
  have hh3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hh2 12#5 (by decide) _
  have tg124 := tgt4352 c.pl rr124 hs124 ha124
  have g2_12 : r2 12#5 = pageOf (T.target c.pl rr122) := by simp [e2, f1_12]
  have f3_12 : r3 12#5 = c.D + BitVec.ofNat 64 4352 := by simp [e3, g2_12, tg122, tg124, hD, page_add_lo]
  obtain ⟨rr125, hrr125, hkd125, hs125, ha125⟩ := reloc_site (F + 4 * 125) .addLo12 asym 0 (by decide +kernel)
  refine goAddlo hE hrun hCL (k := 125) (by omega) hrr125 hkd125 (by decide +kernel) (wordAt_wd 125 (by omega)) (by decide +kernel) (d := 9#5) (n := 9#5) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  intro r4 e4
  have hh4 : Hi c.s0 r4 := by rw [e4]; exact Hi_upd hh3 9#5 (by decide) _
  have tg125 := tgt0 c.pl rr125 hs125 ha125
  have g3_9 : r3 9#5 = pageOf (T.target c.pl rr123) := by simp [e3, f2_9]
  have f4_9 : r4 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e4, g3_9, tg123, tg125, hD, page_add_lo]
  refine goR hE hrun hCL (k := 126) (by omega) _ (by decide) (ex_add_imm 2#5 2#5 (by decide) (by decide) 0xa8#12) ?_
  intro r5 e5
  have hh5 : Hi c.s0 r5 := by rw [e5]; exact Hi_upd hh4 2#5 (by decide) _
  have g4_2 : r4 2#5 = c.K := by simp [e1, e2, e3, e4, h2]
  have f5_2 : r5 2#5 = c.K + BitVec.ofNat 64 168 := by simp [e5, g4_2]
  refine goR hE hrun hCL (k := 127) (by omega) _ (by decide) (ex_sub_imm 12#5 12#5 (by decide) (by decide) 0x100#12) ?_
  intro r6 e6
  have hh6 : Hi c.s0 r6 := by rw [e6]; exact Hi_upd hh5 12#5 (by decide) _
  have g5_12 : r5 12#5 = c.D + BitVec.ofNat 64 4352 := by simp [e4, e5, f3_12]
  have f6_12 : r6 12#5 = c.D + BitVec.ofNat 64 4096 := by simp [e6, g5_12] <;> bv_omega
  refine goR hE hrun hCL (k := 128) (by omega) _ (by decide) (ex_add_imm 16#5 9#5 (by decide) (by decide) 0x400#12) ?_
  intro r7 e7
  have hh7 : Hi c.s0 r7 := by rw [e7]; exact Hi_upd hh6 16#5 (by decide) _
  have g6_9 : r6 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e5, e6, f4_9]
  have f7_16 : r7 16#5 = c.D + BitVec.ofNat 64 1024 := by simp [e7, g6_9]
  refine goR hE hrun hCL (k := 129) (by omega) _ (by decide) (ex_add_imm 15#5 9#5 (by decide) (by decide) 0x800#12) ?_
  intro r8 e8
  have hh8 : Hi c.s0 r8 := by rw [e8]; exact Hi_upd hh7 15#5 (by decide) _
  have g7_9 : r7 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e7, g6_9]
  have f8_15 : r8 15#5 = c.D + BitVec.ofNat 64 2048 := by simp [e8, g7_9]
  refine goR hE hrun hCL (k := 130) (by omega) _ (by decide) (ex_add_imm 14#5 9#5 (by decide) (by decide) 0xc00#12) ?_
  intro r9 e9
  have hh9 : Hi c.s0 r9 := by rw [e9]; exact Hi_upd hh8 14#5 (by decide) _
  have g8_9 : r8 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e8, g7_9]
  have f9_14 : r9 14#5 = c.D + BitVec.ofNat 64 3072 := by simp [e9, g8_9]
  refine goB hE hrun hCL (k := 131) (by omega) 0x18#64 137 (by decide) (by decide +kernel) ?_
  refine Reach.done ⟨r9, _, m, kb, rfl, hCL, hm, hKI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  have g9_0 : r9 0#5 = z (rkWord c.uk 3) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, h0]
  · simpa using g9_0
  have g9_3 : r9 3#5 = c.K := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, h3]
  · simpa using g9_3
  have g9_4 : r9 4#5 = z (rkWord c.uk 1) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, h4]
  · simpa using g9_4
  have g9_5 : r9 5#5 = z (rkWord c.uk 0) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, h5]
  · simpa using g9_5
  have g9_6 : r9 6#5 = z (rkWord c.uk 2) := by simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, h6]
  · simpa using g9_6
  have g9_2 : r9 2#5 = c.K + BitVec.ofNat 64 168 := by simp [e6, e7, e8, e9, f5_2]
  · simpa using g9_2
  have g9_9 : r9 9#5 = c.D + BitVec.ofNat 64 0 := by simp [e9, g8_9]
  · simpa using g9_9
  have g9_12 : r9 12#5 = c.D + BitVec.ofNat 64 4096 := by simp [e7, e8, e9, f6_12]
  · simpa using g9_12
  · simpa using f9_14
  have g9_15 : r9 15#5 = c.D + BitVec.ofNat 64 2048 := by simp [e9, f8_15]
  · simpa using g9_15
  have g9_16 : r9 16#5 = c.D + BitVec.ofNat 64 1024 := by simp [e8, e9, f7_16]
  · simpa using g9_16
  · exact hh9

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

/-- The entry state of the function, with `x0 = U`, `x2 = K`, `w1 = w`. -/
def Pre (c : Ctx) (w : BitVec 32) (r : BitVec 5 → BitVec 64) : Prop :=
  r 0#5 = c.U ∧ r 2#5 = c.K ∧ (r 1#5).truncate 32 = w ∧ Hi c.s0 r

/-- Registers after the dispatch, on the key-size paths. -/
def PK (c : Ctx) (w : BitVec 32) (r : BitVec 5 → BitVec 64) : Prop :=
  r 2#5 = c.K ∧ r 3#5 = c.K ∧ r 7#5 = c.U ∧ (r 1#5).truncate 32 = w ∧ Hi c.s0 r

theorem entry (c : Ctx) (w : BitVec 32) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (hCL : (P c.pl c.ex).CodeLoaded m) (hP : Pre c w r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 0 r ps m) (fun s => ∃ r' ps',
      ((c.U = 0#64 ∨ c.K = 0#64) ∧ s = St c.pl c.s0 217 r' ps' m ∧ Hi c.s0 r') ∨
      (c.U ≠ 0#64 ∧ c.K ≠ 0#64 ∧
        ((w = 0x80#32 ∧ s = St c.pl c.s0 165 r' ps' m ∧ PK c w r') ∨
         (w = 0xc0#32 ∧ s = St c.pl c.s0 12 r' ps' m ∧ PK c w r' ∧ r' 0#5 = z 12#32) ∨
         (w = 0x100#32 ∧ s = St c.pl c.s0 12 r' ps' m ∧ PK c w r' ∧ r' 0#5 = z 14#32) ∨
         (w ≠ 0x80#32 ∧ w ≠ 0xc0#32 ∧ w ≠ 0x100#32 ∧ s = St c.pl c.s0 235 r' ps' m ∧ Hi c.s0 r')))) := by
  obtain ⟨h0, h2, h1, hHi⟩ := hP
  have hrun := c.hrun
  have hE := c.hE
  refine goR hE hrun hCL (k := 0) (by omega) _ (by decide) (ex_hint 0x22#7) ?_
  intro r1 e1
  obtain rfl : r = r1 := e1.symm
  refine goF hE hrun hCL (k := 1) (by omega) _ (by decide) (ex_cmp_imm 0#5 (by decide) 0#12) ?_
  refine goR hE hrun hCL (k := 2) (by omega) _ (by decide) (ex_mov 7#5 0#5 (by decide) (by decide)) ?_
  intro r2 e2
  refine goF hE hrun hCL (k := 3) (by omega) _ (by decide) (ex_ccmp 2#5 (by decide) 0#5 4#4 .NE) ?_
  have hH2 : Hi c.s0 r2 := by rw [e2]; exact Hi_upd hHi 7#5 (by decide) _
  have f0 : r2 0#5 = c.U := by simp [e2, h0]
  have f2 : r2 2#5 = c.K := by simp [e2, h2]
  have f7 : r2 7#5 = c.U := by simp [e2, h0]
  have f1 : r2 1#5 = r 1#5 := by simp [e2]
  refine goBc hE hrun hCL (k := 4) (by omega) .EQ 0x354#64 217 (by decide) (by decide +kernel) ?_ ?_
  · intro hc
    have key := ccmp_eq (r 0#5) (r2 2#5)
    have hd : decide (r 0#5 = 0#64 ∨ r2 2#5 = 0#64) = true := by
      rw [← key]; exact hc
    have hd' := of_decide_eq_true hd
    rw [h0, f2] at hd'
    exact Reach.done ⟨r2, _, Or.inl ⟨hd', rfl, hH2⟩⟩
  · intro hc
    have key := ccmp_eq (r 0#5) (r2 2#5)
    have hd : decide (r 0#5 = 0#64 ∨ r2 2#5 = 0#64) = false := by
      rw [← key]; simpa using hc
    have hd' := of_decide_eq_false hd
    rw [h0, f2] at hd'
    have hU : c.U ≠ 0#64 := fun h => hd' (Or.inl h)
    have hK : c.K ≠ 0#64 := fun h => hd' (Or.inr h)
    refine goR hE hrun hCL (k := 5) (by omega) _ (by decide)
      (ex_and32 0#5 1#5 (by decide) (by decide) 0xffffffbfffffffbf#64 0xffffffbf#32 (by decide)) ?_
    intro r3 e3
    have hH3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hH2 0#5 (by decide) _
    have g1 : r3 1#5 = r 1#5 := by simp [e3, f1]
    have g2 : r3 2#5 = c.K := by simp [e3, f2]
    have g7 : r3 7#5 = c.U := by simp [e3, f7]
    have g0 : (r3 0#5).truncate 32 = (w &&& 0xffffffbf#32) := by
      simp [e3, f1, ← h1, tz]
    refine goF hE hrun hCL (k := 6) (by omega) _ (by decide)
      (ex_cmp32 0#5 (by decide) 0x80#12 0x80#32 (by decide)) ?_
    refine goBc hE hrun hCL (k := 7) (by omega) .NE 0x1b8#64 117 (by decide) (by decide +kernel) ?_ ?_
    · intro hc
      rw [g0, cond_ne32] at hc
      have hw : ¬ (w &&& 0xffffffbf#32 = 0x80#32) := by simpa using hc
      rw [mask80] at hw
      have hw : w ≠ 0x80#32 ∧ w ≠ 0xc0#32 := not_or.mp hw
      refine goF hE hrun hCL (k := 117) (by omega) _ (by decide)
        (ex_cmp32 1#5 (by decide) 0x100#12 0x100#32 (by decide)) ?_
      refine goBc hE hrun hCL (k := 118) (by omega) .NE 0x1d4#64 235 (by decide) (by decide +kernel) ?_ ?_
      · intro hc2
        rw [g1, h1, cond_ne32] at hc2
        have hw2 : w ≠ 0x100#32 := by simpa using hc2
        exact Reach.done ⟨r3, _, Or.inr ⟨hU, hK, Or.inr (Or.inr (Or.inr ⟨hw.1, hw.2, hw2, rfl, hH3⟩))⟩⟩
      · intro hc2
        rw [g1, h1, cond_ne32] at hc2
        have hw2 : w = 0x100#32 := by simpa using hc2
        refine goR hE hrun hCL (k := 119) (by omega) _ (by decide) (ex_mov 3#5 2#5 (by decide) (by decide)) ?_
        intro r4 e4
        refine goR hE hrun hCL (k := 120) (by omega) _ (by decide) (ex_movz32' 0#5 (by decide) 0xe#16) ?_
        intro r5 e5
        refine goB hE hrun hCL (k := 121) (by omega) 0xfffffffffffffe4c#64 12 (by decide) (by decide +kernel) ?_
        refine Reach.done ⟨r5, _, Or.inr ⟨hU, hK, Or.inr (Or.inr (Or.inl ⟨hw2, rfl, ?_, ?_⟩))⟩⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [e5, e4, g2]
          · simp [e5, e4, g2]
          · simp [e5, e4, g7]
          · simp [e5, e4, g1, h1]
          · rw [e5, e4]; exact Hi_upd (Hi_upd hH3 3#5 (by decide) _) 0#5 (by decide) _
        · simp [e5]
    · intro hc
      rw [g0, cond_ne32] at hc
      have hw : (w &&& 0xffffffbf#32 = 0x80#32) := by simpa using hc
      rw [mask80] at hw
      refine goR hE hrun hCL (k := 8) (by omega) _ (by decide) (ex_mov 3#5 2#5 (by decide) (by decide)) ?_
      intro r4 e4
      refine goR hE hrun hCL (k := 9) (by omega) _ (by decide) (ex_movz32' 0#5 (by decide) 0xc#16) ?_
      intro r5 e5
      have hH5 : Hi c.s0 r5 := by rw [e5, e4]; exact Hi_upd (Hi_upd hH3 3#5 (by decide) _) 0#5 (by decide) _
      have h51 : r5 1#5 = r 1#5 := by simp [e5, e4, g1]
      have h52 : r5 2#5 = c.K := by simp [e5, e4, g2]
      have h53 : r5 3#5 = c.K := by simp [e5, e4, g2]
      have h57 : r5 7#5 = c.U := by simp [e5, e4, g7]
      have h50 : r5 0#5 = z 12#32 := by simp [e5]
      refine goF hE hrun hCL (k := 10) (by omega) _ (by decide)
        (ex_cmp32 1#5 (by decide) 0x80#12 0x80#32 (by decide)) ?_
      refine goBc hE hrun hCL (k := 11) (by omega) .EQ 0x268#64 165 (by decide) (by decide +kernel) ?_ ?_
      · intro hc2
        rw [h51, h1, cond_eq32] at hc2
        have hw2 : w = 0x80#32 := by simpa using hc2
        exact Reach.done ⟨r5, _, Or.inr ⟨hU, hK, Or.inl ⟨hw2, rfl, h52, h53, h57, by rw [h51, h1], hH5⟩⟩⟩
      · intro hc2
        rw [h51, h1, cond_eq32] at hc2
        have hw2 : w ≠ 0x80#32 := by simpa using hc2
        have hw3 : w = 0xc0#32 := by rcases hw with h | h; exact absurd h hw2; exact h
        exact Reach.done ⟨r5, _, Or.inr ⟨hU, hK, Or.inr (Or.inl ⟨hw3, rfl, ⟨h52, h53, h57, by rw [h51, h1], hH5⟩, h50⟩)⟩⟩

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

/-- The returning state of a successful run. -/
def FinOK (c : Ctx) (s : State) : Prop := ∃ r' ps' m' kb',
  s = mkS c.s0 (c.s0.regs.regs 30#5) r' c.s0.sp ps' m' c.s0.vregs.regs ∧
  (P c.pl c.ex).CodeLoaded m' ∧ c.Mem m' kb' ∧ KI c (4 * (c.uk.length / 4 + 6) + 4) kb' ∧
  r' 0#5 = 0#64 ∧ Hi c.s0 r'

theorem path128 (c : Ctx) (hk4 : c.uk.length = 16) (hD : c.D = c.pl.ρ asym)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb) (hl : kb.length = 244)
    (h2 : r 2#5 = c.K) (h3 : r 3#5 = c.K) (h7 : r 7#5 = c.U) (hHi : Hi c.s0 r) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 165 r ps m) (FinOK c) := by
  have hrun := c.hrun
  have hE := c.hE
  refine Reach.trans (setup128 c hk4 hD r ps m kb hCL hm hl h2 h3 h7 hHi) ?_
  rintro s ⟨r1, ps1, m1, kb1, rfl, hI⟩
  refine Reach.trans (loop128 c hk4 9 0 r1 ps1 m1 kb1 (by omega) hI) ?_
  rintro s ⟨r2, ps2, m2, kb2, rfl, hCL2, hm2, hKI2, hHi2⟩
  refine goR hE hrun hCL2 (k := 215) (by omega) _ (by decide) (ex_movz32' 0#5 (by decide) 0#16) ?_
  intro r3 e3
  have hH3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hHi2 0#5 (by decide) _
  refine goB hE hrun hCL2 (k := 216) (by omega) 0xfffffffffffffe30#64 100 (by decide) (by decide +kernel) ?_
  refine Reach.trans (exitA c r3 ps2 m2 hCL2 hH3) ?_
  rintro s ⟨r4, rfl, h40, hH4⟩
  refine Reach.done ⟨r4, ps2, m2, kb2, rfl, hCL2, hm2, ?_, ?_, hH4⟩
  · rw [hk4]; exact hKI2
  · rw [h40, e3]; simp

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem path192 (c : Ctx) (hk6 : c.uk.length = 24) (hD : c.D = c.pl.ρ asym)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hQ : QP c r m kb) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 122 r ps m) (FinOK c) := by
  have hrun := c.hrun
  have hE := c.hE
  obtain ⟨hCL, hm, hKI, h5, h4, h6, h0, h8, h2, h3, h7, hHi⟩ := hQ
  refine Reach.trans (setup192 c hk6 hD r ps m kb hCL hm hKI h0 h2 h3 h4 h5 h6 hHi) ?_
  rintro s ⟨r1, ps1, m1, kb1, rfl, hI⟩
  refine Reach.trans (loop192 c hk6 7 0 r1 ps1 m1 kb1 (by omega) hI) ?_
  rintro s ⟨r2, ps2, m2, kb2, rfl, hCL2, hm2, hKI2, hHi2⟩
  refine goR hE hrun hCL2 (k := 163) (by omega) _ (by decide) (ex_movz32' 0#5 (by decide) 0#16) ?_
  intro r3 e3
  have hH3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hHi2 0#5 (by decide) _
  refine goB hE hrun hCL2 (k := 164) (by omega) 0xffffffffffffff00#64 100 (by decide) (by decide +kernel) ?_
  refine Reach.trans (exitA c r3 ps2 m2 hCL2 hH3) ?_
  rintro s ⟨r4, rfl, h40, hH4⟩
  refine Reach.done ⟨r4, ps2, m2, kb2, rfl, hCL2, hm2, ?_, ?_, hH4⟩
  · rw [hk6]; exact hKI2
  · rw [h40, e3]; simp

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem path256 (c : Ctx) (hk8 : c.uk.length = 32) (hD : c.D = c.pl.ρ asym)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (kb : List (BitVec 8))
    (hQ : QP c r m kb) :
    Reach cpu (P c.pl c.ex) (St c.pl c.s0 33 r ps m) (FinOK c) := by
  have hrun := c.hrun
  have hE := c.hE
  obtain ⟨hCL, hm, hKI, h5, h4, h6, h0, h8, h2, h3, h7, hHi⟩ := hQ
  refine Reach.trans (setup256 c hk8 hD r ps m kb hCL hm hKI h0 h2 h3 h4 h5 h6 h7 hHi) ?_
  rintro s ⟨r1, ps1, m1, kb1, rfl, hI⟩
  refine Reach.trans (loop256 c hk8 6 0 r1 ps1 m1 kb1 (by omega) hI) ?_
  rintro s ⟨r2, ps2, m2, kb2, rfl, hCL2, hm2, hKI2, hHi2⟩
  refine goR hE hrun hCL2 (k := 99) (by omega) _ (by decide) (ex_movz32' 0#5 (by decide) 0#16) ?_
  intro r3 e3
  have hH3 : Hi c.s0 r3 := by rw [e3]; exact Hi_upd hHi2 0#5 (by decide) _
  refine Reach.trans (exitA c r3 ps2 m2 hCL2 hH3) ?_
  rintro s ⟨r4, rfl, h40, hH4⟩
  refine Reach.done ⟨r4, ps2, m2, kb2, rfl, hCL2, hm2, ?_, ?_, hH4⟩
  · rw [hk8]; exact hKI2
  · rw [h40, e3]; simp

end AesGcmDebianAll.CaesSetKey

end
end

section
section
/-! # `AES_set_encrypt_key` meets its three contracts -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem lookup_setkey : lookup "AES_set_encrypt_key" opensslDebianAesGcmAllText.symbols = some F := by
  unfold opensslDebianAesGcmAllText F; decide +kernel

theorem wcase (len : Nat) (hkl : len = 16 ∨ len = 24 ∨ len = 32) (w : BitVec 32)
    (hw : w = BitVec.ofNat 32 (8 * len)) :
    (w = 0x80#32 ∧ len = 16) ∨ (w = 0xc0#32 ∧ len = 24) ∨ (w = 0x100#32 ∧ len = 32) := by
  subst hw; rcases hkl with rfl | rfl | rfl <;> decide

theorem state0 (c : Ctx) (hpc : c.s0.pc = A c.pl 0) :
    c.s0 = St c.pl c.s0 0 c.s0.regs.regs c.s0.pstate c.s0.mem := by
  unfold St; rw [← hpc]; exact (mkS_self _).symm

theorem key_run (c : Ctx) (ks : List (BitVec 8)) (hD : c.D = c.pl.ρ asym)
    (hpc : c.s0.pc = A c.pl 0) (hU : c.s0.regs.regs 0#5 = c.U) (hK : c.s0.regs.regs 2#5 = c.K)
    (hkl : KeyLenOk c.uk.length)
    (hw : (c.s0.regs.regs 1#5).truncate 32 = BitVec.ofNat 32 (8 * c.uk.length))
    (hU0 : c.U ≠ 0#64) (hK0 : c.K ≠ 0#64) (hl : ks.length = 244)
    (hCL : (P c.pl c.ex).CodeLoaded c.s0.mem) (hm : c.Mem c.s0.mem ks) :
    Reach cpu (P c.pl c.ex) c.s0 (FinOK c) := by
  have hrun := c.hrun
  have hE := c.hE
  refine Reach.congr (state0 c hpc).symm ?_
  refine Reach.trans (entry c ((c.s0.regs.regs 1#5).truncate 32) c.s0.regs.regs c.s0.pstate c.s0.mem hCL
    ⟨hU, hK, rfl, fun i _ => rfl⟩) ?_
  rintro s ⟨r', ps', h | ⟨_, _, h | h | h | h⟩⟩
  · exfalso
    rcases h.1 with h1 | h1
    · exact hU0 h1
    · exact hK0 h1
  · obtain ⟨hw80, rfl, p2, p3, p7, _, hHi⟩ := h
    have hkl' : c.uk.length = 16 ∨ c.uk.length = 24 ∨ c.uk.length = 32 := hkl
    rcases wcase _ hkl' _ hw with ⟨_, hk⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact path128 c hk hD r' ps' c.s0.mem ks hCL hm hl p2 p3 p7 hHi
    · rw [hw80] at h1; exact absurd h1 (by decide)
    · rw [hw80] at h1; exact absurd h1 (by decide)
  · obtain ⟨hw80, rfl, ⟨p2, p3, p7, p1, hHi⟩, h0⟩ := h
    have hkl' : c.uk.length = 16 ∨ c.uk.length = 24 ∨ c.uk.length = 32 := hkl
    rcases wcase _ hkl' _ hw with ⟨h1, _⟩ | ⟨_, hk⟩ | ⟨h1, _⟩
    · rw [hw80] at h1; exact absurd h1 (by decide)
    · have hn : (r' 0#5).truncate 32 = BitVec.ofNat 32 (rounds c.uk.length) := by
        rw [h0, tz]; simp [rounds, hk]
      refine Reach.trans (pro c hkl (by omega) (by omega) _ r' ps' c.s0.mem ks hCL hm hl p2 p3 p7 p1 hn hHi) ?_
      rintro s ⟨r1, ps1, m1, kb1, ⟨_, rfl, hQ, _⟩ | ⟨hne, _⟩⟩
      · exact path192 c hk hD r1 ps1 m1 kb1 hQ
      · exact absurd hw80 hne
    · rw [hw80] at h1; exact absurd h1 (by decide)
  · obtain ⟨hw80, rfl, ⟨p2, p3, p7, p1, hHi⟩, h0⟩ := h
    have hkl' : c.uk.length = 16 ∨ c.uk.length = 24 ∨ c.uk.length = 32 := hkl
    rcases wcase _ hkl' _ hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hk⟩
    · rw [hw80] at h1; exact absurd h1 (by decide)
    · rw [hw80] at h1; exact absurd h1 (by decide)
    · have hn : (r' 0#5).truncate 32 = BitVec.ofNat 32 (rounds c.uk.length) := by
        rw [h0, tz]; simp [rounds, hk]
      refine Reach.trans (pro c hkl (by omega) (by omega) _ r' ps' c.s0.mem ks hCL hm hl p2 p3 p7 p1 hn hHi) ?_
      rintro s ⟨r1, ps1, m1, kb1, ⟨h1, _⟩ | ⟨_, rfl, hQ, _⟩⟩
      · rw [hw80] at h1; exact absurd h1 (by decide)
      · exact path256 c hk hD r1 ps1 m1 kb1 hQ
  · obtain ⟨h1, h2, h3, _⟩ := h
    have hkl' : c.uk.length = 16 ∨ c.uk.length = 24 ∨ c.uk.length = 32 := hkl
    rcases wcase _ hkl' _ hw with ⟨h4, _⟩ | ⟨h4, _⟩ | ⟨h4, _⟩
    · exact absurd h4 h1
    · exact absurd h4 h2
    · exact absurd h4 h3

theorem ks_ok (c : Ctx) (kb : List (BitVec 8)) (hkl : KeyLenOk c.uk.length)
    (hKI : KI c (4 * (c.uk.length / 4 + 6) + 4) kb) : KeySchedOkC c.uk kb := by
  obtain ⟨hl, hd, ht⟩ := hKI
  refine ⟨hkl, hl, ?_, hd⟩
  have e : 16 * (rounds c.uk.length + 1) = 4 * (4 * (c.uk.length / 4 + 6) + 4) := by
    unfold rounds; rcases hkl with h | h | h <;> omega
  rw [e, ht]
  exact List.take_of_length_le (by rw [eC_length c.uk hkl])

theorem exists_ks {m : Memory} {K : BitVec 64} {uk kb : List (BitVec 8)} {H : SepProp}
    (h : KeySchedOkC uk kb) (hm : m ⊨ (K ↦ₛ kb) ∗ H) :
    m ⊨ (∃∗ ks' : List (BitVec 8), ⌜KeySchedOkC uk ks'⌝ ∗ (K ↦ₛ ks')) ∗ H := by
  rw [sepExists_sepConj]
  apply sat_sepExists.mpr
  refine ⟨kb, ?_⟩
  rw [sepConj_assoc]
  exact sat_pure_sep.mpr ⟨h, hm⟩

theorem key_done (c : Ctx) (R : SepProp) (ks : List (BitVec 8))
    (hkl : KeyLenOk c.uk.length)
    (hU : c.U = c.s0.readReg64 .x0) (hK : c.K = c.s0.readReg64 .x2)
    (hD : c.D = c.pl.ρ asym) (hQ : c.Q = stackFrame c.s0 0 ∗ roRest c.pl ∗ R) (s : State)
    (hs : FinOK c s) : Done c.pl (setKeyCSpec 0) (c.ro, c.uk, ks) R c.s0 s := by
  obtain ⟨r', ps', m', kb', rfl, hCL', hm', hKI', h0, hHi⟩ := hs
  refine AesGcmAllFw.done_of_mkS c.hrun rfl rfl (fun k h1 _ => hHi k (by omega)) (fun k _ _ => rfl) ?_
  have hks := ks_ok c kb' hkl hKI'
  have X := exists_ks (H := c.Rest) (K := c.K) hks hm'
  unfold Ctx.Rest at X
  rw [hQ, hD] at X
  have hw0 : (mkS c.s0 (c.s0.regs.regs 30#5) r' c.s0.sp ps' m' c.s0.vregs.regs).readReg32 .x0 = 0#32 := by
    show (r' 0#5).truncate 32 = 0#32
    rw [h0]; rfl
  show m' ⊨ (⌜_⌝ ∗ bytesIn c.ro (c.s0.readReg64 .x0) c.uk ∗
    (∃∗ ks' : List (BitVec 8), ⌜KeySchedOkC c.uk ks'⌝ ∗ (c.s0.readReg64 .x2 ↦ₛ ks')) ∗ stackFrame c.s0 0) ∗ roData c.pl ∗ R
  rw [sepConj_assoc, sat_pure_sep]
  refine ⟨hw0, ?_⟩
  rw [roData_eq c.pl, ← hU, ← hK]
  exact Satisfies.of_eq X (by ac_rfl)

end AesGcmDebianAll.CaesSetKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.CaesSetKey

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

def ErrOK (c : Ctx) (w0 : BitVec 32) (s : State) : Prop := ∃ r' ps',
  s = mkS c.s0 (c.s0.regs.regs 30#5) r' c.s0.sp ps' c.s0.mem c.s0.vregs.regs ∧
  (r' 0#5).truncate 32 = w0 ∧ Hi c.s0 r'

theorem null_run (c : Ctx) (hpc : c.s0.pc = A c.pl 0) (hU : c.s0.regs.regs 0#5 = c.U)
    (hK : c.s0.regs.regs 2#5 = c.K) (hz : c.U = 0#64 ∨ c.K = 0#64)
    (hCL : (P c.pl c.ex).CodeLoaded c.s0.mem) :
    Reach cpu (P c.pl c.ex) c.s0 (ErrOK c 0xffffffff#32) := by
  have hrun := c.hrun
  have hE := c.hE
  refine Reach.congr (state0 c hpc).symm ?_
  refine Reach.trans (entry c ((c.s0.regs.regs 1#5).truncate 32) c.s0.regs.regs c.s0.pstate c.s0.mem hCL
    ⟨hU, hK, rfl, fun i _ => rfl⟩) ?_
  rintro s ⟨r', ps', h | ⟨hU0, hK0, _⟩⟩
  · obtain ⟨_, rfl, hHi⟩ := h
    refine goR hE hrun hCL (k := 217) (by omega) _ (by decide) (ex_movn32 0#5 (by decide) 0#16) ?_
    intro r1 e1
    have hH1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 0#5 (by decide) _
    refine Reach.trans (exitB c r1 ps' c.s0.mem hCL hH1) ?_
    rintro s ⟨r2, rfl, h20, hH2⟩
    refine Reach.done ⟨r2, ps', rfl, ?_, hH2⟩
    rw [h20, e1, upd_same, tz]; decide
  · exfalso
    rcases hz with h | h
    · exact hU0 h
    · exact hK0 h

theorem bad_run (c : Ctx) (hpc : c.s0.pc = A c.pl 0) (hU : c.s0.regs.regs 0#5 = c.U)
    (hK : c.s0.regs.regs 2#5 = c.K) (hU0 : c.U ≠ 0#64) (hK0 : c.K ≠ 0#64)
    (h1 : (c.s0.regs.regs 1#5).truncate 32 ≠ 0x80#32) (h2 : (c.s0.regs.regs 1#5).truncate 32 ≠ 0xc0#32)
    (h3 : (c.s0.regs.regs 1#5).truncate 32 ≠ 0x100#32)
    (hCL : (P c.pl c.ex).CodeLoaded c.s0.mem) :
    Reach cpu (P c.pl c.ex) c.s0 (ErrOK c 0xfffffffe#32) := by
  have hrun := c.hrun
  have hE := c.hE
  refine Reach.congr (state0 c hpc).symm ?_
  refine Reach.trans (entry c ((c.s0.regs.regs 1#5).truncate 32) c.s0.regs.regs c.s0.pstate c.s0.mem hCL
    ⟨hU, hK, rfl, fun i _ => rfl⟩) ?_
  rintro s ⟨r', ps', h | ⟨_, _, h | h | h | h⟩⟩
  · exfalso
    rcases h.1 with h | h
    · exact hU0 h
    · exact hK0 h
  · exact absurd h.1 h1
  · exact absurd h.1 h2
  · exact absurd h.1 h3
  · obtain ⟨_, _, _, rfl, hHi⟩ := h
    refine goR hE hrun hCL (k := 235) (by omega) _ (by decide) (ex_movn32 0#5 (by decide) 1#16) ?_
    intro r1 e1
    have hH1 : Hi c.s0 r1 := by rw [e1]; exact Hi_upd hHi 0#5 (by decide) _
    refine Reach.trans (exitC c r1 ps' c.s0.mem hCL hH1) ?_
    rintro s ⟨r2, rfl, h20, hH2⟩
    refine Reach.done ⟨r2, ps', rfl, ?_, hH2⟩
    rw [h20, e1, upd_same, tz]; decide


def mkCtx (pl : Placement) (ex : String → Option (State → State)) (s0 : State) (hE : EnvOk pl ex)
    (hrun : s0.status = .Running) (ro : Bool) (uk : List (BitVec 8)) (Q : SepProp) (U K : BitVec 64) : Ctx where
  pl := pl
  ex := ex
  s0 := s0
  hE := hE
  hP := AesGcmAllFw.placeable hE
  hrun := hrun
  U := U
  K := K
  D := pl.ρ asym
  ro := ro
  uk := uk
  Q := Q

theorem pc_eq (pl : Placement) (s0 : State) (hpc : s0.pc = pl.base + BitVec.ofNat 64 F) :
    s0.pc = A pl 0 := by
  rw [hpc]; unfold A; simp

theorem key_ok : AesGcmDebianAll.publicOk "AES_set_encrypt_key" (fun _ _ => setKeyCSpec 0) := by
  refine AesGcmAllFw.publicOk_of F (by unfold opensslDebianAesGcmAllLib; decide +kernel)
    lookup_setkey (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  obtain ⟨ro, uk, ks⟩ := x
  simp only [setKeyCSpec] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hkl, hw, hks, hx0, hx2⟩, hpre⟩ := hpre
  rw [roData_eq pl] at hpre
  have hmem : (mkCtx pl ex s0 hE hrun ro uk (stackFrame s0 0 ∗ roRest pl ∗ R) (s0.readReg64 .x0)
      (s0.readReg64 .x2)).Mem s0.mem ks := by
    unfold Ctx.Mem Ctx.Rest mkCtx; dsimp only
    exact Satisfies.of_eq hpre (by ac_rfl)
  have hw2 : ((s0.regs.regs 1#5).truncate 32).toNat = 8 * uk.length := hw
  have hw' : (s0.regs.regs 1#5).truncate 32 = BitVec.ofNat 32 (8 * uk.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [hw2, BitVec.toNat_ofNat]
    have hkl' : uk.length = 16 ∨ uk.length = 24 ∨ uk.length = 32 := hkl
    have : 8 * uk.length < 2 ^ 32 := by rcases hkl' with h | h | h <;> omega
    exact (Nat.mod_eq_of_lt this).symm
  have hQ : (mkCtx pl ex s0 hE hrun ro uk (stackFrame s0 0 ∗ roRest pl ∗ R) (s0.readReg64 .x0)
      (s0.readReg64 .x2)).Q = stackFrame s0 0 ∗ roRest pl ∗ R := by dsimp only [mkCtx]
  exact Reach.mono (key_run (cpu := cpu) (mkCtx pl ex s0 hE hrun ro uk (stackFrame s0 0 ∗ roRest pl ∗ R) (s0.readReg64 .x0)
      (s0.readReg64 .x2)) ks rfl (pc_eq pl s0 hpc) rfl rfl hkl hw' hx0 hx2 hks hCL hmem)
    (key_done (mkCtx pl ex s0 hE hrun ro uk (stackFrame s0 0 ∗ roRest pl ∗ R) (s0.readReg64 .x0)
      (s0.readReg64 .x2)) R ks hkl rfl rfl rfl hQ)

theorem null_ok : AesGcmDebianAll.publicOk "AES_set_encrypt_key" (fun _ _ => setKeyNullSpecF 0) := by
  refine AesGcmAllFw.publicOk_of F (by unfold opensslDebianAesGcmAllLib; decide +kernel)
    lookup_setkey (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  simp only [setKeyNullSpecF] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hz, hpre⟩ := hpre
  refine Reach.trans (null_run (mkCtx pl ex s0 hE hrun true [] R (s0.readReg64 .x0) (s0.readReg64 .x2))
    (pc_eq pl s0 hpc) rfl rfl hz hCL) ?_
  rintro s ⟨r', ps', rfl, h0, hHi⟩
  refine Reach.done ?_
  refine AesGcmAllFw.done_of_mkS (s1 := s0) hrun rfl rfl (fun k h1 _ => hHi k (by omega)) (fun k _ _ => rfl) ?_
  have hw0 : (mkS s0 (s0.regs.regs 30#5) r' s0.sp ps' s0.mem s0.vregs.regs).readReg32 .x0 = 0xffffffff#32 := by
    show (r' 0#5).truncate 32 = _
    exact h0
  show s0.mem ⊨ (⌜_⌝ ∗ stackFrame s0 0) ∗ roData pl ∗ R
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨hw0, hpre⟩

theorem bad_ok : AesGcmDebianAll.publicOk "AES_set_encrypt_key" (fun _ _ => setKeyBadBitsSpecF 0) := by
  refine AesGcmAllFw.publicOk_of F (by unfold opensslDebianAesGcmAllLib; decide +kernel)
    lookup_setkey (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  simp only [setKeyBadBitsSpecF] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hx0, hx2, h1, h2, h3⟩, hpre⟩ := hpre
  refine Reach.trans (bad_run (mkCtx pl ex s0 hE hrun true [] R (s0.readReg64 .x0) (s0.readReg64 .x2))
    (pc_eq pl s0 hpc) rfl rfl hx0 hx2 h1 h2 h3 hCL) ?_
  rintro s ⟨r', ps', rfl, h0, hHi⟩
  refine Reach.done ?_
  refine AesGcmAllFw.done_of_mkS (s1 := s0) hrun rfl rfl (fun k h1 _ => hHi k (by omega)) (fun k _ _ => rfl) ?_
  have hw0 : (mkS s0 (s0.regs.regs 30#5) r' s0.sp ps' s0.mem s0.vregs.regs).readReg32 .x0 = 0xfffffffe#32 := by
    show (r' 0#5).truncate 32 = _
    exact h0
  show s0.mem ⊨ (⌜_⌝ ∗ stackFrame s0 0) ∗ roData pl ∗ R
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨hw0, hpre⟩

end AesGcmDebianAll.CaesSetKey

theorem AesGcmDebianAll.publicOk_AES_set_encrypt_key_dev :
    AesGcmDebianAll.publicOk "AES_set_encrypt_key" (fun _ _ => AesGcmDebianAll.setKeyCSpec 0) ∧
    AesGcmDebianAll.publicOk "AES_set_encrypt_key" (fun _ _ => AesGcmDebianAll.setKeyBadBitsSpecF 0) ∧
    AesGcmDebianAll.publicOk "AES_set_encrypt_key" (fun _ _ => AesGcmDebianAll.setKeyNullSpecF 0) :=
  ⟨AesGcmDebianAll.CaesSetKey.key_ok, AesGcmDebianAll.CaesSetKey.bad_ok, AesGcmDebianAll.CaesSetKey.null_ok⟩

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "AES_set_encrypt_key" (fun _ _ => setKeyCSpec 0) ∧
    publicOk "AES_set_encrypt_key" (fun _ _ => setKeyBadBitsSpecF 0) ∧
    publicOk "AES_set_encrypt_key" (fun _ _ => setKeyNullSpecF 0) := by
  apply AesGcmDebianAll.publicOk_AES_set_encrypt_key_dev <;> assumption

end
