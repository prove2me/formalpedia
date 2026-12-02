-- Prove2me | solution 1 for AesGcmDebianAll.internalOk_gcm_init_4bit
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:25:32.137079+00:00
-- url     : https://prove2.me/submissions/d957bdc7-b7b2-429f-94ec-eee6ac3a65bc

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Conv
import Mathlib.Data.List.Induction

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

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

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

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_and_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.logicalShift .W64 .AND (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, hd, hn, hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_extr (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (lsb : Nat) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) lsb) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n ++ r k) >>> (lsb % 64)).truncate 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd, hn, hk]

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

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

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
/-! # Instruction lemmas for the 4-bit GHASH functions of `gcm128.c` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_eor_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ^^^ shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, hd, hn, hk]

theorem ex_stp64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw1 : m.canWrite (r n + off) 8 = true) (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg, State.readReg]

theorem ex_movz64_sh (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (sh : Nat) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm sh) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64 <<< sh)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

end exec

theorem and1 (s : BitVec 64) : s &&& 1#64 = if s.getLsbD 0 = true then 1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases s.getLsbD 0 <;> decide

theorem sbfx_eval (d s : BitVec 64) : evalBitfield .W64 .SBFM d s 0 0 =
    (if s.getLsbD 0 = true then 0xffffffffffffffff#64 else 0#64) := by
  simp only [evalBitfield]
  simp
  rw [← BitVec.getLsbD_eq_getElem (by omega : 0 < 64), and1]
  cases s.getLsbD 0 <;> decide

end AesGcmDebianAll.C4

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.In

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

def words : List (BitVec 32) :=
  [0xd503233f#32, 0xa9be7bfd#32, 0xd2fc2006#32, 0x910003fd#32, 0xa9007c1f#32, 0xa90153f3#32, 0xa9400821#32, 0xa9080801#32, 0x93400043#32, 0x93c2042a#32, 0x8a060063#32, 0xca0a0051#32, 0xca410463#32, 0x93400144#32, 0x8a060084#32, 0xca030030#32, 0xca430484#32, 0x93ca0467#32, 0xca07014d#32, 0xca04006c#32, 0x934000e5#32, 0xca04003e#32, 0x8a0600a5#32, 0x93c70486#32, 0xca4404a5#32, 0xca0600e9#32, 0xca050088#32, 0xca05006e#32, 0xca08006b#32, 0xca06014f#32, 0xca050033#32, 0xca070054#32, 0xa9042803#32, 0xca090143#32, 0xca0f0052#32, 0xa9011805#32, 0xca060046#32, 0xca0d0045#32, 0xa9021c04#32, 0xca0e0027#32, 0xca0c0024#32, 0xa9032408#32, 0xca080028#32, 0xca090049#32, 0xca0b0021#32, 0xca030042#32, 0xa9053c0e#32, 0xa906340c#32, 0xa9070c0b#32, 0xa9091813#32, 0xa90a501e#32, 0xa94153f3#32, 0xa90b2408#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xa90c4410#32, 0xa90d4807#32, 0xa90e1404#32, 0xa90f0801#32, 0xd2800000#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800008#32, 0xd2800009#32, 0xd280000a#32, 0xd280000b#32, 0xd280000c#32, 0xd280000d#32, 0xd280000e#32, 0xd280000f#32, 0xd2800010#32, 0xd2800011#32, 0xd2800012#32, 0xd65f03c0#32, 0xd503201f#32]

abbrev F : Nat := 0xe200

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

theorem nr : ∀ k, k < 80 → opensslDebianAesGcmAllText.relocAt? (F + 4 * k) = none := by
  unfold F opensslDebianAesGcmAllText CodeBlock.relocAt?
  decide +kernel

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat) (hk : k < 80)
    (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F + 4 * k)) = some ins := by
  have hk' : k < words.length := hk
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F; omega, by unfold F; omega⟩ (nr k hk) hd

/-- `pc` at instruction `k` of the function. -/
def A (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

theorem A4 (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

/-- A step that may change the stack pointer and the memory; the code stays loaded. -/
theorem goS (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 80)
    {r r' : BitVec 5 → BitVec 64} {ps ps' : PState} {sp sp' : BitVec 64} {v v' : BitVec 5 → BitVec 128}
    {m' : Memory} {Q : State → Prop} (ins : Instr)
    (hd : words[k]?.bind decode = some ins)
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (A pl k) r sp ps m v) =
      mkS s0 (A pl k + 4#64) r' sp' ps' m' v')
    (h : (P pl ex).CodeLoaded m' → Reach cpu (P pl ex) (mkS s0 (A pl (k + 1)) r' sp' ps' m' v') Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (A pl k) r sp ps m v) Q := by
  refine Reach.mkC hrun hC (ft hE hC k hk ins hd) (fun hC' => ?_) hg
  rw [he] at hC' ⊢
  rw [A4]
  exact h hC'

end

end AesGcmDebianAll.C4.In

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

/-- one halving step of `X • Y` -/
def mulx (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ R else v >>> 1

theorem xl {w : Nat} (a b c : BitVec w) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

/-- partial sums of `X • Y` -/
def Asum (X Y : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | n + 1 => Asum X Y n ^^^ (if X.getMsbD n then mulx^[n] Y else 0)

theorem mul_fold (X : BitVec 128) (n : Nat) (z v : BitVec 128) :
    (List.foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      (if X.getMsbD i then zv.1 ^^^ zv.2 else zv.1,
       if zv.2.getLsbD 0 then (zv.2 >>> 1) ^^^ R else zv.2 >>> 1)) (z, v) (List.range n))
    = (z ^^^ (Asum X v n), mulx^[n] v) := by
  induction n generalizing z v with
  | zero => simp [Asum]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Function.iterate_succ_apply', Asum]
    refine Prod.ext ?_ rfl
    show (if X.getMsbD n = true then z ^^^ Asum X v n ^^^ mulx^[n] v else z ^^^ Asum X v n) = _
    split <;> simp [BitVec.xor_assoc]

theorem mul_eq_Asum (X Y : BitVec 128) : mul X Y = Asum X Y 128 := by
  unfold mul
  rw [mul_fold]
  simp

theorem Asum_xor (X X' Y : BitVec 128) (n : Nat) : Asum (X ^^^ X') Y n = Asum X Y n ^^^ Asum X' Y n := by
  induction n with
  | zero => simp [Asum]
  | succ n ih =>
    simp only [Asum, ih, BitVec.getMsbD_xor]
    cases X.getMsbD n <;> cases X'.getMsbD n <;> simp [BitVec.xor_assoc, xl, BitVec.xor_comm]

theorem Asum_succ (X Y : BitVec 128) (n : Nat) :
    Asum X Y (n + 1) = Asum X Y n ^^^ (if X.getMsbD n then mulx^[n] Y else 0) := rfl

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

theorem Asum_zero (Y : BitVec 128) (n : Nat) : Asum 0 Y n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Asum_succ, ih]; simp

theorem mul_zero_left (Y : BitVec 128) : mul 0 Y = 0 := by
  rw [mul_eq_Asum, Asum_zero]

theorem mul_xor_left (X X' Y : BitVec 128) : mul (X ^^^ X') Y = mul X Y ^^^ mul X' Y := by
  simp only [mul_eq_Asum, Asum_xor]

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

end AesGcmDebianAll

end
end

section
section
/-! # The values the 4-bit GHASH code computes, and the tables it reads -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

end AesGcmDebianAll.C4

end
end

section
section
/-! # `gcm_init_4bit`: the table by halving -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.In

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D AesGcmDebianAll.C4

def sb (b : BitVec 64) : BitVec 64 := if b.getLsbD 0 = true then 0xffffffffffffffff#64 else 0#64
def hvA (a b : BitVec 64) : BitVec 64 := (sb b &&& 0xe100000000000000#64) ^^^ (a >>> 1)
def hvB (a b : BitVec 64) : BitVec 64 := ((a ++ b) >>> 1).truncate 64

theorem halves_mulx (v : BitVec 128) :
    ((mulx v).extractLsb' 64 64, (mulx v).extractLsb' 0 64) =
      (hvA (v.extractLsb' 64 64) (v.extractLsb' 0 64), hvB (v.extractLsb' 64 64) (v.extractLsb' 0 64)) := by
  have hR : R = 0xe100000000000000#128 <<< 64 := by decide
  by_cases hb : v[0] = true
  all_goals
    refine Prod.ext ?_ ?_
    all_goals
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [mulx, hb, hvA, hvB, sb, hR, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
      have hi' : i < 64 := hi
      interval_cases i <;> simp <;> (try rw [BitVec.getElem_append]) <;> simp [BitVec.getElem_extractLsb']

theorem msb_single (j n : Nat) (hj : j < 128) (hn : n < 128) :
    (1#128 <<< (127 - j)).getMsbD n = decide (n = j) := by
  simp [BitVec.getMsbD_shiftLeft, hn]
  omega

theorem Asum_single (j : Nat) (hj : j < 128) (Y : BitVec 128) :
    ∀ n, n ≤ 128 → Asum (1#128 <<< (127 - j)) Y n = if j < n then mulx^[j] Y else 0 := by
  intro n
  induction n with
  | zero => intro _; simp [Asum]
  | succ n ih =>
    intro hn
    rw [Asum_succ, ih (by omega), msb_single j n hj (by omega)]
    by_cases h1 : n = j
    · subst h1; simp
    · by_cases h2 : j < n
      · simp [h1, h2, show j < n + 1 by omega]
      · simp [h1, h2, show ¬ j < n + 1 by omega]

theorem mul_one_hot (j : Nat) (hj : j < 128) (Y : BitVec 128) :
    mul (1#128 <<< (127 - j)) Y = mulx^[j] Y := by
  rw [mul_eq_Asum, Asum_single j hj Y 128 (le_refl _), if_pos hj]

theorem mul_8 (H : BitVec 128) : mul (BitVec.ofNat 128 8 <<< 124) H = H := by
  have := mul_one_hot 0 (by omega) H
  rw [show BitVec.ofNat 128 8 <<< 124 = 1#128 <<< (127 - 0) by decide]
  simpa using this

theorem mul_4 (H : BitVec 128) : mul (BitVec.ofNat 128 4 <<< 124) H = mulx H := by
  have := mul_one_hot 1 (by omega) H
  rw [show BitVec.ofNat 128 4 <<< 124 = 1#128 <<< (127 - 1) by decide]
  simpa using this

theorem mul_2 (H : BitVec 128) : mul (BitVec.ofNat 128 2 <<< 124) H = mulx (mulx H) := by
  have := mul_one_hot 2 (by omega) H
  rw [show BitVec.ofNat 128 2 <<< 124 = 1#128 <<< (127 - 2) by decide]
  simpa using this

theorem mul_1 (H : BitVec 128) : mul (BitVec.ofNat 128 1 <<< 124) H = mulx (mulx (mulx H)) := by
  have := mul_one_hot 3 (by omega) H
  rw [show BitVec.ofNat 128 1 <<< 124 = 1#128 <<< (127 - 3) by decide]
  simpa using this

def hv (p : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 := (hvA p.1 p.2, hvB p.1 p.2)
def hx (p q : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 := (p.1 ^^^ q.1, p.2 ^^^ q.2)

theorem table4_8 (H : BitVec 128) : table4 H 8 = (H.extractLsb' 64 64, H.extractLsb' 0 64) := by
  unfold table4; rw [mul_8]
theorem table4_4 (H : BitVec 128) : table4 H 4 = hv (table4 H 8) := by
  unfold table4; rw [mul_8, mul_4]; exact halves_mulx H
theorem table4_2 (H : BitVec 128) : table4 H 2 = hv (table4 H 4) := by
  unfold table4; rw [mul_4, mul_2]; exact halves_mulx (mulx H)
theorem table4_1 (H : BitVec 128) : table4 H 1 = hv (table4 H 2) := by
  unfold table4; rw [mul_2, mul_1]; exact halves_mulx (mulx (mulx H))
theorem table4_0 (H : BitVec 128) : table4 H 0 = (0#64, 0#64) := by
  unfold table4
  dsimp only
  rw [show BitVec.ofNat 128 0 <<< 124 = (0 : BitVec 128) by decide, mul_zero_left]
  simp

theorem table4_xor (H : BitVec 128) (i j k : Nat)
    (h : BitVec.ofNat 128 i <<< 124 ^^^ BitVec.ofNat 128 j <<< 124 = BitVec.ofNat 128 k <<< 124) :
    table4 H k = hx (table4 H i) (table4 H j) := by
  unfold table4 hx
  rw [← h, mul_xor_left]
  refine Prod.ext ?_ ?_ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi) <;>
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi]

end AesGcmDebianAll.C4.In

end
end

section
section
/-! # `gcm_init_4bit`: separation-logic bookkeeping -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.In

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

theorem eq_unpack64 : ∀ (l : List (BitVec 8)), l.length = 8 → ∃ v : BitVec 64, l = unpack64 v := by
  intro l hl
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      interval_cases i <;> simp

def Cells (a w0 w1 w2 w3 : BitVec 64) : SepProp :=
  (a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3)

theorem cells_bytes (a w0 w1 w2 w3 : BitVec 64) :
    Cells a w0 w1 w2 w3 = (a ↦ₛ (unpack64 w0 ++ (unpack64 w1 ++ (unpack64 w2 ++ unpack64 w3)))) := by
  have e1 : a + BitVec.ofNat 64 8 = a + 8#64 := rfl
  have e2 : a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 := by bv_omega
  have e3 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by bv_omega
  simp only [Cells, pointsTo64_eq_bytes, pointsToBytes_append, unpack64_length, e1, e2, e3]

theorem region_cells (a : BitVec 64) :
    memRegion a 32 ⊢ ∃∗ w0, ∃∗ w1, ∃∗ w2, ∃∗ w3, Cells a w0 w1 w2 w3 := by
  intro h hh
  obtain ⟨bs, hb⟩ := SepProp.holds_sepExists_iff.mp (memRegion_entails_bytes a 32 (by norm_num) h hh)
  rw [pure_sepConj_holds] at hb
  obtain ⟨hl, hb⟩ := hb
  obtain ⟨w0, e0⟩ := eq_unpack64 (bs.take 8) (by simp [hl])
  obtain ⟨w1, e1⟩ := eq_unpack64 ((bs.drop 8).take 8) (by simp [hl])
  obtain ⟨w2, e2⟩ := eq_unpack64 ((bs.drop 16).take 8) (by simp [hl])
  obtain ⟨w3, e3⟩ := eq_unpack64 (bs.drop 24) (by simp [hl])
  refine SepProp.holds_sepExists_iff.mpr ⟨w0, SepProp.holds_sepExists_iff.mpr ⟨w1,
    SepProp.holds_sepExists_iff.mpr ⟨w2, SepProp.holds_sepExists_iff.mpr ⟨w3, ?_⟩⟩⟩⟩
  have e : bs = unpack64 w0 ++ (unpack64 w1 ++ (unpack64 w2 ++ unpack64 w3)) := by
    rw [← e0, ← e1, ← e2, ← e3]
    have s1 : (bs.drop 16).take 8 ++ bs.drop 24 = bs.drop 16 := by
      rw [show bs.drop 24 = (bs.drop 16).drop 8 by rw [List.drop_drop], List.take_append_drop]
    have s2 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := by
      rw [show bs.drop 16 = (bs.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop]
    rw [s1, s2, List.take_append_drop]
  rw [cells_bytes, ← e]
  exact hb

theorem cells_region (a w0 w1 w2 w3 : BitVec 64) : Cells a w0 w1 w2 w3 ⊢ memRegion a 32 := by
  rw [cells_bytes]
  exact bytes_entails_memRegion a _



theorem flat_length (ws : List (BitVec 64)) : (ws.flatMap unpack64).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.flatMap_cons, ih]; omega

theorem splice_append_left (A R new : List (BitVec 8)) (o : Nat) :
    splice (A ++ R) (A.length + o) new = A ++ splice R o new := by
  unfold splice
  rw [List.take_append, List.drop_append, List.take_of_length_le (by omega),
    List.drop_eq_nil_of_le (by omega)]
  simp only [Nat.add_sub_cancel_left, List.nil_append, List.append_assoc]
  rw [show A.length + o + new.length - A.length = o + new.length by omega]

theorem splice_flat (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) (v : BitVec 64) :
    splice (ws.flatMap unpack64) (8 * j) (unpack64 v) = ((ws.set j v).flatMap unpack64) := by
  induction ws generalizing j with
  | nil => simp at hj
  | cons w ws ih =>
    rcases j with _ | j
    · simp only [List.flatMap_cons, Nat.mul_zero, List.set_cons_zero]
      unfold splice
      simp [List.drop_left' (unpack64_length w)]
    · simp only [List.flatMap_cons, List.set_cons_succ]
      rw [show 8 * (j + 1) = (unpack64 w).length + 8 * j by simp; omega, splice_append_left]
      rw [ih j (by simpa using hj)]

theorem bytes_words : ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 8 * n →
    ∃ ws : List (BitVec 64), ws.length = n ∧ bs = ws.flatMap unpack64 := by
  intro n
  induction n with
  | zero => intro bs h; exact ⟨[], rfl, by simpa using h⟩
  | succ n ih =>
    intro bs h
    obtain ⟨w, hw⟩ := eq_unpack64 (bs.take 8) (by simp; omega)
    obtain ⟨ws, hws, hbs⟩ := ih (bs.drop 8) (by simp; omega)
    refine ⟨w :: ws, by simp [hws], ?_⟩
    simp only [List.flatMap_cons]
    rw [← hw, ← hbs, List.take_append_drop]

/-- The invariant of the run: the table buffer as 32 words, the four stack cells, the rest. -/
def IV (X0 S0 : BitVec 64) (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F : SepProp) : SepProp :=
  ⌜ws.length = 32⌝ ∗ (X0 ↦ₛ ws.flatMap unpack64) ∗ Cells S0 w0 w1 w2 w3 ∗ F

theorem IV_hstp {m : Memory} {X0 S0 : BitVec 64} {ws : List (BitVec 64)} {w0 w1 w2 w3 : BitVec 64}
    {F : SepProp} (hs : m ⊨ IV X0 S0 ws w0 w1 w2 w3 F) (j : Nat) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * j)) (h : j + 2 ≤ 32) (x y : BitVec 64) :
    m.canWrite (X0 + off) 8 = true ∧ m.canWrite (X0 + off + 8#64) 8 = true ∧
      (m.write64 (X0 + off) x).write64 (X0 + off + 8#64) y ⊨
        IV X0 S0 ((ws.set j x).set (j + 1) y) w0 w1 w2 w3 F := by
  unfold IV at hs
  rw [sat_pure_sep] at hs
  obtain ⟨hl, hs⟩ := hs
  have hfl : (ws.flatMap unpack64).length = 256 := by rw [flat_length, hl]
  have hs' : m ⊨ (X0 ↦ₛ ws.flatMap unpack64) ∗ (Cells S0 w0 w1 w2 w3 ∗ F) :=
    Satisfies.of_eq hs (by simp only [sepConj_assoc])
  have a1 := sat_write64' hs' (8 * j) (by omega) x
  rw [splice_flat ws j (by omega) x] at a1
  have a1' : m.write64 (X0 + BitVec.ofNat 64 (8 * j)) x ⊨
      (X0 ↦ₛ (ws.set j x).flatMap unpack64) ∗ (Cells S0 w0 w1 w2 w3 ∗ F) := a1.2
  have a2 := sat_write64' a1' (8 * j + 8) (by rw [flat_length]; simp [hl]; omega) y
  rw [show 8 * j + 8 = 8 * (j + 1) by omega, splice_flat (ws.set j x) (j + 1) (by simp [hl]; omega) y] at a2
  have b2 := sat_write64' hs' (8 * (j + 1)) (by omega) y
  have e1 : X0 + off = X0 + BitVec.ofNat 64 (8 * j) := by rw [hoff]
  have e2 : X0 + off + 8#64 = X0 + BitVec.ofNat 64 (8 * (j + 1)) := by rw [hoff]; bv_omega
  rw [e2, e1]
  refine ⟨a1.1, b2.1, ?_⟩
  unfold IV
  rw [sat_pure_sep]
  refine ⟨by simp [hl], ?_⟩
  exact Satisfies.of_eq a2.2 (by simp only [sepConj_assoc])

theorem sat_stp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      (m.write64 a x).write64 b y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat64_read h).2.2, (sat64_read h2).2.2, ?_⟩
  have h3 := sat64_write h x
  have h4 := sat64_write (Satisfies.of_eq h3 (Q := (b ↦₆₄ w) ∗ ((a ↦₆₄ x) ∗ F)) (by ac_rfl)) y
  exact Satisfies.of_eq h4 (by ac_rfl)

theorem sat_ldp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) :
    m.canRead a 8 = true ∧ m.canRead b 8 = true ∧ m.read64 a = u ∧ m.read64 b = w := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  exact ⟨(sat64_read h).2.1, (sat64_read h2).2.1, (sat64_read h).1, (sat64_read h2).1⟩


theorem IV_stk01 {m : Memory} {X0 S0 : BitVec 64} {ws : List (BitVec 64)} {w0 w1 w2 w3 : BitVec 64}
    {F : SepProp} (hs : m ⊨ IV X0 S0 ws w0 w1 w2 w3 F) (x y : BitVec 64) :
    m.canWrite S0 8 = true ∧ m.canWrite (S0 + 8#64) 8 = true ∧
      (m.write64 S0 x).write64 (S0 + 8#64) y ⊨ IV X0 S0 ws x y w2 w3 F := by
  unfold IV Cells at hs ⊢
  rw [sat_pure_sep] at hs ⊢
  obtain ⟨hl, hs⟩ := hs
  have h1 : m ⊨ (S0 ↦₆₄ w0) ∗ ((S0 + 8#64) ↦₆₄ w1) ∗
      ((X0 ↦ₛ ws.flatMap unpack64) ∗ ((S0 + 16#64) ↦₆₄ w2) ∗ ((S0 + 24#64) ↦₆₄ w3) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  have := sat_stp h1 x y
  refine ⟨this.1, this.2.1, hl, Satisfies.of_eq this.2.2 (by ac_rfl)⟩

theorem IV_stk23 {m : Memory} {X0 S0 : BitVec 64} {ws : List (BitVec 64)} {w0 w1 w2 w3 : BitVec 64}
    {F : SepProp} (hs : m ⊨ IV X0 S0 ws w0 w1 w2 w3 F) (x y : BitVec 64) :
    m.canWrite (S0 + 0x10#64) 8 = true ∧ m.canWrite (S0 + 0x10#64 + 8#64) 8 = true ∧
      (m.write64 (S0 + 0x10#64) x).write64 (S0 + 0x10#64 + 8#64) y ⊨ IV X0 S0 ws w0 w1 x y F := by
  have e1 : S0 + 0x10#64 = S0 + 16#64 := rfl
  have e2 : S0 + 0x10#64 + 8#64 = S0 + 24#64 := by bv_omega
  rw [e2, e1]
  unfold IV Cells at hs ⊢
  rw [sat_pure_sep] at hs ⊢
  obtain ⟨hl, hs⟩ := hs
  have h1 : m ⊨ ((S0 + 16#64) ↦₆₄ w2) ∗ ((S0 + 24#64) ↦₆₄ w3) ∗
      ((X0 ↦ₛ ws.flatMap unpack64) ∗ (S0 ↦₆₄ w0) ∗ ((S0 + 8#64) ↦₆₄ w1) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  have := sat_stp h1 x y
  refine ⟨this.1, this.2.1, hl, Satisfies.of_eq this.2.2 (by ac_rfl)⟩

theorem IV_ld01 {m : Memory} {X0 S0 : BitVec 64} {ws : List (BitVec 64)} {w0 w1 w2 w3 : BitVec 64}
    {F : SepProp} (hs : m ⊨ IV X0 S0 ws w0 w1 w2 w3 F) :
    m.canRead S0 8 = true ∧ m.canRead (S0 + 8#64) 8 = true ∧ m.read64 S0 = w0 ∧
      m.read64 (S0 + 8#64) = w1 := by
  unfold IV Cells at hs
  rw [sat_pure_sep] at hs
  obtain ⟨hl, hs⟩ := hs
  have h1 : m ⊨ (S0 ↦₆₄ w0) ∗ ((S0 + 8#64) ↦₆₄ w1) ∗
      ((X0 ↦ₛ ws.flatMap unpack64) ∗ ((S0 + 16#64) ↦₆₄ w2) ∗ ((S0 + 24#64) ↦₆₄ w3) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  exact sat_ldp h1

theorem IV_ld23 {m : Memory} {X0 S0 : BitVec 64} {ws : List (BitVec 64)} {w0 w1 w2 w3 : BitVec 64}
    {F : SepProp} (hs : m ⊨ IV X0 S0 ws w0 w1 w2 w3 F) :
    m.canRead (S0 + 0x10#64) 8 = true ∧ m.canRead (S0 + 0x10#64 + 8#64) 8 = true ∧
      m.read64 (S0 + 0x10#64) = w2 ∧ m.read64 (S0 + 0x10#64 + 8#64) = w3 := by
  have e1 : S0 + 0x10#64 = S0 + 16#64 := rfl
  have e2 : S0 + 0x10#64 + 8#64 = S0 + 24#64 := by bv_omega
  rw [e2, e1]
  unfold IV Cells at hs
  rw [sat_pure_sep] at hs
  obtain ⟨hl, hs⟩ := hs
  have h1 : m ⊨ ((S0 + 16#64) ↦₆₄ w2) ∗ ((S0 + 24#64) ↦₆₄ w3) ∗
      ((X0 ↦ₛ ws.flatMap unpack64) ∗ (S0 ↦₆₄ w0) ∗ ((S0 + 8#64) ↦₆₄ w1) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  exact sat_ldp h1

end AesGcmDebianAll.C4.In

end
end

section
section
/-! # `gcm_init_4bit`: the run -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.In

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D AesGcmDebianAll.C4

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_stp_pre_c (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) (x y : BitVec 64) (hx : r a = x) (hy : r b = y) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps ((m.write64 (sp + off) x).write64 (sp + off + 8#64) y) v := by
  rw [ex_stp64_pre_sp a b ha hb off hal hw1 hw2, hx, hy]

theorem ex_stp_sp_c (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) (x y : BitVec 64) (hx : r a = x) (hy : r b = y) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) x).write64 (sp + off + 8#64) y) v := by
  rw [ex_stp64_sp a b ha hb off hal hw1 hw2, hx, hy]

theorem ex_stp_gpr_c (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (X : BitVec 64) (hX : r n = X) (hw1 : m.canWrite (X + off) 8 = true)
    (hw2 : m.canWrite (X + off + 8#64) 8 = true) (x y : BitVec 64) (hx : r a = x) (hy : r b = y) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (X + off) x).write64 (X + off + 8#64) y) v := by
  subst hX
  rw [ex_stp64_gpr a b n ha hb hn off hw1 hw2, hx, hy]

theorem ex_stp_xzr_c (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64) (X : BitVec 64) (hX : r n = X)
    (hw1 : m.canWrite (X + off) 8 = true) (hw2 : m.canWrite (X + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (X + off) 0#64).write64 (X + off + 8#64) 0#64) v := by
  subst hX
  rw [ex_stp64_xzr n hn off hw1 hw2]

theorem ex_ldp_gpr_c (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (X : BitVec 64) (hX : r n = X) (hr1 : m.canRead (X + off) 8 = true)
    (hr2 : m.canRead (X + off + 8#64) 8 = true) (x y : BitVec 64) (hx : m.read64 (X + off) = x)
    (hy : m.read64 (X + off + 8#64) = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a x) b y) sp ps m v := by
  subst hX
  rw [ex_ldp64_gpr a b n ha hb hn off hr1 hr2, hx, hy]

theorem ex_ldp_sp_c (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead (sp + off) 8 = true)
    (hr2 : m.canRead (sp + off + 8#64) 8 = true) (x y : BitVec 64) (hx : m.read64 (sp + off) = x)
    (hy : m.read64 (sp + off + 8#64) = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a x) b y) sp ps m v := by
  rw [ex_ldp64_sp a b ha hb off hal hr1 hr2, hx, hy]

theorem ex_ldp_post_c (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) (x y : BitVec 64) (hx : m.read64 sp = x)
    (hy : m.read64 (sp + 8#64) = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a x) b y) (sp + off) ps m v := by
  rw [ex_ldp64_post_sp a b ha hb off hal hr1 hr2, hx, hy]

end exec

theorem read64_eq_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (w : BitVec 64)
    (e : ∀ j (hj : j < 8), bs[off + j]'(by omega) = w.extractLsb' (8 * j) 8) :
    m.read64 (a + BitVec.ofNat 64 off) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 8 := by omega
  have h1 := read64_of h off hn (i / 8) hj
  rw [e (i / 8) hj] at h1
  have h2 := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) h1
  simp only [BitVec.getLsbD_extractLsb'] at h2
  have h3 : i % 8 < 8 := by omega
  have h4 : 8 * (i / 8) + i % 8 = i := by omega
  simp only [h3, decide_true, Bool.true_and, h4] at h2
  exact h2

theorem IV_ldH {m : Memory} {X0 S0 X1 : BitVec 64} {ws : List (BitVec 64)} {w0 w1 w2 w3 : BitVec 64}
    {F' : SepProp} {ro : Bool} {H : BitVec 128}
    (hs : m ⊨ IV X0 S0 ws w0 w1 w2 w3 (bytesIn ro X1 (hNative H) ∗ F')) :
    m.canRead (X1 + 0#64) 8 = true ∧ m.canRead (X1 + 0#64 + 8#64) 8 = true ∧
      m.read64 (X1 + 0#64) = H.extractLsb' 64 64 ∧ m.read64 (X1 + 0#64 + 8#64) = H.extractLsb' 0 64 := by
  unfold IV at hs
  rw [sat_pure_sep] at hs
  obtain ⟨hl, hs⟩ := hs
  have hR : Readable m X1 (hNative H) := readable_of_bytesIn (ro := ro)
    (F := (X0 ↦ₛ ws.flatMap unpack64) ∗ Cells S0 w0 w1 w2 w3 ∗ F') (Satisfies.of_eq hs (by ac_rfl))
  have hlen : (hNative H).length = 16 := by simp [hNative, leBytes]
  refine ⟨canRead_slice hR 0 8 (by omega), ?_, ?_, ?_⟩
  · have := canRead_slice hR 8 8 (by omega)
    simpa [BitVec.add_zero] using this
  · have := read64_eq_of hR 0 (by omega) (H.extractLsb' 64 64) (by
      intro j hj
      simp [hNative, leBytes, List.getElem_append_left, hj])
    simpa using this
  · have := read64_eq_of hR 8 (by omega) (H.extractLsb' 0 64) (by
      intro j hj
      simp [hNative, leBytes, List.getElem_append_right, hj])
    simpa [BitVec.add_zero] using this

end AesGcmDebianAll.C4.In

end
end

section
section
/-! # `gcm_init_4bit`: the run lemma, in chunks -/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmDebianAll.C4.In

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D AesGcmDebianAll.C4

theorem sbfx_sb (d s : BitVec 64) : evalBitfield .W64 .SBFM d s 0 0 = sb s := by
  rw [sbfx_eval]; rfl

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem init_c0 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws w0 w1 w2 w3 (bytesIn ro X1 (hNative H) ∗ F'))
    (h0 : R 0#5 = X0) (h1 : R 1#5 = X1)
    {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r' i = R i) → r' 0#5 = X0 →
      r' 1#5 = a0 →
      r' 2#5 = b0 →
      r' 6#5 = 0xe100000000000000#64 →
      (P pl ex).CodeLoaded m' →
      m' ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (((((ws).set 0 (0#64)).set 1 (0#64)).set 16 (a0)).set 17 (b0)) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F') →
      Reach cpu (P pl ex) (mkS s0 (A pl 8) r' (s0.sp + 0xffffffffffffffe0#64) ps m' s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 0) R s0.sp ps m s0.vregs.regs) Q := by
  -- 0
  refine goS hE hrun hC (k := 0) (by omega) _ (by decide) (ex_hint 0x19#7) (fun hC => ?_)
  -- 1
  refine goS hE hrun hC (k := 1) (by omega) _ (by decide) (ex_stp_pre_c 29#5 30#5 (by decide) (by decide) 0xffffffffffffffe0#64 hal (IV_stk01 hs (R 29#5) (R 30#5)).1 (IV_stk01 hs (R 29#5) (R 30#5)).2.1 _ _ rfl rfl) (fun hC => ?_)
  replace hs := (IV_stk01 hs (R 29#5) (R 30#5)).2.2
  -- 2
  refine goS hE hrun hC (k := 2) (by omega) _ (by decide) (ex_movz64_sh 6#5 (by decide) 0xe100#16 48) (fun hC => ?_)
  -- 3
  refine goS hE hrun hC (k := 3) (by omega) _ (by decide) (ex_add_gpr_sp 29#5 (by decide) 0#12) (fun hC => ?_)
  have hh4 := IV_hstp hs 0 0#64 (by decide) (by omega) 0#64 0#64
  -- 4
  refine goS hE hrun hC (k := 4) (by omega) _ (by decide) (ex_stp_xzr_c 0#5 (by decide) 0#64 X0 (by simp [upd, h0]) hh4.1 hh4.2.1) (fun hC => ?_)
  replace hs := hh4.2.2
  -- 5
  refine goS hE hrun hC (k := 5) (by omega) _ (by decide) (ex_stp_sp_c 19#5 20#5 (by decide) (by decide) 0x10#64 hal2 (IV_stk23 hs (R 19#5) (R 20#5)).1 (IV_stk23 hs (R 19#5) (R 20#5)).2.1 (R 19#5) (R 20#5) (by simp [upd]) (by simp [upd])) (fun hC => ?_)
  replace hs := (IV_stk23 hs (R 19#5) (R 20#5)).2.2
  -- 6
  refine goS hE hrun hC (k := 6) (by omega) _ (by decide) (ex_ldp_gpr_c 1#5 2#5 1#5 (by decide) (by decide) (by decide) 0#64 X1 (by simp [upd, h1]) (IV_ldH hs).1 (IV_ldH hs).2.1 a0 b0 (by rw [ha0]; exact (IV_ldH hs).2.2.1) (by rw [hb0]; exact (IV_ldH hs).2.2.2)) (fun hC => ?_)
  have hh7 := IV_hstp hs 16 128#64 (by decide) (by omega) (a0) (b0)
  -- 7
  refine goS hE hrun hC (k := 7) (by omega) _ (by decide) (ex_stp_gpr_c 1#5 2#5 0#5 (by decide) (by decide) (by decide) 128#64 X0 (by simp [upd, h0]) hh7.1 hh7.2.1 (a0) (b0) (by simp [upd]) (by simp [upd])) (fun hC => ?_)
  replace hs := hh7.2.2
  exact k _ _ (by intro i hi hi'; have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := (by rintro d hd rfl; omega); simp [upd, hne 1#5 (by decide), hne 2#5 (by decide), hne 6#5 (by decide), hne 29#5 (by decide)]) (by simp [upd, h0]) (by simp [upd, h0, h1, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, h1, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, h1, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) hC hs

theorem init_c1 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (r : BitVec 5 → BitVec 64) (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (h0 : r 0#5 = X0)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F'))
    (f1 : r 1#5 = a0)
    (f2 : r 2#5 = b0)
    (f6 : r 6#5 = 0xe100000000000000#64)
    {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r' i = R i) → r' 0#5 = X0 →
      r' 1#5 = a0 →
      r' 2#5 = b0 →
      r' 3#5 = A1 →
      r' 4#5 = sb B1 &&& 0xe100000000000000#64 →
      r' 6#5 = 0xe100000000000000#64 →
      r' 10#5 = B1 →
      r' 16#5 = a0 ^^^ A1 →
      r' 17#5 = b0 ^^^ B1 →
      (P pl ex).CodeLoaded m' →
      m' ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (ws) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F') →
      Reach cpu (P pl ex) (mkS s0 (A pl 16) r' (s0.sp + 0xffffffffffffffe0#64) ps m' s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 8) r (s0.sp + 0xffffffffffffffe0#64) ps m s0.vregs.regs) Q := by
  -- 8
  refine goS hE hrun hC (k := 8) (by omega) _ (by decide) (ex_bitfield .SBFM 3#5 2#5 (by decide) (by decide) 0 0) (fun hC => ?_)
  -- 9
  refine goS hE hrun hC (k := 9) (by omega) _ (by decide) (ex_extr 10#5 1#5 2#5 (by decide) (by decide) (by decide) 1) (fun hC => ?_)
  -- 10
  refine goS hE hrun hC (k := 10) (by omega) _ (by decide) (ex_and_shift 3#5 3#5 6#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 11
  refine goS hE hrun hC (k := 11) (by omega) _ (by decide) (ex_eor_shift 17#5 2#5 10#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 12
  refine goS hE hrun hC (k := 12) (by omega) _ (by decide) (ex_eor_shift 3#5 3#5 1#5 (by decide) (by decide) (by decide) .LSR 1) (fun hC => ?_)
  -- 13
  refine goS hE hrun hC (k := 13) (by omega) _ (by decide) (ex_bitfield .SBFM 4#5 10#5 (by decide) (by decide) 0 0) (fun hC => ?_)
  -- 14
  refine goS hE hrun hC (k := 14) (by omega) _ (by decide) (ex_and_shift 4#5 4#5 6#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 15
  refine goS hE hrun hC (k := 15) (by omega) _ (by decide) (ex_eor_shift 16#5 1#5 3#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  exact k _ _ (by intro i hi hi'; have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := (by rintro d hd rfl; omega); simp [upd, hne 3#5 (by decide), hne 4#5 (by decide), hne 10#5 (by decide), hne 16#5 (by decide), hne 17#5 (by decide), hfr i hi hi']) (by simp [upd, h0]) (by simp [upd, h0, f1, f2, f6, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f6, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f6, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f6, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f6, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f6, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f6, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f6, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) hC hs

theorem init_c2 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (r : BitVec 5 → BitVec 64) (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (h0 : r 0#5 = X0)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F'))
    (f1 : r 1#5 = a0)
    (f2 : r 2#5 = b0)
    (f3 : r 3#5 = A1)
    (f4 : r 4#5 = sb B1 &&& 0xe100000000000000#64)
    (f6 : r 6#5 = 0xe100000000000000#64)
    (f10 : r 10#5 = B1)
    (f16 : r 16#5 = a0 ^^^ A1)
    (f17 : r 17#5 = b0 ^^^ B1)
    {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r' i = R i) → r' 0#5 = X0 →
      r' 1#5 = a0 →
      r' 2#5 = b0 →
      r' 3#5 = A1 →
      r' 4#5 = A2 →
      r' 5#5 = sb B2 &&& 0xe100000000000000#64 →
      r' 6#5 = B3 →
      r' 7#5 = B2 →
      r' 10#5 = B1 →
      r' 12#5 = A1 ^^^ A2 →
      r' 13#5 = B1 ^^^ B2 →
      r' 16#5 = a0 ^^^ A1 →
      r' 17#5 = b0 ^^^ B1 →
      r' 30#5 = a0 ^^^ A2 →
      (P pl ex).CodeLoaded m' →
      m' ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (ws) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F') →
      Reach cpu (P pl ex) (mkS s0 (A pl 24) r' (s0.sp + 0xffffffffffffffe0#64) ps m' s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 16) r (s0.sp + 0xffffffffffffffe0#64) ps m s0.vregs.regs) Q := by
  -- 16
  refine goS hE hrun hC (k := 16) (by omega) _ (by decide) (ex_eor_shift 4#5 4#5 3#5 (by decide) (by decide) (by decide) .LSR 1) (fun hC => ?_)
  -- 17
  refine goS hE hrun hC (k := 17) (by omega) _ (by decide) (ex_extr 7#5 3#5 10#5 (by decide) (by decide) (by decide) 1) (fun hC => ?_)
  -- 18
  refine goS hE hrun hC (k := 18) (by omega) _ (by decide) (ex_eor_shift 13#5 10#5 7#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 19
  refine goS hE hrun hC (k := 19) (by omega) _ (by decide) (ex_eor_shift 12#5 3#5 4#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 20
  refine goS hE hrun hC (k := 20) (by omega) _ (by decide) (ex_bitfield .SBFM 5#5 7#5 (by decide) (by decide) 0 0) (fun hC => ?_)
  -- 21
  refine goS hE hrun hC (k := 21) (by omega) _ (by decide) (ex_eor_shift 30#5 1#5 4#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 22
  refine goS hE hrun hC (k := 22) (by omega) _ (by decide) (ex_and_shift 5#5 5#5 6#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 23
  refine goS hE hrun hC (k := 23) (by omega) _ (by decide) (ex_extr 6#5 4#5 7#5 (by decide) (by decide) (by decide) 1) (fun hC => ?_)
  exact k _ _ (by intro i hi hi'; have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := (by rintro d hd rfl; omega); simp [upd, hne 4#5 (by decide), hne 5#5 (by decide), hne 6#5 (by decide), hne 7#5 (by decide), hne 12#5 (by decide), hne 13#5 (by decide), hne 30#5 (by decide), hfr i hi hi']) (by simp [upd, h0]) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f6, f10, f16, f17, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) hC hs

theorem init_c3 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (r : BitVec 5 → BitVec 64) (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (h0 : r 0#5 = X0)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F'))
    (f1 : r 1#5 = a0)
    (f2 : r 2#5 = b0)
    (f3 : r 3#5 = A1)
    (f4 : r 4#5 = A2)
    (f5 : r 5#5 = sb B2 &&& 0xe100000000000000#64)
    (f6 : r 6#5 = B3)
    (f7 : r 7#5 = B2)
    (f10 : r 10#5 = B1)
    (f12 : r 12#5 = A1 ^^^ A2)
    (f13 : r 13#5 = B1 ^^^ B2)
    (f16 : r 16#5 = a0 ^^^ A1)
    (f17 : r 17#5 = b0 ^^^ B1)
    (f30 : r 30#5 = a0 ^^^ A2)
    {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r' i = R i) → r' 0#5 = X0 →
      r' 1#5 = a0 →
      r' 2#5 = b0 →
      r' 3#5 = A1 →
      r' 4#5 = A2 →
      r' 5#5 = A3 →
      r' 6#5 = B3 →
      r' 7#5 = B2 →
      r' 8#5 = A2 ^^^ A3 →
      r' 9#5 = B2 ^^^ B3 →
      r' 10#5 = B1 →
      r' 11#5 = A1 ^^^ A2 ^^^ A3 →
      r' 12#5 = A1 ^^^ A2 →
      r' 13#5 = B1 ^^^ B2 →
      r' 14#5 = A1 ^^^ A3 →
      r' 15#5 = B1 ^^^ B3 →
      r' 16#5 = a0 ^^^ A1 →
      r' 17#5 = b0 ^^^ B1 →
      r' 19#5 = a0 ^^^ A3 →
      r' 20#5 = b0 ^^^ B2 →
      r' 30#5 = a0 ^^^ A2 →
      (P pl ex).CodeLoaded m' →
      m' ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (ws) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F') →
      Reach cpu (P pl ex) (mkS s0 (A pl 32) r' (s0.sp + 0xffffffffffffffe0#64) ps m' s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 24) r (s0.sp + 0xffffffffffffffe0#64) ps m s0.vregs.regs) Q := by
  -- 24
  refine goS hE hrun hC (k := 24) (by omega) _ (by decide) (ex_eor_shift 5#5 5#5 4#5 (by decide) (by decide) (by decide) .LSR 1) (fun hC => ?_)
  -- 25
  refine goS hE hrun hC (k := 25) (by omega) _ (by decide) (ex_eor_shift 9#5 7#5 6#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 26
  refine goS hE hrun hC (k := 26) (by omega) _ (by decide) (ex_eor_shift 8#5 4#5 5#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 27
  refine goS hE hrun hC (k := 27) (by omega) _ (by decide) (ex_eor_shift 14#5 3#5 5#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 28
  refine goS hE hrun hC (k := 28) (by omega) _ (by decide) (ex_eor_shift 11#5 3#5 8#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 29
  refine goS hE hrun hC (k := 29) (by omega) _ (by decide) (ex_eor_shift 15#5 10#5 6#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 30
  refine goS hE hrun hC (k := 30) (by omega) _ (by decide) (ex_eor_shift 19#5 1#5 5#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 31
  refine goS hE hrun hC (k := 31) (by omega) _ (by decide) (ex_eor_shift 20#5 2#5 7#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  exact k _ _ (by intro i hi hi'; have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := (by rintro d hd rfl; omega); simp [upd, hne 5#5 (by decide), hne 8#5 (by decide), hne 9#5 (by decide), hne 11#5 (by decide), hne 14#5 (by decide), hne 15#5 (by decide), hne 19#5 (by decide), hne 20#5 (by decide), hfr i hi hi']) (by simp [upd, h0]) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f10, f12, f13, f16, f17, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) hC hs

theorem init_c4 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (r : BitVec 5 → BitVec 64) (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (h0 : r 0#5 = X0)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F'))
    (f1 : r 1#5 = a0)
    (f2 : r 2#5 = b0)
    (f3 : r 3#5 = A1)
    (f4 : r 4#5 = A2)
    (f5 : r 5#5 = A3)
    (f6 : r 6#5 = B3)
    (f7 : r 7#5 = B2)
    (f8 : r 8#5 = A2 ^^^ A3)
    (f9 : r 9#5 = B2 ^^^ B3)
    (f10 : r 10#5 = B1)
    (f11 : r 11#5 = A1 ^^^ A2 ^^^ A3)
    (f12 : r 12#5 = A1 ^^^ A2)
    (f13 : r 13#5 = B1 ^^^ B2)
    (f14 : r 14#5 = A1 ^^^ A3)
    (f15 : r 15#5 = B1 ^^^ B3)
    (f16 : r 16#5 = a0 ^^^ A1)
    (f17 : r 17#5 = b0 ^^^ B1)
    (f19 : r 19#5 = a0 ^^^ A3)
    (f20 : r 20#5 = b0 ^^^ B2)
    (f30 : r 30#5 = a0 ^^^ A2)
    {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r' i = R i) → r' 0#5 = X0 →
      r' 1#5 = a0 →
      r' 2#5 = b0 →
      r' 3#5 = B1 ^^^ B2 ^^^ B3 →
      r' 5#5 = b0 ^^^ B1 ^^^ B2 →
      r' 6#5 = b0 ^^^ B3 →
      r' 7#5 = a0 ^^^ A1 ^^^ A3 →
      r' 8#5 = A2 ^^^ A3 →
      r' 9#5 = B2 ^^^ B3 →
      r' 11#5 = A1 ^^^ A2 ^^^ A3 →
      r' 12#5 = A1 ^^^ A2 →
      r' 13#5 = B1 ^^^ B2 →
      r' 14#5 = A1 ^^^ A3 →
      r' 15#5 = B1 ^^^ B3 →
      r' 16#5 = a0 ^^^ A1 →
      r' 17#5 = b0 ^^^ B1 →
      r' 18#5 = b0 ^^^ B1 ^^^ B3 →
      r' 19#5 = a0 ^^^ A3 →
      r' 20#5 = b0 ^^^ B2 →
      r' 30#5 = a0 ^^^ A2 →
      (P pl ex).CodeLoaded m' →
      m' ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (((((((ws).set 8 (A1)).set 9 (B1)).set 2 (A3)).set 3 (B3)).set 4 (A2)).set 5 (B2)) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F') →
      Reach cpu (P pl ex) (mkS s0 (A pl 40) r' (s0.sp + 0xffffffffffffffe0#64) ps m' s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 32) r (s0.sp + 0xffffffffffffffe0#64) ps m s0.vregs.regs) Q := by
  have hh32 := IV_hstp hs 8 64#64 (by decide) (by omega) (A1) (B1)
  -- 32
  refine goS hE hrun hC (k := 32) (by omega) _ (by decide) (ex_stp_gpr_c 3#5 10#5 0#5 (by decide) (by decide) (by decide) 64#64 X0 (by simp [upd, h0]) hh32.1 hh32.2.1 (A1) (B1) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh32.2.2
  -- 33
  refine goS hE hrun hC (k := 33) (by omega) _ (by decide) (ex_eor_shift 3#5 10#5 9#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 34
  refine goS hE hrun hC (k := 34) (by omega) _ (by decide) (ex_eor_shift 18#5 2#5 15#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  have hh35 := IV_hstp hs 2 16#64 (by decide) (by omega) (A3) (B3)
  -- 35
  refine goS hE hrun hC (k := 35) (by omega) _ (by decide) (ex_stp_gpr_c 5#5 6#5 0#5 (by decide) (by decide) (by decide) 16#64 X0 (by simp [upd, h0]) hh35.1 hh35.2.1 (A3) (B3) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh35.2.2
  -- 36
  refine goS hE hrun hC (k := 36) (by omega) _ (by decide) (ex_eor_shift 6#5 2#5 6#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 37
  refine goS hE hrun hC (k := 37) (by omega) _ (by decide) (ex_eor_shift 5#5 2#5 13#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  have hh38 := IV_hstp hs 4 32#64 (by decide) (by omega) (A2) (B2)
  -- 38
  refine goS hE hrun hC (k := 38) (by omega) _ (by decide) (ex_stp_gpr_c 4#5 7#5 0#5 (by decide) (by decide) (by decide) 32#64 X0 (by simp [upd, h0]) hh38.1 hh38.2.1 (A2) (B2) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh38.2.2
  -- 39
  refine goS hE hrun hC (k := 39) (by omega) _ (by decide) (ex_eor_shift 7#5 1#5 14#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  exact k _ _ (by intro i hi hi'; have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := (by rintro d hd rfl; omega); simp [upd, hne 3#5 (by decide), hne 5#5 (by decide), hne 6#5 (by decide), hne 7#5 (by decide), hne 18#5 (by decide), hfr i hi hi']) (by simp [upd, h0]) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) hC hs

theorem init_c5 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (r : BitVec 5 → BitVec 64) (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (h0 : r 0#5 = X0)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F'))
    (f1 : r 1#5 = a0)
    (f2 : r 2#5 = b0)
    (f3 : r 3#5 = B1 ^^^ B2 ^^^ B3)
    (f5 : r 5#5 = b0 ^^^ B1 ^^^ B2)
    (f6 : r 6#5 = b0 ^^^ B3)
    (f7 : r 7#5 = a0 ^^^ A1 ^^^ A3)
    (f8 : r 8#5 = A2 ^^^ A3)
    (f9 : r 9#5 = B2 ^^^ B3)
    (f11 : r 11#5 = A1 ^^^ A2 ^^^ A3)
    (f12 : r 12#5 = A1 ^^^ A2)
    (f13 : r 13#5 = B1 ^^^ B2)
    (f14 : r 14#5 = A1 ^^^ A3)
    (f15 : r 15#5 = B1 ^^^ B3)
    (f16 : r 16#5 = a0 ^^^ A1)
    (f17 : r 17#5 = b0 ^^^ B1)
    (f18 : r 18#5 = b0 ^^^ B1 ^^^ B3)
    (f19 : r 19#5 = a0 ^^^ A3)
    (f20 : r 20#5 = b0 ^^^ B2)
    (f30 : r 30#5 = a0 ^^^ A2)
    {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r' i = R i) → r' 0#5 = X0 →
      r' 1#5 = a0 ^^^ A1 ^^^ A2 ^^^ A3 →
      r' 2#5 = b0 ^^^ B1 ^^^ B2 ^^^ B3 →
      r' 3#5 = B1 ^^^ B2 ^^^ B3 →
      r' 4#5 = a0 ^^^ A1 ^^^ A2 →
      r' 5#5 = b0 ^^^ B1 ^^^ B2 →
      r' 6#5 = b0 ^^^ B3 →
      r' 7#5 = a0 ^^^ A1 ^^^ A3 →
      r' 8#5 = a0 ^^^ A2 ^^^ A3 →
      r' 9#5 = b0 ^^^ B2 ^^^ B3 →
      r' 11#5 = A1 ^^^ A2 ^^^ A3 →
      r' 16#5 = a0 ^^^ A1 →
      r' 17#5 = b0 ^^^ B1 →
      r' 18#5 = b0 ^^^ B1 ^^^ B3 →
      r' 19#5 = a0 ^^^ A3 →
      r' 20#5 = b0 ^^^ B2 →
      r' 30#5 = a0 ^^^ A2 →
      (P pl ex).CodeLoaded m' →
      m' ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (((((((ws).set 6 (A2 ^^^ A3)).set 7 (B2 ^^^ B3)).set 10 (A1 ^^^ A3)).set 11 (B1 ^^^ B3)).set 12 (A1 ^^^ A2)).set 13 (B1 ^^^ B2)) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F') →
      Reach cpu (P pl ex) (mkS s0 (A pl 48) r' (s0.sp + 0xffffffffffffffe0#64) ps m' s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 40) r (s0.sp + 0xffffffffffffffe0#64) ps m s0.vregs.regs) Q := by
  -- 40
  refine goS hE hrun hC (k := 40) (by omega) _ (by decide) (ex_eor_shift 4#5 1#5 12#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  have hh41 := IV_hstp hs 6 48#64 (by decide) (by omega) (A2 ^^^ A3) (B2 ^^^ B3)
  -- 41
  refine goS hE hrun hC (k := 41) (by omega) _ (by decide) (ex_stp_gpr_c 8#5 9#5 0#5 (by decide) (by decide) (by decide) 48#64 X0 (by simp [upd, h0]) hh41.1 hh41.2.1 (A2 ^^^ A3) (B2 ^^^ B3) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh41.2.2
  -- 42
  refine goS hE hrun hC (k := 42) (by omega) _ (by decide) (ex_eor_shift 8#5 1#5 8#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 43
  refine goS hE hrun hC (k := 43) (by omega) _ (by decide) (ex_eor_shift 9#5 2#5 9#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 44
  refine goS hE hrun hC (k := 44) (by omega) _ (by decide) (ex_eor_shift 1#5 1#5 11#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  -- 45
  refine goS hE hrun hC (k := 45) (by omega) _ (by decide) (ex_eor_shift 2#5 2#5 3#5 (by decide) (by decide) (by decide) .LSL 0) (fun hC => ?_)
  have hh46 := IV_hstp hs 10 80#64 (by decide) (by omega) (A1 ^^^ A3) (B1 ^^^ B3)
  -- 46
  refine goS hE hrun hC (k := 46) (by omega) _ (by decide) (ex_stp_gpr_c 14#5 15#5 0#5 (by decide) (by decide) (by decide) 80#64 X0 (by simp [upd, h0]) hh46.1 hh46.2.1 (A1 ^^^ A3) (B1 ^^^ B3) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh46.2.2
  have hh47 := IV_hstp hs 12 96#64 (by decide) (by omega) (A1 ^^^ A2) (B1 ^^^ B2)
  -- 47
  refine goS hE hrun hC (k := 47) (by omega) _ (by decide) (ex_stp_gpr_c 12#5 13#5 0#5 (by decide) (by decide) (by decide) 96#64 X0 (by simp [upd, h0]) hh47.1 hh47.2.1 (A1 ^^^ A2) (B1 ^^^ B2) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh47.2.2
  exact k _ _ (by intro i hi hi'; have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := (by rintro d hd rfl; omega); simp [upd, hne 1#5 (by decide), hne 2#5 (by decide), hne 4#5 (by decide), hne 8#5 (by decide), hne 9#5 (by decide), hfr i hi hi']) (by simp [upd, h0]) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) hC hs

theorem init_c6 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (r : BitVec 5 → BitVec 64) (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (h0 : r 0#5 = X0)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F'))
    (f1 : r 1#5 = a0 ^^^ A1 ^^^ A2 ^^^ A3)
    (f2 : r 2#5 = b0 ^^^ B1 ^^^ B2 ^^^ B3)
    (f3 : r 3#5 = B1 ^^^ B2 ^^^ B3)
    (f4 : r 4#5 = a0 ^^^ A1 ^^^ A2)
    (f5 : r 5#5 = b0 ^^^ B1 ^^^ B2)
    (f6 : r 6#5 = b0 ^^^ B3)
    (f7 : r 7#5 = a0 ^^^ A1 ^^^ A3)
    (f8 : r 8#5 = a0 ^^^ A2 ^^^ A3)
    (f9 : r 9#5 = b0 ^^^ B2 ^^^ B3)
    (f11 : r 11#5 = A1 ^^^ A2 ^^^ A3)
    (f16 : r 16#5 = a0 ^^^ A1)
    (f17 : r 17#5 = b0 ^^^ B1)
    (f18 : r 18#5 = b0 ^^^ B1 ^^^ B3)
    (f19 : r 19#5 = a0 ^^^ A3)
    (f20 : r 20#5 = b0 ^^^ B2)
    (f30 : r 30#5 = a0 ^^^ A2)
    {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r' i = R i) → r' 0#5 = X0 →
      r' 1#5 = a0 ^^^ A1 ^^^ A2 ^^^ A3 →
      r' 2#5 = b0 ^^^ B1 ^^^ B2 ^^^ B3 →
      r' 4#5 = a0 ^^^ A1 ^^^ A2 →
      r' 5#5 = b0 ^^^ B1 ^^^ B2 →
      r' 7#5 = a0 ^^^ A1 ^^^ A3 →
      r' 18#5 = b0 ^^^ B1 ^^^ B3 →
      r' 19#5 = R 19#5 →
      r' 20#5 = R 20#5 →
      r' 29#5 = R 29#5 →
      r' 30#5 = R 30#5 →
      (P pl ex).CodeLoaded m' →
      m' ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (((((((((((ws).set 14 (A1 ^^^ A2 ^^^ A3)).set 15 (B1 ^^^ B2 ^^^ B3)).set 18 (a0 ^^^ A3)).set 19 (b0 ^^^ B3)).set 20 (a0 ^^^ A2)).set 21 (b0 ^^^ B2)).set 22 (a0 ^^^ A2 ^^^ A3)).set 23 (b0 ^^^ B2 ^^^ B3)).set 24 (a0 ^^^ A1)).set 25 (b0 ^^^ B1)) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F') →
      Reach cpu (P pl ex) (mkS s0 (A pl 56) r' s0.sp ps m' s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 48) r (s0.sp + 0xffffffffffffffe0#64) ps m s0.vregs.regs) Q := by
  have hh48 := IV_hstp hs 14 112#64 (by decide) (by omega) (A1 ^^^ A2 ^^^ A3) (B1 ^^^ B2 ^^^ B3)
  -- 48
  refine goS hE hrun hC (k := 48) (by omega) _ (by decide) (ex_stp_gpr_c 11#5 3#5 0#5 (by decide) (by decide) (by decide) 112#64 X0 (by simp [upd, h0]) hh48.1 hh48.2.1 (A1 ^^^ A2 ^^^ A3) (B1 ^^^ B2 ^^^ B3) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh48.2.2
  have hh49 := IV_hstp hs 18 144#64 (by decide) (by omega) (a0 ^^^ A3) (b0 ^^^ B3)
  -- 49
  refine goS hE hrun hC (k := 49) (by omega) _ (by decide) (ex_stp_gpr_c 19#5 6#5 0#5 (by decide) (by decide) (by decide) 144#64 X0 (by simp [upd, h0]) hh49.1 hh49.2.1 (a0 ^^^ A3) (b0 ^^^ B3) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh49.2.2
  have hh50 := IV_hstp hs 20 160#64 (by decide) (by omega) (a0 ^^^ A2) (b0 ^^^ B2)
  -- 50
  refine goS hE hrun hC (k := 50) (by omega) _ (by decide) (ex_stp_gpr_c 30#5 20#5 0#5 (by decide) (by decide) (by decide) 160#64 X0 (by simp [upd, h0]) hh50.1 hh50.2.1 (a0 ^^^ A2) (b0 ^^^ B2) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh50.2.2
  -- 51
  refine goS hE hrun hC (k := 51) (by omega) _ (by decide) (ex_ldp_sp_c 19#5 20#5 (by decide) (by decide) 0x10#64 hal2 (IV_ld23 hs).1 (IV_ld23 hs).2.1 _ _ (IV_ld23 hs).2.2.1 (IV_ld23 hs).2.2.2) (fun hC => ?_)
  have hh52 := IV_hstp hs 22 176#64 (by decide) (by omega) (a0 ^^^ A2 ^^^ A3) (b0 ^^^ B2 ^^^ B3)
  -- 52
  refine goS hE hrun hC (k := 52) (by omega) _ (by decide) (ex_stp_gpr_c 8#5 9#5 0#5 (by decide) (by decide) (by decide) 176#64 X0 (by simp [upd, h0]) hh52.1 hh52.2.1 (a0 ^^^ A2 ^^^ A3) (b0 ^^^ B2 ^^^ B3) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh52.2.2
  -- 53
  refine goS hE hrun hC (k := 53) (by omega) _ (by decide) (ex_ldp_post_c 29#5 30#5 (by decide) (by decide) 0x20#64 hal2 (IV_ld01 hs).1 (IV_ld01 hs).2.1 _ _ (IV_ld01 hs).2.2.1 (IV_ld01 hs).2.2.2) (fun hC => ?_)
  -- 54
  refine goS hE hrun hC (k := 54) (by omega) _ (by decide) (ex_hint 0x1d#7) (fun hC => ?_)
  have hh55 := IV_hstp hs 24 192#64 (by decide) (by omega) (a0 ^^^ A1) (b0 ^^^ B1)
  -- 55
  refine goS hE hrun hC (k := 55) (by omega) _ (by decide) (ex_stp_gpr_c 16#5 17#5 0#5 (by decide) (by decide) (by decide) 192#64 X0 (by simp [upd, h0]) hh55.1 hh55.2.1 (a0 ^^^ A1) (b0 ^^^ B1) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh55.2.2
  have e53 : s0.sp + 0xffffffffffffffe0#64 + 0x20#64 = s0.sp := by bv_omega
  rw [e53]
  exact k _ _ (by intro i hi hi'; have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := (by rintro d hd rfl; omega); simp [upd, hne 19#5 (by decide), hne 20#5 (by decide), hne 29#5 (by decide), hne 30#5 (by decide), hfr i hi hi']) (by simp [upd, h0]) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f16, f17, f18, f19, f20, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) hC hs

theorem init_c7 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (r : BitVec 5 → BitVec 64) (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (h0 : r 0#5 = X0)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F'))
    (f1 : r 1#5 = a0 ^^^ A1 ^^^ A2 ^^^ A3)
    (f2 : r 2#5 = b0 ^^^ B1 ^^^ B2 ^^^ B3)
    (f4 : r 4#5 = a0 ^^^ A1 ^^^ A2)
    (f5 : r 5#5 = b0 ^^^ B1 ^^^ B2)
    (f7 : r 7#5 = a0 ^^^ A1 ^^^ A3)
    (f18 : r 18#5 = b0 ^^^ B1 ^^^ B3)
    (f19 : r 19#5 = R 19#5)
    (f20 : r 20#5 = R 20#5)
    (f29 : r 29#5 = R 29#5)
    (f30 : r 30#5 = R 30#5)
    {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r' i = R i) → r' 0#5 = X0 →
      r' 19#5 = R 19#5 →
      r' 20#5 = R 20#5 →
      r' 29#5 = R 29#5 →
      r' 30#5 = R 30#5 →
      (P pl ex).CodeLoaded m' →
      m' ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (((((((ws).set 26 (a0 ^^^ A1 ^^^ A3)).set 27 (b0 ^^^ B1 ^^^ B3)).set 28 (a0 ^^^ A1 ^^^ A2)).set 29 (b0 ^^^ B1 ^^^ B2)).set 30 (a0 ^^^ A1 ^^^ A2 ^^^ A3)).set 31 (b0 ^^^ B1 ^^^ B2 ^^^ B3)) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F') →
      Reach cpu (P pl ex) (mkS s0 (A pl 59) r' s0.sp ps m' s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 56) r s0.sp ps m s0.vregs.regs) Q := by
  have hh56 := IV_hstp hs 26 208#64 (by decide) (by omega) (a0 ^^^ A1 ^^^ A3) (b0 ^^^ B1 ^^^ B3)
  -- 56
  refine goS hE hrun hC (k := 56) (by omega) _ (by decide) (ex_stp_gpr_c 7#5 18#5 0#5 (by decide) (by decide) (by decide) 208#64 X0 (by simp [upd, h0]) hh56.1 hh56.2.1 (a0 ^^^ A1 ^^^ A3) (b0 ^^^ B1 ^^^ B3) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh56.2.2
  have hh57 := IV_hstp hs 28 224#64 (by decide) (by omega) (a0 ^^^ A1 ^^^ A2) (b0 ^^^ B1 ^^^ B2)
  -- 57
  refine goS hE hrun hC (k := 57) (by omega) _ (by decide) (ex_stp_gpr_c 4#5 5#5 0#5 (by decide) (by decide) (by decide) 224#64 X0 (by simp [upd, h0]) hh57.1 hh57.2.1 (a0 ^^^ A1 ^^^ A2) (b0 ^^^ B1 ^^^ B2) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh57.2.2
  have hh58 := IV_hstp hs 30 240#64 (by decide) (by omega) (a0 ^^^ A1 ^^^ A2 ^^^ A3) (b0 ^^^ B1 ^^^ B2 ^^^ B3)
  -- 58
  refine goS hE hrun hC (k := 58) (by omega) _ (by decide) (ex_stp_gpr_c 1#5 2#5 0#5 (by decide) (by decide) (by decide) 240#64 X0 (by simp [upd, h0]) hh58.1 hh58.2.1 (a0 ^^^ A1 ^^^ A2 ^^^ A3) (b0 ^^^ B1 ^^^ B2 ^^^ B3) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl)) (fun hC => ?_)
  replace hs := hh58.2.2
  exact k _ _ (by intro i hi hi'; have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := (by rintro d hd rfl; omega); simp [upd, hfr i hi hi']) (by simp [upd, h0]) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) (by simp [upd, h0, f1, f2, f4, f5, f7, f18, f19, f20, f29, f30, eA1, eB1, eA2, eB2, eA3, eB3, hvA, hvB, sbfx_sb, shift64] <;> ac_rfl) hC hs

theorem callee_of {R r : BitVec 5 → BitVec 64}
    (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (f19 : r 19#5 = R 19#5) (f20 : r 20#5 = R 20#5) (f29 : r 29#5 = R 29#5) (f30 : r 30#5 = R 30#5) :
    ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 30 → r i = R i := by
  intro i h1 h2
  by_cases a : i = 19#5
  · subst a; exact f19
  by_cases b : i = 20#5
  · subst b; exact f20
  by_cases c : i = 29#5
  · subst c; exact f29
  by_cases d : i = 30#5
  · subst d; exact f30
  have a' : i.toNat ≠ 19 := fun h => a (BitVec.eq_of_toNat_eq (by simpa using h))
  have b' : i.toNat ≠ 20 := fun h => b (BitVec.eq_of_toNat_eq (by simpa using h))
  have c' : i.toNat ≠ 29 := fun h => c (BitVec.eq_of_toNat_eq (by simpa using h))
  have d' : i.toNat ≠ 30 := fun h => d (BitVec.eq_of_toNat_eq (by simpa using h))
  exact hfr i (by omega) (by omega)

theorem init_fin (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (R : BitVec 5 → BitVec 64) (ps : PState)
    (X0 : BitVec 64) (ws : List (BitVec 64)) (F : SepProp)
    {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (r : BitVec 5 → BitVec 64) (hfr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 28 → r i = R i)
    (hs : m ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) F)
    (f19 : r 19#5 = R 19#5) (f20 : r 20#5 = R 20#5) (f29 : r 29#5 = R 29#5) (f30 : r 30#5 = R 30#5) :
    Reach cpu (P pl ex) (mkS s0 (A pl 59) r s0.sp ps m s0.vregs.regs) (fun s => ∃ r' ps' M,
      s = mkS s0 (r' 30#5) r' s0.sp ps' M s0.vregs.regs ∧ (P pl ex).CodeLoaded M ∧
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = R i) ∧
      M ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws (R 29#5) (R 30#5) (R 19#5) (R 20#5) F) := by
  -- 59
  refine goS hE hrun hC (k := 59) (by omega) _ (by decide) (ex_movz64 0#5 (by decide) 0#16) (fun hC => ?_)
  -- 60
  refine goS hE hrun hC (k := 60) (by omega) _ (by decide) (ex_movz64 1#5 (by decide) 0#16) (fun hC => ?_)
  -- 61
  refine goS hE hrun hC (k := 61) (by omega) _ (by decide) (ex_movz64 2#5 (by decide) 0#16) (fun hC => ?_)
  -- 62
  refine goS hE hrun hC (k := 62) (by omega) _ (by decide) (ex_movz64 3#5 (by decide) 0#16) (fun hC => ?_)
  -- 63
  refine goS hE hrun hC (k := 63) (by omega) _ (by decide) (ex_movz64 4#5 (by decide) 0#16) (fun hC => ?_)
  -- 64
  refine goS hE hrun hC (k := 64) (by omega) _ (by decide) (ex_movz64 5#5 (by decide) 0#16) (fun hC => ?_)
  -- 65
  refine goS hE hrun hC (k := 65) (by omega) _ (by decide) (ex_movz64 6#5 (by decide) 0#16) (fun hC => ?_)
  -- 66
  refine goS hE hrun hC (k := 66) (by omega) _ (by decide) (ex_movz64 7#5 (by decide) 0#16) (fun hC => ?_)
  -- 67
  refine goS hE hrun hC (k := 67) (by omega) _ (by decide) (ex_movz64 8#5 (by decide) 0#16) (fun hC => ?_)
  -- 68
  refine goS hE hrun hC (k := 68) (by omega) _ (by decide) (ex_movz64 9#5 (by decide) 0#16) (fun hC => ?_)
  -- 69
  refine goS hE hrun hC (k := 69) (by omega) _ (by decide) (ex_movz64 10#5 (by decide) 0#16) (fun hC => ?_)
  -- 70
  refine goS hE hrun hC (k := 70) (by omega) _ (by decide) (ex_movz64 11#5 (by decide) 0#16) (fun hC => ?_)
  -- 71
  refine goS hE hrun hC (k := 71) (by omega) _ (by decide) (ex_movz64 12#5 (by decide) 0#16) (fun hC => ?_)
  -- 72
  refine goS hE hrun hC (k := 72) (by omega) _ (by decide) (ex_movz64 13#5 (by decide) 0#16) (fun hC => ?_)
  -- 73
  refine goS hE hrun hC (k := 73) (by omega) _ (by decide) (ex_movz64 14#5 (by decide) 0#16) (fun hC => ?_)
  -- 74
  refine goS hE hrun hC (k := 74) (by omega) _ (by decide) (ex_movz64 15#5 (by decide) 0#16) (fun hC => ?_)
  -- 75
  refine goS hE hrun hC (k := 75) (by omega) _ (by decide) (ex_movz64 16#5 (by decide) 0#16) (fun hC => ?_)
  -- 76
  refine goS hE hrun hC (k := 76) (by omega) _ (by decide) (ex_movz64 17#5 (by decide) 0#16) (fun hC => ?_)
  -- 77
  refine goS hE hrun hC (k := 77) (by omega) _ (by decide) (ex_movz64 18#5 (by decide) 0#16) (fun hC => ?_)
  refine Reach.step hrun (ft hE hC 78 (by omega) _ (by decide)) ex_ret (Reach.done ⟨_, ps, _, rfl, hC, ?_, hs⟩)
  refine fun i hi => callee_of (r := _) ?_ ?_ ?_ ?_ ?_ i hi.1 hi.2
  · intro i hi hi'
    have hne : ∀ d : BitVec 5, (d.toNat < 21 ∨ 28 < d.toNat) → i ≠ d := by rintro d hd rfl; omega
    simp [upd, hne 0#5 (by decide), hne 1#5 (by decide), hne 2#5 (by decide), hne 3#5 (by decide), hne 4#5 (by decide), hne 5#5 (by decide), hne 6#5 (by decide), hne 7#5 (by decide), hne 8#5 (by decide), hne 9#5 (by decide), hne 10#5 (by decide), hne 11#5 (by decide), hne 12#5 (by decide), hne 13#5 (by decide), hne 14#5 (by decide), hne 15#5 (by decide), hne 16#5 (by decide), hne 17#5 (by decide), hne 18#5 (by decide), hfr i hi hi']
  all_goals simp [upd, f19, f20, f29, f30]

theorem init_run (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (R : BitVec 5 → BitVec 64) (ps : PState)
    (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64)
    (X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64)
    (eA1 : A1 = hvA a0 b0) (eB1 : B1 = hvB a0 b0) (eA2 : A2 = hvA A1 B1) (eB2 : B2 = hvB A1 B1) (eA3 : A3 = hvA A2 B2) (eB3 : B3 = hvB A2 B2)
    (ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (F' : SepProp) (ro : Bool) (H : BitVec 128)
    (ha0 : a0 = H.extractLsb' 64 64) (hb0 : b0 = H.extractLsb' 0 64)
    (h0 : R 0#5 = X0) (h1 : R 1#5 = X1)
    (hs : s0.mem ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws w0 w1 w2 w3 (bytesIn ro X1 (hNative H) ∗ F')) :
    Reach cpu (P pl ex) (mkS s0 (A pl 0) R s0.sp ps s0.mem s0.vregs.regs) (fun s => ∃ r' ps' M,
      s = mkS s0 (r' 30#5) r' s0.sp ps' M s0.vregs.regs ∧ (P pl ex).CodeLoaded M ∧
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = R i) ∧
      M ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) (((((((((((((((((((((((((((((((((ws).set 0 (0#64)).set 1 (0#64)).set 16 (a0)).set 17 (b0)).set 8 (A1)).set 9 (B1)).set 2 (A3)).set 3 (B3)).set 4 (A2)).set 5 (B2)).set 6 (A2 ^^^ A3)).set 7 (B2 ^^^ B3)).set 10 (A1 ^^^ A3)).set 11 (B1 ^^^ B3)).set 12 (A1 ^^^ A2)).set 13 (B1 ^^^ B2)).set 14 (A1 ^^^ A2 ^^^ A3)).set 15 (B1 ^^^ B2 ^^^ B3)).set 18 (a0 ^^^ A3)).set 19 (b0 ^^^ B3)).set 20 (a0 ^^^ A2)).set 21 (b0 ^^^ B2)).set 22 (a0 ^^^ A2 ^^^ A3)).set 23 (b0 ^^^ B2 ^^^ B3)).set 24 (a0 ^^^ A1)).set 25 (b0 ^^^ B1)).set 26 (a0 ^^^ A1 ^^^ A3)).set 27 (b0 ^^^ B1 ^^^ B3)).set 28 (a0 ^^^ A1 ^^^ A2)).set 29 (b0 ^^^ B1 ^^^ B2)).set 30 (a0 ^^^ A1 ^^^ A2 ^^^ A3)).set 31 (b0 ^^^ B1 ^^^ B2 ^^^ B3)) (R 29#5) (R 30#5) (R 19#5) (R 20#5) (bytesIn ro X1 (hNative H) ∗ F')) := by
  refine init_c0 hE hrun R ps hal hal2 X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 eA1 eB1 eA2 eB2 eA3 eB3 ws w0 w1 w2 w3 F' ro H ha0 hb0 hC hs h0 h1 ?_
  intro r1 m1 fr1 g1_0 g1_1 g1_2 g1_6 hC1 hs1
  refine init_c1 hE hrun R ps hal hal2 X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 eA1 eB1 eA2 eB2 eA3 eB3 _ w0 w1 w2 w3 F' ro H ha0 hb0 hC1 r1 fr1 g1_0 hs1 g1_1 g1_2 g1_6 ?_
  intro r2 m2 fr2 g2_0 g2_1 g2_2 g2_3 g2_4 g2_6 g2_10 g2_16 g2_17 hC2 hs2
  refine init_c2 hE hrun R ps hal hal2 X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 eA1 eB1 eA2 eB2 eA3 eB3 _ w0 w1 w2 w3 F' ro H ha0 hb0 hC2 r2 fr2 g2_0 hs2 g2_1 g2_2 g2_3 g2_4 g2_6 g2_10 g2_16 g2_17 ?_
  intro r3 m3 fr3 g3_0 g3_1 g3_2 g3_3 g3_4 g3_5 g3_6 g3_7 g3_10 g3_12 g3_13 g3_16 g3_17 g3_30 hC3 hs3
  refine init_c3 hE hrun R ps hal hal2 X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 eA1 eB1 eA2 eB2 eA3 eB3 _ w0 w1 w2 w3 F' ro H ha0 hb0 hC3 r3 fr3 g3_0 hs3 g3_1 g3_2 g3_3 g3_4 g3_5 g3_6 g3_7 g3_10 g3_12 g3_13 g3_16 g3_17 g3_30 ?_
  intro r4 m4 fr4 g4_0 g4_1 g4_2 g4_3 g4_4 g4_5 g4_6 g4_7 g4_8 g4_9 g4_10 g4_11 g4_12 g4_13 g4_14 g4_15 g4_16 g4_17 g4_19 g4_20 g4_30 hC4 hs4
  refine init_c4 hE hrun R ps hal hal2 X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 eA1 eB1 eA2 eB2 eA3 eB3 _ w0 w1 w2 w3 F' ro H ha0 hb0 hC4 r4 fr4 g4_0 hs4 g4_1 g4_2 g4_3 g4_4 g4_5 g4_6 g4_7 g4_8 g4_9 g4_10 g4_11 g4_12 g4_13 g4_14 g4_15 g4_16 g4_17 g4_19 g4_20 g4_30 ?_
  intro r5 m5 fr5 g5_0 g5_1 g5_2 g5_3 g5_5 g5_6 g5_7 g5_8 g5_9 g5_11 g5_12 g5_13 g5_14 g5_15 g5_16 g5_17 g5_18 g5_19 g5_20 g5_30 hC5 hs5
  refine init_c5 hE hrun R ps hal hal2 X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 eA1 eB1 eA2 eB2 eA3 eB3 _ w0 w1 w2 w3 F' ro H ha0 hb0 hC5 r5 fr5 g5_0 hs5 g5_1 g5_2 g5_3 g5_5 g5_6 g5_7 g5_8 g5_9 g5_11 g5_12 g5_13 g5_14 g5_15 g5_16 g5_17 g5_18 g5_19 g5_20 g5_30 ?_
  intro r6 m6 fr6 g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 g6_8 g6_9 g6_11 g6_16 g6_17 g6_18 g6_19 g6_20 g6_30 hC6 hs6
  refine init_c6 hE hrun R ps hal hal2 X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 eA1 eB1 eA2 eB2 eA3 eB3 _ w0 w1 w2 w3 F' ro H ha0 hb0 hC6 r6 fr6 g6_0 hs6 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 g6_8 g6_9 g6_11 g6_16 g6_17 g6_18 g6_19 g6_20 g6_30 ?_
  intro r7 m7 fr7 g7_0 g7_1 g7_2 g7_4 g7_5 g7_7 g7_18 g7_19 g7_20 g7_29 g7_30 hC7 hs7
  refine init_c7 hE hrun R ps hal hal2 X0 X1 a0 b0 A1 B1 A2 B2 A3 B3 eA1 eB1 eA2 eB2 eA3 eB3 _ w0 w1 w2 w3 F' ro H ha0 hb0 hC7 r7 fr7 g7_0 hs7 g7_1 g7_2 g7_4 g7_5 g7_7 g7_18 g7_19 g7_20 g7_29 g7_30 ?_
  intro r8 m8 fr8 g8_0 g8_19 g8_20 g8_29 g8_30 hC8 hs8
  exact init_fin hE hrun R ps X0 _ _ hC8 r8 fr8 hs8 g8_19 g8_20 g8_29 g8_30

end

end AesGcmDebianAll.C4.In

end
end

section
section
/-! # `gcm_init_4bit`: the table -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace AesGcmDebianAll.C4.In

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D AesGcmDebianAll.C4

def lv (a b : BitVec 64) : Nat → BitVec 64 × BitVec 64
  | 0 => (a, b)
  | n + 1 => hv (lv a b n)

def lvH (H : BitVec 128) (i : Nat) : BitVec 64 × BitVec 64 :=
  lv (H.extractLsb' 64 64) (H.extractLsb' 0 64) i

theorem tab_0 (H : BitVec 128) : table4 H 0 = (0#64, 0#64) := table4_0 H
theorem tab_8 (H : BitVec 128) : table4 H 8 = ((lvH H 0).1, (lvH H 0).2) := by rw [table4_8]; rfl
theorem tab_4 (H : BitVec 128) : table4 H 4 = ((lvH H 1).1, (lvH H 1).2) := by
  rw [table4_4, tab_8]; rfl
theorem tab_2 (H : BitVec 128) : table4 H 2 = ((lvH H 2).1, (lvH H 2).2) := by
  rw [table4_2, tab_4]; rfl
theorem tab_1 (H : BitVec 128) : table4 H 1 = ((lvH H 3).1, (lvH H 3).2) := by
  rw [table4_1, tab_2]; rfl
theorem tab_3 (H : BitVec 128) : table4 H 3 = ((lvH H 2).1 ^^^ (lvH H 3).1, (lvH H 2).2 ^^^ (lvH H 3).2) := by
  rw [table4_xor H 2 1 3 (by decide), tab_2, tab_1]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_5 (H : BitVec 128) : table4 H 5 = ((lvH H 1).1 ^^^ (lvH H 3).1, (lvH H 1).2 ^^^ (lvH H 3).2) := by
  rw [table4_xor H 4 1 5 (by decide), tab_4, tab_1]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_6 (H : BitVec 128) : table4 H 6 = ((lvH H 1).1 ^^^ (lvH H 2).1, (lvH H 1).2 ^^^ (lvH H 2).2) := by
  rw [table4_xor H 4 2 6 (by decide), tab_4, tab_2]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_7 (H : BitVec 128) : table4 H 7 = ((lvH H 1).1 ^^^ (lvH H 2).1 ^^^ (lvH H 3).1, (lvH H 1).2 ^^^ (lvH H 2).2 ^^^ (lvH H 3).2) := by
  rw [table4_xor H 4 3 7 (by decide), tab_4, tab_3]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_9 (H : BitVec 128) : table4 H 9 = ((lvH H 0).1 ^^^ (lvH H 3).1, (lvH H 0).2 ^^^ (lvH H 3).2) := by
  rw [table4_xor H 8 1 9 (by decide), tab_8, tab_1]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_10 (H : BitVec 128) : table4 H 10 = ((lvH H 0).1 ^^^ (lvH H 2).1, (lvH H 0).2 ^^^ (lvH H 2).2) := by
  rw [table4_xor H 8 2 10 (by decide), tab_8, tab_2]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_11 (H : BitVec 128) : table4 H 11 = ((lvH H 0).1 ^^^ (lvH H 2).1 ^^^ (lvH H 3).1, (lvH H 0).2 ^^^ (lvH H 2).2 ^^^ (lvH H 3).2) := by
  rw [table4_xor H 8 3 11 (by decide), tab_8, tab_3]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_12 (H : BitVec 128) : table4 H 12 = ((lvH H 0).1 ^^^ (lvH H 1).1, (lvH H 0).2 ^^^ (lvH H 1).2) := by
  rw [table4_xor H 8 4 12 (by decide), tab_8, tab_4]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_13 (H : BitVec 128) : table4 H 13 = ((lvH H 0).1 ^^^ (lvH H 1).1 ^^^ (lvH H 3).1, (lvH H 0).2 ^^^ (lvH H 1).2 ^^^ (lvH H 3).2) := by
  rw [table4_xor H 8 5 13 (by decide), tab_8, tab_5]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_14 (H : BitVec 128) : table4 H 14 = ((lvH H 0).1 ^^^ (lvH H 1).1 ^^^ (lvH H 2).1, (lvH H 0).2 ^^^ (lvH H 1).2 ^^^ (lvH H 2).2) := by
  rw [table4_xor H 8 6 14 (by decide), tab_8, tab_6]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl
theorem tab_15 (H : BitVec 128) : table4 H 15 = ((lvH H 0).1 ^^^ (lvH H 1).1 ^^^ (lvH H 2).1 ^^^ (lvH H 3).1, (lvH H 0).2 ^^^ (lvH H 1).2 ^^^ (lvH H 2).2 ^^^ (lvH H 3).2) := by
  rw [table4_xor H 8 7 15 (by decide), tab_8, tab_7]
  refine Prod.ext ?_ ?_ <;> simp only [hx] <;> ac_rfl

def wsX (a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64) : List (BitVec 64) := [(0#64), (0#64), (A3), (B3), (A2), (B2), (A2 ^^^ A3), (B2 ^^^ B3), (A1), (B1), (A1 ^^^ A3), (B1 ^^^ B3), (A1 ^^^ A2), (B1 ^^^ B2), (A1 ^^^ A2 ^^^ A3), (B1 ^^^ B2 ^^^ B3), (a0), (b0), (a0 ^^^ A3), (b0 ^^^ B3), (a0 ^^^ A2), (b0 ^^^ B2), (a0 ^^^ A2 ^^^ A3), (b0 ^^^ B2 ^^^ B3), (a0 ^^^ A1), (b0 ^^^ B1), (a0 ^^^ A1 ^^^ A3), (b0 ^^^ B1 ^^^ B3), (a0 ^^^ A1 ^^^ A2), (b0 ^^^ B1 ^^^ B2), (a0 ^^^ A1 ^^^ A2 ^^^ A3), (b0 ^^^ B1 ^^^ B2 ^^^ B3)]

def wsF (H : BitVec 128) : List (BitVec 64) := [(table4 H 0).1, (table4 H 0).2, (table4 H 1).1, (table4 H 1).2, (table4 H 2).1, (table4 H 2).2, (table4 H 3).1, (table4 H 3).2, (table4 H 4).1, (table4 H 4).2, (table4 H 5).1, (table4 H 5).2, (table4 H 6).1, (table4 H 6).2, (table4 H 7).1, (table4 H 7).2, (table4 H 8).1, (table4 H 8).2, (table4 H 9).1, (table4 H 9).2, (table4 H 10).1, (table4 H 10).2, (table4 H 11).1, (table4 H 11).2, (table4 H 12).1, (table4 H 12).2, (table4 H 13).1, (table4 H 13).2, (table4 H 14).1, (table4 H 14).2, (table4 H 15).1, (table4 H 15).2]

theorem wsX_eq (H : BitVec 128) :
    wsX (lvH H 0).1 (lvH H 0).2 (lvH H 1).1 (lvH H 1).2 (lvH H 2).1 (lvH H 2).2 (lvH H 3).1 (lvH H 3).2 = wsF H := by
  simp only [wsX, wsF, tab_0, tab_1, tab_2, tab_3, tab_4, tab_5, tab_6, tab_7, tab_8, tab_9, tab_10, tab_11, tab_12, tab_13, tab_14, tab_15]

theorem htable4_eq (H : BitVec 128) : htable4 H = (wsF H).flatMap unpack64 := by
  simp [htable4, wsF, table4, List.range_succ, unpack64_eq_leBytes]

theorem ws_set_eq (ws : List (BitVec 64)) (hl : ws.length = 32) (a0 b0 A1 B1 A2 B2 A3 B3 : BitVec 64) :
    (((((((((((((((((((((((((((((((((ws).set 0 (0#64)).set 1 (0#64)).set 16 (a0)).set 17 (b0)).set 8 (A1)).set 9 (B1)).set 2 (A3)).set 3 (B3)).set 4 (A2)).set 5 (B2)).set 6 (A2 ^^^ A3)).set 7 (B2 ^^^ B3)).set 10 (A1 ^^^ A3)).set 11 (B1 ^^^ B3)).set 12 (A1 ^^^ A2)).set 13 (B1 ^^^ B2)).set 14 (A1 ^^^ A2 ^^^ A3)).set 15 (B1 ^^^ B2 ^^^ B3)).set 18 (a0 ^^^ A3)).set 19 (b0 ^^^ B3)).set 20 (a0 ^^^ A2)).set 21 (b0 ^^^ B2)).set 22 (a0 ^^^ A2 ^^^ A3)).set 23 (b0 ^^^ B2 ^^^ B3)).set 24 (a0 ^^^ A1)).set 25 (b0 ^^^ B1)).set 26 (a0 ^^^ A1 ^^^ A3)).set 27 (b0 ^^^ B1 ^^^ B3)).set 28 (a0 ^^^ A1 ^^^ A2)).set 29 (b0 ^^^ B1 ^^^ B2)).set 30 (a0 ^^^ A1 ^^^ A2 ^^^ A3)).set 31 (b0 ^^^ B1 ^^^ B2 ^^^ B3)) = wsX a0 b0 A1 B1 A2 B2 A3 B3 := by
  match ws, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31], _ => simp [wsX, List.set]

end AesGcmDebianAll.C4.In

end
end

section
section
/-! # `gcm_init_4bit` meets its contract -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace AesGcmDebianAll.C4.In

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D AesGcmDebianAll.C4

theorem and15 (n : Nat) : n &&& 15 = n % 16 := by
  rw [show (15:Nat) = 2^4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
theorem al_sub (x : BitVec 64) (hal : x &&& 15#64 = 0#64) : (x + 0xffffffffffffffe0#64) &&& 15#64 = 0#64 := by
  have h := congrArg BitVec.toNat hal
  have h15 : (15#64).toNat = 15 := rfl
  rw [BitVec.toNat_and, h15, and15] at h
  have hc : (0xffffffffffffffe0#64).toNat = 18446744073709551584 := rfl
  have h0 : (0#64).toNat = 0 := rfl
  rw [h0] at h
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, hc, h15, and15, h0]
  omega

theorem lookup_init : lookup "gcm_init_4bit [libcrypto_lib_gcm128]" opensslDebianAesGcmAllText.symbols =
    some F := by
  unfold opensslDebianAesGcmAllText F; decide +kernel

theorem init_ok : internalOk "gcm_init_4bit [libcrypto_lib_gcm128]" (fun _ _ => init4Spec 32) := by
  refine internalOk_of F lookup_init (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  obtain ⟨ro, H, ht⟩ := x
  simp only [init4Spec] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hlen, hpre⟩ := hpre
  obtain ⟨ws, hws, rfl⟩ := bytes_words 32 ht (by omega)
  set X0 := s0.readReg64 .x0 with hX0
  set X1 := s0.readReg64 .x1 with hX1
  have e0 : s0 = mkS s0 (A pl 0) s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs := by
    have hpc' : s0.pc = A pl 0 := by rw [hpc]; simp [A]
    rw [← hpc']
    exact (mkS_self s0).symm
  have rd : ∀ i : BitVec 5, i ≠ 31#5 → s0.readReg64 (.gpr i) = s0.regs.regs i :=
    fun i hi => readGpr_eq s0 i hi
  have h0 : s0.regs.regs 0#5 = X0 := (rd 0#5 (by decide)).symm
  have h1 : s0.regs.regs 1#5 = X1 := (rd 1#5 (by decide)).symm
  have eS : s0.sp - BitVec.ofNat 64 32 = s0.sp + 0xffffffffffffffe0#64 := by bv_omega
  have hal2 : ((s0.sp + 0xffffffffffffffe0#64) &&& 0b1111#64) = 0#64 := al_sub _ hal
  -- the precondition as `IV`
  have h1' : s0.mem ⊨ stackFrame s0 32 ∗
      ((X0 ↦ₛ ws.flatMap unpack64) ∗ bytesIn ro X1 (hNative H) ∗ (roData pl ∗ R)) :=
    Satisfies.of_eq hpre (by ac_rfl)
  have h2 := sat_sep_mono h1' (region_cells (s0.sp - BitVec.ofNat 64 32))
  rw [sepExists_sepConj] at h2
  obtain ⟨w0, h2⟩ := sat_sepExists.mp h2
  rw [sepExists_sepConj] at h2
  obtain ⟨w1, h2⟩ := sat_sepExists.mp h2
  rw [sepExists_sepConj] at h2
  obtain ⟨w2, h2⟩ := sat_sepExists.mp h2
  rw [sepExists_sepConj] at h2
  obtain ⟨w3, h2⟩ := sat_sepExists.mp h2
  rw [eS] at h2
  have hs : s0.mem ⊨ IV X0 (s0.sp + 0xffffffffffffffe0#64) ws w0 w1 w2 w3
      (bytesIn ro X1 (hNative H) ∗ (roData pl ∗ R)) := by
    unfold IV
    exact sat_pure_sep.mpr ⟨hws, Satisfies.of_eq h2 (by ac_rfl)⟩
  have hreach := init_run (cpu := cpu) (ex := ex) hE hrun hCL s0.regs.regs s0.pstate hal hal2 X0 X1
    (H.extractLsb' 64 64) (H.extractLsb' 0 64) (lvH H 1).1 (lvH H 1).2 (lvH H 2).1 (lvH H 2).2
    (lvH H 3).1 (lvH H 3).2 rfl rfl rfl rfl rfl rfl ws w0 w1 w2 w3 (roData pl ∗ R) ro H rfl rfl h0 h1 hs
  suffices Reach cpu (P pl ex) (mkS s0 (A pl 0) s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs)
      (Done pl ((fun _ _ => init4Spec 32) cpu pl) (ro, H, ws.flatMap unpack64) R s0) by
    rwa [← e0] at this
  refine Reach.mono hreach ?_
  rintro _ ⟨r', ps', M, rfl, hC, hk, hM⟩
  refine done_of_mkS (s1 := s0) hrun (hk 30#5 (by decide)) rfl
    (fun k h1 h2 => hk k ⟨h1, by omega⟩) (fun _ _ _ => rfl) ?_
  simp only [init4Spec]
  unfold IV at hM
  rw [ws_set_eq ws hws, show wsX (H.extractLsb' 64 64) (H.extractLsb' 0 64) (lvH H 1).1 (lvH H 1).2
    (lvH H 2).1 (lvH H 2).2 (lvH H 3).1 (lvH H 3).2 = wsF H from wsX_eq H, ← htable4_eq] at hM
  rw [sat_pure_sep] at hM
  obtain ⟨-, hM⟩ := hM
  have h3 : M ⊨ Cells (s0.sp + 0xffffffffffffffe0#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
      (s0.regs.regs 19#5) (s0.regs.regs 20#5) ∗
      ((X0 ↦ₛ htable4 H) ∗ bytesIn ro X1 (hNative H) ∗ (roData pl ∗ R)) :=
    Satisfies.of_eq hM (by ac_rfl)
  have h4 := sat_sep_mono h3 (cells_region _ _ _ _ _)
  rw [← eS] at h4
  have h4' : M ⊨ stackFrame s0 32 ∗ ((X0 ↦ₛ htable4 H) ∗ bytesIn ro X1 (hNative H) ∗ (roData pl ∗ R)) := h4
  rw [← hX0, ← hX1]
  exact Satisfies.of_eq h4' (by ac_rfl)

end AesGcmDebianAll.C4.In

end
end

section
section
set_option autoImplicit false

namespace AesGcmDebianAll

theorem internalOk_gcm_init_4bit :
    internalOk "gcm_init_4bit [libcrypto_lib_gcm128]" (fun _ _ => init4Spec 32) :=
  C4.In.init_ok

end AesGcmDebianAll

end
end

section
open AesGcmDebianAll

theorem solution :
    internalOk "gcm_init_4bit [libcrypto_lib_gcm128]" (fun _ _ => init4Spec 32) := by
  apply AesGcmDebianAll.internalOk_gcm_init_4bit <;> assumption

end
