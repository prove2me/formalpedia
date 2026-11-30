-- Prove2me | solution 1 for AesGcmDebianCt.reaches_ret_aes_v8_ctr32_encrypt_blocks_unroll12_eor3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T02:49:18.026621+00:00
-- url     : https://prove2.me/submissions/75cb3ea7-a6ce-43c5-8d90-e0fbc2fcb6a2

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Mathlib.Data.List.Induction
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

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

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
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

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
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

/-- `AESE`, `AESD`, `AESMC`, `AESIMC`. -/
theorem ex_aes (op : AesOp) (d n : BitVec 5) :
    execInstWithSvc svc (.aes op d n) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (evalAesOp op (v d) (v n))) := by
  simp [execInstWithSvc]

/-- `EOR3 Vd.16B, Vn.16B, Vm.16B, Va.16B`. -/
theorem ex_eor3 (d n k a : BitVec 5) :
    execInstWithSvc svc (.cryptoSha3FourReg false k a n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ^^^ v k ^^^ v a)) := by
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

theorem ex_ld1_3_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 3 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 48#64)) sp ps m
        (upd (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) (t + 1#5 + 1#5)
          (m.read128 (r n + 16#64 + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_4_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 64 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 4 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 64#64)) sp ps m
        (upd (upd (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64)))
          (t + 1#5 + 1#5) (m.read128 (r n + 16#64 + 16#64))) (t + 1#5 + 1#5 + 1#5)
          (m.read128 (r n + 16#64 + 16#64 + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_st1_1_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

theorem ex_st1_2_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 32 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 2 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 32#64)) sp ps
        ((m.write128 (r n) (v t)).write128 (r n + 16#64) (v (t + 1#5))) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

theorem ex_st1_4_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 64 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 4 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 64#64)) sp ps
        ((((m.write128 (r n) (v t)).write128 (r n + 16#64) (v (t + 1#5))).write128
          (r n + 16#64 + 16#64) (v (t + 1#5 + 1#5))).write128 (r n + 16#64 + 16#64 + 16#64)
          (v (t + 1#5 + 1#5 + 1#5))) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

/-- `STP Dt1, Dt2, [SP, #off]!` (saving `d8`–`d15`). -/
theorem ex_stpd_pre_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stpSimd .D64 a b (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps
        ((m.write64 (sp + off) ((v a).truncate 64)).write64 (sp + off + 8#64) ((v b).truncate 64))
        v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hal, h1, h2]

theorem ex_stpd_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stpSimd .D64 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (sp + off) ((v a).truncate 64)).write64 (sp + off + 8#64) ((v b).truncate 64))
        v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hal, h1, h2]

theorem ex_ldpd_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead (sp + off) 8 = true) (h2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldpSimd .D64 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd v a ((m.read64 (sp + off)).zeroExtend 128)) b
          ((m.read64 (sp + off + 8#64)).zeroExtend 128)) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hal, h1, h2]

theorem ex_ldpd_post_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead sp 8 = true) (h2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldpSimd .D64 a b (.PostIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps m
        (upd (upd v a ((m.read64 sp).zeroExtend 128)) b ((m.read64 (sp + 8#64)).zeroExtend 128)) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hal, h1, h2]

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

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

end AesGcmCtFw

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Relocation pairs, through the words -/

/-! ## The engine of the provider context -/

/-! ## The provider table in the data object -/

end AesGcmCtFw
end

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

/-! ## The observation of one step -/

/-! ## Stop conditions -/

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesGcmCtFw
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

end AesGcmCtFw
end

section
/-! # Two runs agreeing on public registers

`Ag P fl s₁ s₂`: equal `sp`, equal general registers in `P`, and equal flags when `fl`. An
instruction passes `checkStep P fl` when everything it reads (the registers that decide an address
or a result, and the flags if it uses them) is public; it then leaks the same values in both runs,
and its results are public again (`ag_step`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

end AesGcmCtFw
end

section
/-! # What a block may change in memory

`Dlt W m₀ m`: `m` has the permissions of `m₀`, and the same bytes outside `W`. The writes of a
block lie in the writable ranges its permission check was given (`block_dlt`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw

end AesGcmCtFw
end

section
/-! # The footprint comes back

A run that changes only bytes of four owned regions leaves a memory satisfying the same separating
conjunction with new contents of those regions (`back4`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw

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

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-! ## Hooked external functions -/

end step

end AesGcmCtFw
end

section
/-! # The block rule with public registers only

`oe_chainT`: two runs that agree on `pc`, `sp`, the public registers `P` (and the flags when `fl`)
run a straight-line block passing `checkRun` — every address and flag use depends on public values
only — and both permitted (`chain`, from `chain_fast` or the `ex_*` shapes). They reveal the same
observations, and afterwards agree on the registers `checkRun` computes. The block may contain
only the instructions of `pubOk` (SIMD and its loads/stores, integer ALU). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj Leakage

section
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}

end
end AesGcmCtFw
end

section
/-! # One owned region comes back

A run that changes only bytes of one owned region leaves a memory satisfying the same separating
conjunction with new contents of that region (`back1`). -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj

end AesGcmCtFw
end

section

end

section
/-! # Lockstep: two runs that follow one single-run walk each

`Run p Q s`: from `s` the program reaches a `ret` without executing another one, and the state
after that `ret` satisfies `Q` (the walk of one run, as in a functional proof).

`lock`: if every instruction of a code region passes a computed check against an annotation
`T : offset → public registers, flags`, then two such runs from states agreeing on the annotated
registers go through the same instructions and reveal the same observations up to their returns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw Leakage
open AesGcmDebianCt (arity opensslDebianAesGcmCtLib)

def isRet : Instr → Bool
  | .ret _ => true
  | _ => false

inductive Run (p : Program) (Q : State → Prop) : State → Prop
  | ret {s : State} {r : Reg} (hrun : s.status = .Running)
      (hf : p.fetchMem s.mem s.pc = some (.ret r))
      (h : Q (execInstWithSvc (evalSvc p.svc) (.ret r) s)) : Run p Q s
  | step {s : State} {i : Instr} (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i)
      (hn : isRet i = false) (h : Run p Q (execInstWithSvc (evalSvc p.svc) i s)) : Run p Q s

/-! ## Public registers as a bit mask -/

/-! ## The transfer of one non-branch instruction -/

/-! ## Branches and the lockstep -/

section
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop} {Q₁ Q₂ : State → Prop}

end
end AesGcmCtAes

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw Leakage
open AesGcmDebianCt (arity opensslDebianAesGcmCtLib opensslDebianAesGcmCtText)

end AesGcmCtAes
end

section
/-! `Reach p s Q` with the rules of the single-run framework, as `Run`: the walks ported from the
functional proofs end at the `ret` (`Reach.ret`). -/

set_option autoImplicit false

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw

def Reach (p : Program) (s : State) (Q : State → Prop) : Prop := Run p Q s

theorem Reach.congr {p : Program} {s s' : State} {Q : State → Prop} (h : s' = s)
    (hr : Reach p s' Q) : Reach p s Q := h ▸ hr

theorem Reach.mk {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hn : isRet i = false := by rfl) : Reach p (mkS s0 pc r sp ps m v) Q :=
  Run.step (s := mkS s0 pc r sp ps m v) hrun hf hn h

theorem Reach.mkC {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hn : isRet i = false := by rfl) : Reach p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v)
      (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) := Step.exec hrun hf
  exact Reach.mk hrun hf (h (codeLoaded_steps (Steps.step hst (Steps.refl _)) hCL)) hn

theorem Reach.ret {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {x : Reg} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some (.ret x))
    (h : Q (execInstWithSvc (evalSvc p.svc) (.ret x) (mkS s0 pc r sp ps m v))) :
    Reach p (mkS s0 pc r sp ps m v) Q :=
  Run.ret (s := mkS s0 pc r sp ps m v) hrun hf h

end AesGcmCtAes
end

section
/-! `adrp_add` of the framework, for walks that end at the `ret` (text copied from
`Solutions.AesGcmDebianCtFw.Reloc`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes

open AesGcmCtFw
open Arm64 Arm64.Obj AesGcmDebianCt

/-! ## GOT accesses -/


end AesGcmCtAes

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebianCt

/-- The state after the last `ret` is running, so a returned outcome is the only one left. -/
theorem Run.mono_running {p : Program} {Q Q' : State → Prop} {s : State} (h : Run p Q s)
    (hq : ∀ f, Q f → f.status = .Running → Q' f) : Run p Q' s := by
  induction h with
  | @ret s r hrun hf k =>
    refine Run.ret hrun hf (hq _ k ?_)
    exact hrun
  | step hrun hf hn _ ih => exact Run.step hrun hf hn ih

end AesGcmCtAes

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebianCt

end AesGcmCtAes

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebianCt

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ R)


theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ R) :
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


end AesGcmCtAes
end

section
/-! # The counter-mode walk for arbitrary round keys

The constant-time contract allows any 244 `AES_KEY` bytes with a valid round count, so the walk's
"key" is the schedule itself: `encK ks` is the AES cipher with the round keys stored in `ks`. -/

set_option autoImplicit false

namespace AesGcmDebian.Ctr

open AesGcmDebianCt

/-- The cipher with the round keys and the round count of the `AES_KEY` bytes `ks`. -/
def encK (ks b : List (BitVec 8)) : List (BitVec 8) :=
  AesGcmDebian.Fips197.cipher b (roundsOf ks) (ks.take (16 * (roundsOf ks + 1)))

end AesGcmDebian.Ctr

namespace AesGcmCtAes.Ctr

open Arm64 AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost)

/-- `ks` has a valid round count, stored at offset 240; `key` is `ks` itself. -/
def KeySchedOk (key ks : List (BitVec 8)) : Prop :=
  KsOk key ∧ ks.length = 244 ∧ ks = key ∧ ks.drop 240 = leBytes 4 (BitVec.ofNat 32 (roundsOf key))

theorem keySched_of {ks : List (BitVec 8)} (h : KsOk ks) : KeySchedOk ks ks := by
  refine ⟨h, h.1, rfl, ?_⟩
  have hl : ks.length = 244 := h.1
  have e : ks.drop 240 = [ks.getD 240 0, ks.getD 241 0, ks.getD 242 0, ks.getD 243 0] := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    have : i < 4 := by simpa using h2
    simp only [List.getElem_drop]
    interval_cases i <;> simp [List.getD_eq_getElem?_getD, hl]
  have r : roundsOf ks = (((0 * 256 + (ks.getD 243 0).toNat) * 256 + (ks.getD 242 0).toNat) * 256 +
      (ks.getD 241 0).toNat) * 256 + (ks.getD 240 0).toNat := by
    unfold roundsOf uAt
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldr_cons, List.foldr_nil,
      Nat.add_zero]
  have small : roundsOf ks < 256 := by rcases h.2 with k | k | k <;> omega
  have b0 := (ks.getD 240 0).isLt
  have b1 := (ks.getD 241 0).isLt
  have b2 := (ks.getD 242 0).isLt
  have b3 := (ks.getD 243 0).isLt
  have z1 : ks.getD 241 0 = 0#8 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have z2 : ks.getD 242 0 = 0#8 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have z3 : ks.getD 243 0 = 0#8 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have z0 : ks.getD 240 0 = BitVec.ofNat 8 (roundsOf ks) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  rw [e, z1, z2, z3, z0]
  rcases h.2 with k | k | k <;> rw [k] <;> decide +kernel

/-- The counter-mode contract with a `frame`-byte stack frame; the output is some function of the
inputs. -/
def ctr32Spec (frame : Nat) :
    Spec (Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (io, roK, roV, key, ks, x, o, ivb) =>
      ⌜KeySchedOk key ks ∧ 1 ≤ (s0.readReg64 .x2).toNat ∧ x.length = 16 * (s0.readReg64 .x2).toNat ∧
          x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧ ivb.length = 16⌝ ∗
        ioPre io (s0.readReg64 .x0) (s0.readReg64 .x1) x o ∗ bytesIn roK (s0.readReg64 .x3) ks ∗
        bytesIn roV (s0.readReg64 .x4) ivb ∗ stackFrame s0 frame
  post g s0 _ :=
    match g with
    | (io, roK, roV, _, ks, x, _, ivb) =>
      ∃∗ y : List (BitVec 8), ⌜y.length = x.length⌝ ∗
        ioPost io (s0.readReg64 .x0) (s0.readReg64 .x1) x y ∗
        bytesIn roK (s0.readReg64 .x3) ks ∗ bytesIn roV (s0.readReg64 .x4) ivb ∗ stackFrame s0 frame

end AesGcmCtAes.Ctr
end

section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmCtFw (P)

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

section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj
open AesGcmCtFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

variable {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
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
  have _ := (@AesGcmCtFw.lo, @AesGcmCtFw.hi, @AesGcmCtFw.pm, @AesGcmCtFw.revD)
  have _ := @AesGcmCtFw.trunc64_eq_lo
  have _ := @AesGcmCtFw.ext8_eq
  have _ := @AesGcmCtFw.lo_append
  have _ := @AesGcmCtFw.hi_append
  have _ := @AesGcmCtFw.hi_lo_self
  ⟨()⟩

end AesGcmPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmCtFw (lo hi revD lo_append hi_append)

theorem extract_extract {w : Nat} (v : BitVec w) (s n t k : Nat) (h : t + k ≤ n) :
    (v.extractLsb' s n).extractLsb' t k = v.extractLsb' (s + t) k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  have : i < n - t := by omega
  simp [hi, show t + i < n by omega, Nat.add_assoc]

/-- Byte `j` (little-endian) of `v`. -/
abbrev byte {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

theorem byte_append_lo {n k : Nat} (x : BitVec n) (y : BitVec k) (s : Nat) (h : s + 8 ≤ k) :
    (x ++ y).extractLsb' s 8 = y.extractLsb' s 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show s + i < k by omega]

theorem byte_append_hi {n k : Nat} (x : BitVec n) (y : BitVec k) (s : Nat) (h : k ≤ s) :
    (x ++ y).extractLsb' s 8 = x.extractLsb' (s - k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show ¬ s + i < k by omega, show s + i - k = s - k + i by omega]

theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    byte (m.read64 a) j = m.read8 (a + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [byte, BitVec.getLsbD_extractLsb', Memory.read64, BitVec.getLsbD_append]
  interval_cases j <;> interval_cases i <;> simp

theorem read32_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 4) :
    byte (m.read32 a) j = m.read8 (a + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [byte, BitVec.getLsbD_extractLsb', Memory.read32, BitVec.getLsbD_append]
  interval_cases j <;> interval_cases i <;> simp

theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    byte (m.read128 a) j = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [byte, Memory.read128]
  by_cases h : j < 8
  · rw [byte_append_lo _ _ _ (by omega)]
    exact read64_byte m a j h
  · rw [byte_append_hi _ _ _ (by omega), show 8 * j - 64 = 8 * (j - 8) by omega]
    have := read64_byte m (a + 8#64) (j - 8) (by omega)
    simp only [byte] at this
    rw [this, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    congr 3; omega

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
/-! # CTR mode: `GCTR` block by block, and the counter word in a vector register

Shared by the two `aes_v8_ctr32_encrypt_blocks*` proofs. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebian.Ctr

open AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

/-- Output block `i`: the input block XORed with the encrypted counter `inc32^i(icb)`. -/
def outBlk (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (i : Nat) :
    List (BitVec 8) :=
  xorBytes ((x.drop (16 * i)).take 16) (encK key (bytesOfBlock (incN i icb)))

/-- The first `n` output blocks. -/
def out (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat) :
    List (BitVec 8) :=
  (List.range n).flatMap (outBlk key icb x)

theorem incN_succ (n : Nat) (X : BitVec 128) : incN (n + 1) X = inc32 (incN n X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact ih (inc32 X)

theorem out_succ (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat) :
    out key icb x (n + 1) = out key icb x n ++ outBlk key icb x n := by
  simp [out, List.range_succ, List.flatMap_append]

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

section
/-! # Instruction lemmas not in the shared framework -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

/-- A 32-bit value in a general register. -/
def W (w : BitVec 32) : BitVec 64 := w.setWidth 64
/-- The `W` view of a register. -/
def L (x : BitVec 64) : BitVec 32 := x.setWidth 32

theorem L_W (w : BitVec 32) : L (W w) = w := by
  unfold L W
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 64 by omega]

theorem rev_eq (x : BitVec 32) :
    (((rev32_64 ((x.setWidth 64))).truncate 32).zeroExtend 64) = (bswap32 x).setWidth 64 := by
  have h : (rev32_64 (x.setWidth 64)).truncate 32 = bswap32 x := by
    unfold bswap32 rev32_64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    interval_cases i <;> simp
  rw [h]

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_addw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (W (L (r n) + imm.setWidth 32))) sp ps m v := by
  have e : (imm.zeroExtend 64).truncate 32 = imm.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; have := imm.isLt; simp
  have a : ∀ x y : BitVec 32, (AddWithCarry32 x y false).1 = x + y := by
    intro x y; apply BitVec.eq_of_toNat_eq; simp [AddWithCarry32, BitVec.toNat_add, Nat.add_comm]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, a, e, W, L,
    hd, hn]

theorem ex_subw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (W (L (r n) - imm.setWidth 32))) sp ps m v := by
  have e : (imm.zeroExtend 64).truncate 32 = imm.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; have := imm.isLt; simp
  have a : ∀ x y : BitVec 32, (AddWithCarry32 x (~~~y) true).1 = x - y := by
    intro x y; apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
    have := x.isLt; have := y.isLt; omega
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, a, e, W, L,
    hd, hn]

theorem ex_rev32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (W (bswap32 (L (r n))))) sp ps m v := by
  have e : execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      (((mkS s0 pc r sp ps m v).writeReg64 (.gpr d)
        (((rev32_64 ((L ((mkS s0 pc r sp ps m v).readReg64 (.gpr n))).setWidth 64)).truncate
          32).zeroExtend 64)).advancePC) := by
    simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, L, execDataProc1]
    try rfl
  rw [e, rev_eq, mkS_readGpr, if_neg hn, mkS_writeGpr, if_neg hd]
  rfl

theorem ex_movw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (W (L (r n)))) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, W, L, hd, hn]

theorem ex_vmov (d n : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 n 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n)) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  have : execInstWithSvc svc (.simdThreeSame true false 2#2 n 3#5 n d) (mkS s0 pc r sp ps m v) =
      ((mkS s0 pc r sp ps m v).writeVReg128 d (v n ||| v n)).advancePC := rfl
  rw [this, BitVec.or_self]

theorem ins3_eq (old : BitVec 128) (w : BitVec 32) :
    (old &&& ~~~(((1#128 <<< 32) - 1#128) <<< (3 * 32))) |||
      ((w.setWidth 128 &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) = setTop old w := by
  have e : ((1#128 <<< 32) - 1#128) = BitVec.ofNat 128 (2 ^ 32 - 1) := rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold setTop
  rw [BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 96
  · simp [h, hi, show i < 3 * 32 by omega, -BitVec.getLsbD_eq_getElem]
  · have h1 : ¬ i < 3 * 32 := by omega
    have h2 : i - 3 * 32 < 32 := by omega
    have h3 : i - 3 * 32 < 128 := by omega
    have h4 : i - 96 = i - 3 * 32 := by omega
    simp [h, hi, h1, h2, h3, h4, -BitVec.getLsbD_eq_getElem]

theorem ex_ins3 (d n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.simdInsDup true false 28#5 3#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (setTop (v d) (L (r n)))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← ins3_eq]
  have g : Reg.fromZRBits n = .gpr n := by simp [Reg.fromZRBits, hn]
  have e : execInstWithSvc svc (.simdInsDup true false 28#5 3#4 n d) (mkS s0 pc r sp ps m v) =
      ((mkS s0 pc r sp ps m v).writeVReg128 d
        ((v d &&& ~~~(((1#128 <<< 32) - 1#128) <<< (3 * 32))) |||
          ((((mkS s0 pc r sp ps m v).readReg64 (Reg.fromZRBits n)).setWidth 128 &&&
            ((1#128 <<< 32) - 1#128)) <<< (3 * 32)))).advancePC := by
    with_unfolding_all rfl
  rw [e, g]
  have f : ((r n).setWidth 128 &&& ((1#128 <<< 32) - 1#128)) =
      ((L (r n)).setWidth 128 &&& ((1#128 <<< 32) - 1#128)) := by
    have e : ((1#128 <<< 32) - 1#128) = BitVec.ofNat 128 (2 ^ 32 - 1) := rfl
    rw [e]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold L
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32
    · simp [h, show i < 64 by omega, hi]
    · simp [h]
  rw [mkS_readGpr, if_neg hn, f]

theorem ex_subs64 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_subs32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS (.gpr d) (.gpr d) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (W (AddWithCarry32 (L (r d)) (~~~((imm.zeroExtend 64).truncate 32)) true).1)) sp
        (AddWithCarry32 (L (r d)) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, W, L]

theorem ex_ldr32 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (W (m.read32 (r n + off)))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg, W]

theorem ex_ldr_post_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead sp 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 sp)) (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_st1_3_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 3 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 48#64)) sp ps
        (((m.write128 (r n) (v t)).write128 (r n + 16#64) (v (t + 1#5))).write128
          (r n + 16#64 + 16#64) (v (t + 1#5 + 1#5))) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

end exec

end AesGcmCtAes.Ctr32U12
end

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

section
/-! # The run's data, the memory invariant and the AES rounds on several registers -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.Fips197 AesGcmDebian.Sp80038D AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

/-- `Placeable`, wrapped so the kernel need not unfold the library to type a structure field. -/
def Plc (pl : Placement) : Prop := opensslDebianAesGcmCtLib.Placeable pl

/-- `CodeLoaded`, wrapped likewise. -/
def Loaded (pl : Placement) (ex : String → Option (State → State)) (m : Memory) : Prop :=
  (P pl ex).CodeLoaded m

/-- The fixed data of a run. `ip`: the input is overwritten in place. -/
structure Ctx where
  pl : Placement
  ex : String → Option (State → State)
  s0 : State
  hP : Plc pl
  hrun : s0.status = .Running
  X0 : BitVec 64
  X1 : BitVec 64
  X3 : BitVec 64
  F : BitVec 64
  key : List (BitVec 8)
  ks : List (BitVec 8)
  x : List (BitVec 8)
  ivb : List (BitVec 8)
  iv : BitVec 128
  n : Nat
  ip : Bool
  G : SepProp
  hks : KeySchedOk key ks
  hx : x.length = 16 * n
  hn : x.length ≤ 2 ^ 36
  hiv : leBytes 16 iv = ivb
  hivl : ivb.length = 16
  hin : ∀ (m : Memory) (buf fr : List (BitVec 8)), (m ⊨ (X1 ↦ₛ buf) ∗ (F ↦ₛ fr) ∗ G) →
    buf.length = 16 * n → ∀ j, (ip = true → buf.drop (16 * j) = x.drop (16 * j)) →
    ∀ i, j ≤ i → i < n → m.canRead (X0 + BitVec.ofNat 64 (16 * i)) 16 = true ∧
      L16 (m.read128 (X0 + BitVec.ofNat 64 (16 * i))) = (x.drop (16 * i)).take 16
  hkey : ∀ (m : Memory) (buf fr : List (BitVec 8)), (m ⊨ (X1 ↦ₛ buf) ∗ (F ↦ₛ fr) ∗ G) →
    Readable m X3 ks
  hk0 : Readable s0.mem X3 ks

namespace Ctx

variable (c : Ctx)

abbrev Nr : Nat := roundsOf c.key

theorem nr : c.Nr = 10 ∨ c.Nr = 12 ∨ c.Nr = 14 := by
  exact c.hks.1.2

theorem nr_ks : 16 * (c.Nr + 1) ≤ c.ks.length := by
  rw [c.hks.2.1]; rcases c.nr with h | h | h <;> omega

/-- Round key `i`. -/
def K (i : Nat) : BitVec 128 := c.s0.mem.read128 (c.X3 + BitVec.ofNat 64 (16 * i))

/-- The counter register of block `i`. -/
def cv (i : Nat) : BitVec 128 := ctrReg c.iv (ctr0 c.iv + BitVec.ofNat 32 i)

/-- The counter word of block `i`. -/
def cw (i : Nat) : BitVec 32 := ctr0 c.iv + BitVec.ofNat 32 i

abbrev icb : BitVec 128 := blockOfBytes c.ivb

/-- The memory with the first `j` output blocks written and `fr` in the stack frame. -/
def Mem (m : Memory) (j : Nat) (fr : List (BitVec 8)) : Prop :=
  ∃ buf : List (BitVec 8), buf.length = 16 * c.n ∧ buf.take (16 * j) = out c.key c.icb c.x j ∧
    (c.ip = true → buf.drop (16 * j) = c.x.drop (16 * j)) ∧
    (m ⊨ (c.X1 ↦ₛ buf) ∗ (c.F ↦ₛ fr) ∗ c.G)

end Ctx

theorem L16_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    L16 (m.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  apply List.ext_getElem (by simp [L16, AesGcmDebian.leBytes]; omega)
  intro j h1 h2
  have hj : j < 16 := by simpa [L16, AesGcmDebian.leBytes] using h1
  simp only [L16, AesGcmDebian.leBytes, List.getElem_map, List.getElem_range, List.getElem_take,
    List.getElem_drop]
  exact read128_of h off hn j hj

theorem eq_of_L16 {a b : BitVec 128} (h : L16 a = L16 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := List.getElem_of_eq h (show i / 8 < (L16 a).length by simp [L16, AesGcmDebian.leBytes]; omega)
  simp only [L16, AesGcmDebian.leBytes, List.getElem_map, List.getElem_range] at this
  have e := congrArg (fun x => x.getLsbD (i % 8)) this
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 8),
    show 8 * (i / 8) + i % 8 = i by omega] using e

namespace Ctx

variable (c : Ctx)

/-- The round keys read from any memory of the run. -/
theorem key_read {m : Memory} {j : Nat} {fr : List (BitVec 8)} (h : c.Mem m j fr) (i : Nat)
    (hi : i ≤ c.Nr) :
    m.canRead (c.X3 + BitVec.ofNat 64 (16 * i)) 16 = true ∧
      m.read128 (c.X3 + BitVec.ofNat 64 (16 * i)) = c.K i := by
  obtain ⟨buf, _, _, _, hm⟩ := h
  have r := c.hkey m buf fr hm
  have := c.nr_ks
  refine ⟨canRead_slice r _ _ (by omega), eq_of_L16 ?_⟩
  rw [K, L16_read r _ (by omega), L16_read c.hk0 _ (by omega)]

theorem input {m : Memory} {j : Nat} {fr : List (BitVec 8)} (h : c.Mem m j fr) (i : Nat)
    (hi : j ≤ i) (hin : i < c.n) :
    m.canRead (c.X0 + BitVec.ofNat 64 (16 * i)) 16 = true ∧
      L16 (m.read128 (c.X0 + BitVec.ofNat 64 (16 * i))) = (c.x.drop (16 * i)).take 16 := by
  obtain ⟨buf, hl, _, hip, hm⟩ := h
  exact c.hin m buf fr hm hl j hip i hi hin

/-- The value stored as output block `i`, from the input block `d`. -/
theorem outval (d : BitVec 128) (i : Nat) (hd : L16 d = (c.x.drop (16 * i)).take 16) :
    L16 (d ^^^ c.K c.Nr ^^^ evalAesOp .AESE (wst c.K (c.cv i) (c.Nr - 1)) (c.K (c.Nr - 1))) =
      outBlk c.key c.icb c.x i := by
  have hnr := c.nr
  have hks := c.nr_ks
  have hk : ∀ j, j ≤ c.Nr → L16 (c.K j) = ((c.key.take (16 * (c.Nr + 1))).drop (16 * j)).take 16 := by
    intro j hj
    rw [K, L16_read c.hk0 _ (by omega)]
    have e : c.ks.take (16 * (c.Nr + 1)) = c.key.take (16 * (c.Nr + 1)) := by
      rw [c.hks.2.2.1]
    rw [← e, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hp : L16 (c.cv i) = bytesOfBlock (incN i c.icb) :=
    leBytes_ctrReg c.iv c.ivb c.hivl c.hiv i
  have e : d ^^^ c.K c.Nr ^^^ evalAesOp .AESE (wst c.K (c.cv i) (c.Nr - 1)) (c.K (c.Nr - 1)) =
      d ^^^ (evalAesOp .AESE (wst c.K (c.cv i) (c.Nr - 1)) (c.K (c.Nr - 1)) ^^^ c.K c.Nr) := by
    rw [BitVec.xor_assoc]; congr 1; exact BitVec.xor_comm _ _
  rw [e, L16_xor, hd, cipher_eq (bytesOfBlock (incN i c.icb)) (c.key.take (16 * (c.Nr + 1))) c.Nr (by omega)
    c.K (c.cv i) hp hk]
  rfl

/-- Storing output block `j`. -/
theorem store {m : Memory} {j : Nat} {fr : List (BitVec 8)} (h : c.Mem m j fr) (hj : j < c.n)
    (w : BitVec 128) (hw : L16 w = outBlk c.key c.icb c.x j) :
    m.canWrite (c.X1 + BitVec.ofNat 64 (16 * j)) 16 = true ∧
      c.Mem (m.write128 (c.X1 + BitVec.ofNat 64 (16 * j)) w) (j + 1) fr := by
  obtain ⟨buf, hl, ht, hip, hm⟩ := h
  have h' := sat_write128 (F := (c.F ↦ₛ fr) ∗ c.G) hm (16 * j) (by omega) w
  have lw : (AesGcmDebian.leBytes 16 w).length = 16 := AesGcmCtFw.leBytes_length _ _
  have lt : (buf.take (16 * j)).length = 16 * j := by simp; omega
  have l2 : (buf.take (16 * j) ++ AesGcmDebian.leBytes 16 w).length = 16 * (j + 1) := by
    rw [List.length_append, lt, lw]; omega
  refine ⟨h'.1, _, ?_, ?_, ?_, h'.2⟩
  · rw [splice_length _ _ _ (by omega), hl]
  · unfold splice
    rw [List.take_left' l2, ht, out_succ, ← hw]
  · intro hp
    unfold splice
    rw [List.drop_left' l2, lw, show 16 * j + 16 = 16 * (j + 1) by omega]
    have := congrArg (List.drop 16) (hip hp)
    rwa [List.drop_drop, List.drop_drop, show 16 * j + 16 = 16 * (j + 1) by omega] at this

end Ctx

/-! ## Rounds on registers -/

/-- One full round: `AESE` then `AESMC`. -/
def rnd (x k : BitVec 128) : BitVec 128 :=
  evalAesOp .AESMC (evalAesOp .AESE x k) (evalAesOp .AESE x k)

theorem wst_succ (K : Nat → BitVec 128) (p : BitVec 128) (t : Nat) :
    wst K p (t + 1) = rnd (wst K p t) (K t) := rfl

/-- The registers `L` hold the states of blocks `j`, `j + 1`, ... after `t` rounds. -/
def St (c : Ctx) (L : List (BitVec 5)) (v : BitVec 5 → BitVec 128) (j t : Nat) : Prop :=
  ∀ (q : Nat) (h : q < L.length), v (L[q]) = wst c.K (c.cv (j + q)) t

theorem St.step {c : Ctx} {L : List (BitVec 5)} {v v' : BitVec 5 → BitVec 128} {j t : Nat}
    {k : BitVec 128} (h : St c L v j t) (hk : k = c.K t)
    (hv : ∀ q (h : q < L.length), v' (L[q]) = rnd (v (L[q])) k) : St c L v' j (t + 1) := by
  intro q hq
  rw [hv q hq, h q hq, hk, wst_succ]

/-- Consecutive pairs `AESE Vi, Vk; AESMC Vi, Vi` for the registers of `L`, from offset `a`. -/
def Pairs (c : Ctx) (kr : BitVec 5) : Nat → List (BitVec 5) → Prop
  | _, [] => True
  | a, l :: L =>
    (∀ m, (P c.pl c.ex).CodeLoaded m →
      (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) = some (.aes .AESE l kr)) ∧
    (∀ m, (P c.pl c.ex).CodeLoaded m →
      (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 (a + 4)) = some (.aes .AESMC l l)) ∧
    Pairs c kr (a + 8) L

section
variable {c : Ctx} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Goal : State → Prop}

/-- One pair. -/
theorem pair1 {a : Nat} {l kr : BitVec 5} (hne : kr ≠ l)
    (h1 : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) = some (.aes .AESE l kr))
    (h2 : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 (a + 4)) = some (.aes .AESMC l l))
    (k : Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4 + 4)) r sp ps m
      (upd v l (rnd (v l) (v kr)))) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  refine Reach.mk c.hrun h1 ?_
  rw [ex_aes, pc4]
  refine Reach.mk c.hrun h2 ?_
  rw [ex_aes, pc4]
  have e : upd (upd v l (evalAesOp .AESE (v l) (v kr))) l (evalAesOp .AESMC
      (upd v l (evalAesOp .AESE (v l) (v kr)) l) (upd v l (evalAesOp .AESE (v l) (v kr)) l)) =
      upd v l (rnd (v l) (v kr)) := by
    funext i
    by_cases h : i = l
    · subst h; simp only [upd_same, rnd]
    · simp only [upd_ne _ _ h]
  rw [e]
  exact k

theorem pairs_run (kr : BitVec 5) (L : List (BitVec 5)) : ∀ (a : Nat) (v : BitVec 5 → BitVec 128),
    Pairs c kr a L → L.Nodup → kr ∉ L → (P c.pl c.ex).CodeLoaded m →
    (∀ v', (∀ i, v' i = if i ∈ L then rnd (v i) (v kr) else v i) →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 8 * L.length)) r sp ps m v')
        Goal) →
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  induction L with
  | nil =>
    intro a v _ _ _ _ k
    exact k v (fun i => by simp)
  | cons l L ih =>
    intro a v hp hnd hkr hCL k
    obtain ⟨h1, h2, hp⟩ := hp
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons, not_or] at hkr
    refine pair1 hkr.1 (h1 m hCL) (h2 m hCL) ?_
    rw [show a + 4 + 4 = a + 8 by omega]
    refine ih (a + 8) _ hp hnd.2 hkr.2 hCL fun v' hv' => ?_
    have e : a + 8 + 8 * L.length = a + 8 * (l :: L).length := by simp; omega
    rw [e]
    refine k v' fun i => ?_
    rw [hv' i, upd_ne _ _ hkr.1]
    by_cases h : i = l
    · subst h
      rw [if_neg hnd.1, if_pos (by simp), upd_same]
    · rw [upd_ne _ _ h]
      simp only [List.mem_cons, h, false_or]

/-- All pairs of a state list: one round further. -/
theorem round_run {kr : BitVec 5} {L : List (BitVec 5)} {a j t : Nat}
    (hp : Pairs c kr a L) (hnd : L.Nodup) (hkr : kr ∉ L) (hCL : (P c.pl c.ex).CodeLoaded m)
    (hs : St c L v j t) (hk : v kr = c.K t)
    (k : ∀ v', St c L v' j (t + 1) → (∀ i, i ∉ L → v' i = v i) →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 8 * L.length)) r sp ps m v')
        Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  refine pairs_run kr L a v hp hnd hkr hCL fun v' hv' => k v' ?_ fun i hi => ?_
  · refine hs.step hk fun q hq => ?_
    rw [hv', if_pos (List.getElem_mem hq)]
  · rw [hv', if_neg hi]

end

theorem subs_gt : ∀ w ∈ [2, 4, 6, 8],
    (AddWithCarry32 (BitVec.ofNat 32 w) (~~~(2#32)) true).1 = BitVec.ofNat 32 (w - 2) ∧
    ConditionHolds .GT (AddWithCarry32 (BitVec.ofNat 32 w) (~~~(2#32)) true).2 = decide (2 < w) := by
  decide +kernel

/-- Key addresses. -/
theorem kadd (X : BitVec 64) (i : Nat) :
    X + BitVec.ofNat 64 (16 * i) + 16#64 = X + BitVec.ofNat 64 (16 * (i + 1)) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; rfl

/-- The code of a round loop at offset `a`, for the state registers `L`. -/
structure LoopCode (c : Ctx) (L : List (BitVec 5)) (a : Nat) (off : BitVec 64) : Prop where
  p1 : Pairs c 2#5 a L
  ld2 : ∀ m, (P c.pl c.ex).CodeLoaded m → (P c.pl c.ex).fetchMem m
      (c.pl.base + BitVec.ofNat 64 (a + 8 * L.length)) =
    some (.simdLdSt1Multi true true 2#2 1 (.gpr 7#5) true 31#5 2#5)
  sub : ∀ m, (P c.pl c.ex).CodeLoaded m → (P c.pl c.ex).fetchMem m
      (c.pl.base + BitVec.ofNat 64 (a + 8 * L.length + 4)) =
    some (.addSubImm .W32 .SUBS (.gpr 6#5) (.gpr 6#5) 2#12 false)
  p2 : Pairs c 3#5 (a + 8 * L.length + 4 + 4) L
  ld3 : ∀ m, (P c.pl c.ex).CodeLoaded m → (P c.pl c.ex).fetchMem m
      (c.pl.base + BitVec.ofNat 64 (a + 8 * L.length + 4 + 4 + 8 * L.length)) =
    some (.simdLdSt1Multi true true 2#2 1 (.gpr 7#5) true 31#5 3#5)
  br : ∀ m, (P c.pl c.ex).CodeLoaded m → (P c.pl c.ex).fetchMem m
      (c.pl.base + BitVec.ofNat 64 (a + 8 * L.length + 4 + 4 + 8 * L.length + 4)) =
    some (.bCond .GT off)
  back : BitVec.ofNat 64 (a + 8 * L.length + 4 + 4 + 8 * L.length + 4) + off = BitVec.ofNat 64 a
  nd : L.Nodup
  n2 : 2#5 ∉ L
  n3 : 3#5 ∉ L

/-- The round loop: from `t = 0` to `t = Nr - 6` rounds. -/
theorem rounds_loop (c : Ctx) {L : List (BitVec 5)} {a : Nat} {off : BitVec 64}
    (C : LoopCode c L a off) (j jm : Nat) (fr : List (BitVec 8)) (m : Memory) (hm : c.Mem m jm fr)
    (hCL : (P c.pl c.ex).CodeLoaded m) (sp : BitVec 64) (Goal : State → Prop) (b : Nat)
    (hb : a + 8 * L.length + 4 + 4 + 8 * L.length + 4 + 4 = b) (d : Nat) :
    ∀ (t : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128),
    t + 2 * (d + 1) = c.Nr - 6 → St c L v j t → v 2#5 = c.K t → v 3#5 = c.K (t + 1) →
    r 7#5 = c.X3 + BitVec.ofNat 64 (16 * (t + 2)) → r 6#5 = W (BitVec.ofNat 32 (c.Nr - 6 - t)) →
    (∀ r' ps' v', St c L v' j (c.Nr - 6) → v' 2#5 = c.K (c.Nr - 6) →
      v' 3#5 = c.K (c.Nr - 6 + 1) → r' 7#5 = c.X3 + BitVec.ofNat 64 (16 * (c.Nr - 6 + 2)) →
      (∀ i, i ≠ 6#5 → i ≠ 7#5 → r' i = r i) →
      (∀ i, i ∉ L → i ≠ 2#5 → i ≠ 3#5 → v' i = v i) →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 b) r' sp ps' m v') Goal) →
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro t r ps v ht hs h2 h3 h7 h6 cont
    have hnr := c.nr
    refine round_run C.p1 C.nd C.n2 hCL hs h2 fun v1 s1 f1 => ?_
    have r1 := c.key_read hm (t + 2) (by omega)
    refine Reach.mk c.hrun (C.ld2 m hCL) ?_
    rw [ex_ld1_1_post _ 7#5 2#5 (by decide) (by rw [h7]; exact r1.1), pc4, h7, r1.2, kadd]
    refine Reach.mk c.hrun (C.sub m hCL) ?_
    have e6 : Ctr32U12.L (upd r 7#5 (c.X3 + BitVec.ofNat 64 (16 * (t + 2 + 1))) 6#5) =
        BitVec.ofNat 32 (c.Nr - 6 - t) := by
      rw [upd_ne _ _ (show (6#5 : BitVec 5) ≠ 7#5 by decide), h6, L_W]
    have e2 : BitVec.truncate 32 (BitVec.zeroExtend 64 2#12) = 2#32 := by decide
    have mem : c.Nr - 6 - t ∈ [2, 4, 6, 8] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have sv := subs_gt _ mem
    rw [ex_subs32 6#5 (by decide), pc4, e6, e2, sv.1]
    have s1' : St c L (upd v1 2#5 (c.K (t + 2))) j (t + 1) := by
      intro q hq
      have : L[q] ≠ 2#5 := fun e => C.n2 (e ▸ List.getElem_mem hq)
      rw [upd_ne _ _ this]; exact s1 q hq
    have k3 : upd v1 2#5 (c.K (t + 2)) 3#5 = c.K (t + 1) := by
      rw [upd_ne _ _ (by decide), f1 3#5 C.n3, h3]
    refine round_run C.p2 C.nd C.n3 hCL s1' k3 fun v2 s2 f2 => ?_
    have r2 := c.key_read hm (t + 3) (by omega)
    have h7' : upd (upd r 7#5 (c.X3 + BitVec.ofNat 64 (16 * (t + 2 + 1)))) 6#5
        (W (BitVec.ofNat 32 (c.Nr - 6 - t - 2))) 7#5 = c.X3 + BitVec.ofNat 64 (16 * (t + 3)) := by
      rw [upd_ne _ _ (by decide), upd_same]
    refine Reach.mk c.hrun (C.ld3 m hCL) ?_
    rw [ex_ld1_1_post _ 7#5 3#5 (by decide) (by rw [h7']; exact r2.1), pc4, h7', r2.2, kadd]
    refine Reach.mk c.hrun (C.br m hCL) ?_
    rw [ex_bcond, sv.2]
    have s2' : St c L (upd v2 3#5 (c.K (t + 3))) j (t + 2) := by
      intro q hq
      have : L[q] ≠ 3#5 := fun e => C.n3 (e ▸ List.getElem_mem hq)
      rw [upd_ne _ _ this]; exact s2 q hq
    have w2 : upd v2 3#5 (c.K (t + 3)) 2#5 = c.K (t + 2) := by
      rw [upd_ne _ _ (by decide), f2 2#5 C.n2, upd_same]
    have keepr : ∀ (X Y Z : BitVec 64) i, i ≠ 6#5 → i ≠ 7#5 →
        upd (upd (upd r 7#5 X) 6#5 Y) 7#5 Z i = r i := by
      intro X Y Z i a b; rw [upd_ne _ _ b, upd_ne _ _ a, upd_ne _ _ b]
    have keepv : ∀ i, i ∉ L → i ≠ 2#5 → i ≠ 3#5 → upd v2 3#5 (c.K (t + 3)) i = v i := by
      intro i a b d
      rw [upd_ne _ _ d, f2 i a, upd_ne _ _ b, f1 i a]
  · -- last iteration
    have e : c.Nr - 6 = t + 2 := by omega
    rw [decide_eq_false (by omega), if_neg (by decide), pc4, hb]
    refine cont _ _ _ (e ▸ s2') (e ▸ w2) ?_ ?_ (keepr _ _ _) keepv
    · rw [e, upd_same]
    · rw [e, upd_same]
  · rw [decide_eq_true (by omega), if_pos rfl,
      show c.pl.base + BitVec.ofNat 64 (a + 8 * L.length + 4 + 4 + 8 * L.length + 4) + off =
        c.pl.base + BitVec.ofNat 64 a by rw [BitVec.add_assoc, C.back]]
    refine ih (t + 2) _ _ _ (by omega) s2' w2 ?_ ?_ ?_ fun r' ps' v' a1 a2 a3 a4 a5 a6 => ?_
    · rw [upd_same]
    · rw [upd_same]
    · rw [upd_ne _ _ (by decide), upd_same, show c.Nr - 6 - t - 2 = c.Nr - 6 - (t + 2) by omega]
    refine cont r' ps' v' a1 a2 a3 a4 (fun i a b => ?_) (fun i a b d => ?_)
    · rw [a5 i a b]; exact keepr _ _ _ i a b
    · rw [a6 i a b d]; exact keepv i a b d

end AesGcmCtAes.Ctr32U12
end

section
/-! # Loads and stores of the key schedule, the input blocks and the output blocks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.Fips197 AesGcmDebian.Sp80038D AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem canRead_add {m : Memory} : ∀ (n : Nat) (a : BitVec 64) (k : Nat),
    m.canRead a n = true → m.canRead (a + BitVec.ofNat 64 n) k = true → m.canRead a (n + k) = true
  | 0, a, k, _, h => by
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h
    rwa [Nat.zero_add]
  | n + 1, a, k, h1, h2 => by
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_eq_true] at h1
    have e : a + BitVec.ofNat 64 (n + 1) = a + 1#64 + BitVec.ofNat 64 n := by
      rw [BitVec.add_assoc, Nat.add_comm n 1, BitVec.ofNat_add]
    rw [e] at h2
    have ih := canRead_add n (a + 1#64) k (by
      simp only [Memory.canRead, Bool.and_eq_true]; exact ⟨h1.1.2, h1.2.2⟩) h2
    simp only [Memory.canRead, Bool.and_eq_true] at ih
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_eq_true]
    exact ⟨⟨h1.1.1, ih.1⟩, h1.2.1, ih.2⟩

namespace Ctx

variable (c : Ctx)

/-- Input block `i` as the memory `m` holds it. -/
def d (m : Memory) (i : Nat) : BitVec 128 := m.read128 (c.X0 + BitVec.ofNat 64 (16 * i))

/-- Output block `i`, computed from the input read in `m`, for `Nr = t + 6`. -/
def ov (m : Memory) (t i : Nat) : BitVec 128 :=
  c.d m i ^^^ c.K (t + 6) ^^^ evalAesOp .AESE (wst c.K (c.cv i) (t + 5)) (c.K (t + 5))

theorem ov_fold (m : Memory) (t i : Nat) :
    c.d m i ^^^ c.K (t + 6) ^^^ evalAesOp .AESE (wst c.K (c.cv i) (t + 5)) (c.K (t + 5)) =
      c.ov m t i := rfl

theorem ov_ok {m : Memory} {j : Nat} {fr : List (BitVec 8)} (h : c.Mem m j fr) {t : Nat}
    (ht : c.Nr = t + 6) (i : Nat) (hi : j ≤ i) (hin : i < c.n) :
    L16 (c.ov m t i) = outBlk c.key c.icb c.x i := by
  have := c.outval (c.d m i) i (c.input h i hi hin).2
  rw [ht, show t + 6 - 1 = t + 5 by omega] at this
  exact this

theorem canRd {m : Memory} {j : Nat} {fr : List (BitVec 8)} (h : c.Mem m j fr) :
    ∀ (k i : Nat), j ≤ i → i + k ≤ c.n →
      m.canRead (c.X0 + BitVec.ofNat 64 (16 * i)) (16 * k) = true
  | 0, _, _, _ => rfl
  | k + 1, i, hi, hin => by
    rw [show 16 * (k + 1) = 16 + 16 * k by omega]
    refine canRead_add 16 _ _ (c.input h i hi (by omega)).1 ?_
    rw [add_add_ofNat, show 16 * i + 16 = 16 * (i + 1) by omega]
    exact canRd h k (i + 1) (by omega) (by omega)

theorem canW {m : Memory} {j : Nat} {fr : List (BitVec 8)} (h : c.Mem m j fr) (k : Nat)
    (hk : j + k ≤ c.n) : m.canWrite (c.X1 + BitVec.ofNat 64 (16 * j)) (16 * k) = true := by
  obtain ⟨buf, hl, _, _, hm⟩ := h
  refine canWrite_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (sat_bytes_read hm (16 * j + i) (by omega)).2.1

end Ctx

section
variable {c : Ctx} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Goal : State → Prop} {a : Nat} {fr : List (BitVec 8)}

/-- `LD1 {Vt.4S}, [X7], #16`: the next round key. -/
theorem ldk {j i : Nat} {t : BitVec 5}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi true true 2#2 1 (.gpr 7#5) true 31#5 t))
    (hm : c.Mem m j fr) (h7 : r 7#5 = c.X3 + BitVec.ofNat 64 (16 * i)) (hi : i ≤ c.Nr)
    (k : Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4))
      (upd r 7#5 (c.X3 + BitVec.ofNat 64 (16 * (i + 1)))) sp ps m (upd v t (c.K i))) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  have rd := c.key_read hm i hi
  refine Reach.mk c.hrun hf ?_
  rw [ex_ld1_1_post _ 7#5 t (by decide) (by rw [h7]; exact rd.1), pc4, h7, rd.2, kadd]
  exact k

theorem next16 (X : BitVec 64) (i : Nat) :
    X + BitVec.ofNat 64 (16 * i) + 16#64 = X + BitVec.ofNat 64 (16 * (i + 1)) := kadd X i
theorem next32 (X : BitVec 64) (i : Nat) :
    X + BitVec.ofNat 64 (16 * i) + 32#64 = X + BitVec.ofNat 64 (16 * (i + 2)) := by
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat]; rfl
theorem next48 (X : BitVec 64) (i : Nat) :
    X + BitVec.ofNat 64 (16 * i) + 48#64 = X + BitVec.ofNat 64 (16 * (i + 3)) := by
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_add_ofNat]; rfl
theorem next64 (X : BitVec 64) (i : Nat) :
    X + BitVec.ofNat 64 (16 * i) + 64#64 = X + BitVec.ofNat 64 (16 * (i + 4)) := by
  rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, add_add_ofNat]; rfl

theorem ld4 {j i : Nat} {t : BitVec 5} {sz : BitVec 2}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi true true sz 4 (.gpr 0#5) true 31#5 t))
    (hm : c.Mem m j fr) (h0 : r 0#5 = c.X0 + BitVec.ofNat 64 (16 * i)) (hi : j ≤ i)
    (hn : i + 4 ≤ c.n)
    (k : Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4))
      (upd r 0#5 (c.X0 + BitVec.ofNat 64 (16 * (i + 4)))) sp ps m
      (upd (upd (upd (upd v t (c.d m i)) (t + 1#5) (c.d m (i + 1))) (t + 1#5 + 1#5)
        (c.d m (i + 2))) (t + 1#5 + 1#5 + 1#5) (c.d m (i + 3)))) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  refine Reach.mk c.hrun hf ?_
  rw [ex_ld1_4_post _ 0#5 t (by decide) (by rw [h0]; exact c.canRd hm 4 i hi hn), pc4, h0]
  simp only [next16, next64, Nat.add_assoc, Nat.reduceAdd]
  exact k

theorem ld3 {j i : Nat} {t : BitVec 5} {sz : BitVec 2}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi true true sz 3 (.gpr 0#5) true 31#5 t))
    (hm : c.Mem m j fr) (h0 : r 0#5 = c.X0 + BitVec.ofNat 64 (16 * i)) (hi : j ≤ i)
    (hn : i + 3 ≤ c.n)
    (k : Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4))
      (upd r 0#5 (c.X0 + BitVec.ofNat 64 (16 * (i + 3)))) sp ps m
      (upd (upd (upd v t (c.d m i)) (t + 1#5) (c.d m (i + 1))) (t + 1#5 + 1#5)
        (c.d m (i + 2)))) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  refine Reach.mk c.hrun hf ?_
  rw [ex_ld1_3_post _ 0#5 t (by decide) (by rw [h0]; exact c.canRd hm 3 i hi hn), pc4, h0]
  simp only [next16, next48, Nat.add_assoc, Nat.reduceAdd]
  exact k

theorem ld2 {j i : Nat} {t : BitVec 5} {sz : BitVec 2}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi true true sz 2 (.gpr 0#5) true 31#5 t))
    (hm : c.Mem m j fr) (h0 : r 0#5 = c.X0 + BitVec.ofNat 64 (16 * i)) (hi : j ≤ i)
    (hn : i + 2 ≤ c.n)
    (k : Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4))
      (upd r 0#5 (c.X0 + BitVec.ofNat 64 (16 * (i + 2)))) sp ps m
      (upd (upd v t (c.d m i)) (t + 1#5) (c.d m (i + 1)))) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  refine Reach.mk c.hrun hf ?_
  rw [ex_ld1_2_post _ 0#5 t (by decide) (by rw [h0]; exact c.canRd hm 2 i hi hn), pc4, h0]
  simp only [next16, next32, Nat.add_assoc, Nat.reduceAdd]
  exact k

/-- `LD1 {Vt.16B}, [X0]` (no post-increment). -/
theorem ld1n {j i : Nat} {t k' : BitVec 5} {sz : BitVec 2}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi true true sz 1 (.gpr 0#5) false k' t))
    (hm : c.Mem m j fr) (h0 : r 0#5 = c.X0 + BitVec.ofNat 64 (16 * i)) (hi : j ≤ i)
    (hn : i + 1 ≤ c.n)
    (k : Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4)) r sp ps m
      (upd v t (c.d m i))) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  refine Reach.mk c.hrun hf ?_
  rw [ex_ld1_1 _ 0#5 _ t (by decide) (by rw [h0]; exact c.canRd hm 1 i hi hn), pc4, h0]
  exact k

theorem st1 {i : Nat} {t : BitVec 5} {sz : BitVec 2}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi false true sz 1 (.gpr 1#5) true 31#5 t))
    (hCL : (P c.pl c.ex).CodeLoaded m)
    (hm : c.Mem m i fr) (h1 : r 1#5 = c.X1 + BitVec.ofNat 64 (16 * i)) (hn : i + 1 ≤ c.n)
    (w0 : L16 (v t) = outBlk c.key c.icb c.x i)
    (k : ∀ m', (P c.pl c.ex).CodeLoaded m' → c.Mem m' (i + 1) fr →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4))
        (upd r 1#5 (c.X1 + BitVec.ofNat 64 (16 * (i + 1)))) sp ps m' v) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  have s0 := c.store hm (by omega) _ w0
  refine Reach.mkC c.hrun hCL hf fun hCL' => ?_
  rw [ex_st1_1_post _ 1#5 t (by decide) (by rw [h1]; exact c.canW hm 1 hn), pc4, h1] at hCL' ⊢
  simp only [mkS_mem, next16] at hCL' ⊢
  exact k _ hCL' s0.2

theorem st2 {i : Nat} {t : BitVec 5} {sz : BitVec 2}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi false true sz 2 (.gpr 1#5) true 31#5 t))
    (hCL : (P c.pl c.ex).CodeLoaded m)
    (hm : c.Mem m i fr) (h1 : r 1#5 = c.X1 + BitVec.ofNat 64 (16 * i)) (hn : i + 2 ≤ c.n)
    (w0 : L16 (v t) = outBlk c.key c.icb c.x i)
    (w1 : L16 (v (t + 1#5)) = outBlk c.key c.icb c.x (i + 1))
    (k : ∀ m', (P c.pl c.ex).CodeLoaded m' → c.Mem m' (i + 2) fr →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4))
        (upd r 1#5 (c.X1 + BitVec.ofNat 64 (16 * (i + 2)))) sp ps m' v) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  have s0 := c.store hm (by omega) _ w0
  have s1 := c.store s0.2 (by omega) _ w1
  refine Reach.mkC c.hrun hCL hf fun hCL' => ?_
  rw [ex_st1_2_post _ 1#5 t (by decide) (by rw [h1]; exact c.canW hm 2 hn), pc4, h1] at hCL' ⊢
  simp only [mkS_mem, next16, next32] at hCL' ⊢
  exact k _ hCL' s1.2

theorem st3 {i : Nat} {t : BitVec 5} {sz : BitVec 2}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi false true sz 3 (.gpr 1#5) true 31#5 t))
    (hCL : (P c.pl c.ex).CodeLoaded m)
    (hm : c.Mem m i fr) (h1 : r 1#5 = c.X1 + BitVec.ofNat 64 (16 * i)) (hn : i + 3 ≤ c.n)
    (w0 : L16 (v t) = outBlk c.key c.icb c.x i)
    (w1 : L16 (v (t + 1#5)) = outBlk c.key c.icb c.x (i + 1))
    (w2 : L16 (v (t + 1#5 + 1#5)) = outBlk c.key c.icb c.x (i + 2))
    (k : ∀ m', (P c.pl c.ex).CodeLoaded m' → c.Mem m' (i + 3) fr →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4))
        (upd r 1#5 (c.X1 + BitVec.ofNat 64 (16 * (i + 3)))) sp ps m' v) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  have s0 := c.store hm (by omega) _ w0
  have s1 := c.store s0.2 (by omega) _ w1
  have s2 := c.store s1.2 (by omega) _ w2
  refine Reach.mkC c.hrun hCL hf fun hCL' => ?_
  rw [ex_st1_3_post _ 1#5 t (by decide) (by rw [h1]; exact c.canW hm 3 hn), pc4, h1] at hCL' ⊢
  simp only [mkS_mem, next16, next48, Nat.add_assoc, Nat.reduceAdd] at hCL' s2 ⊢
  exact k _ hCL' s2.2

theorem st4 {i : Nat} {t : BitVec 5} {sz : BitVec 2}
    (hf : (P c.pl c.ex).fetchMem m (c.pl.base + BitVec.ofNat 64 a) =
      some (.simdLdSt1Multi false true sz 4 (.gpr 1#5) true 31#5 t))
    (hCL : (P c.pl c.ex).CodeLoaded m)
    (hm : c.Mem m i fr) (h1 : r 1#5 = c.X1 + BitVec.ofNat 64 (16 * i)) (hn : i + 4 ≤ c.n)
    (w0 : L16 (v t) = outBlk c.key c.icb c.x i)
    (w1 : L16 (v (t + 1#5)) = outBlk c.key c.icb c.x (i + 1))
    (w2 : L16 (v (t + 1#5 + 1#5)) = outBlk c.key c.icb c.x (i + 2))
    (w3 : L16 (v (t + 1#5 + 1#5 + 1#5)) = outBlk c.key c.icb c.x (i + 3))
    (k : ∀ m', (P c.pl c.ex).CodeLoaded m' → c.Mem m' (i + 4) fr →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (a + 4))
        (upd r 1#5 (c.X1 + BitVec.ofNat 64 (16 * (i + 4)))) sp ps m' v) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 a) r sp ps m v) Goal := by
  have s0 := c.store hm (by omega) _ w0
  have s1 := c.store s0.2 (by omega) _ w1
  have s2 := c.store s1.2 (by omega) _ w2
  have s3 := c.store s2.2 (by omega) _ w3
  refine Reach.mkC c.hrun hCL hf fun hCL' => ?_
  rw [ex_st1_4_post _ 1#5 t (by decide) (by rw [h1]; exact c.canW hm 4 hn), pc4, h1] at hCL' ⊢
  simp only [mkS_mem, next16, next64, Nat.add_assoc, Nat.reduceAdd] at hCL' s3 ⊢
  exact k _ hCL' s3.2

end

/-! ## Counter words -/

theorem cw_add (c : Ctx) (k n : Nat) : c.cw k + BitVec.ofNat 32 n = c.cw (k + n) := by
  unfold Ctx.cw; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem cw_add1 (c : Ctx) (k : Nat) : c.cw k + 1#32 = c.cw (k + 1) := cw_add c k 1
theorem cw_add2 (c : Ctx) (k : Nat) : c.cw k + 2#32 = c.cw (k + 2) := cw_add c k 2
theorem cw_add3 (c : Ctx) (k : Nat) : c.cw k + 3#32 = c.cw (k + 3) := cw_add c k 3
theorem cw_add4 (c : Ctx) (k : Nat) : c.cw k + 4#32 = c.cw (k + 4) := cw_add c k 4
theorem cw_add5 (c : Ctx) (k : Nat) : c.cw k + 5#32 = c.cw (k + 5) := cw_add c k 5
theorem cw_add6 (c : Ctx) (k : Nat) : c.cw k + 6#32 = c.cw (k + 6) := cw_add c k 6
theorem cw_add7 (c : Ctx) (k : Nat) : c.cw k + 7#32 = c.cw (k + 7) := cw_add c k 7
theorem cw_add8 (c : Ctx) (k : Nat) : c.cw k + 8#32 = c.cw (k + 8) := cw_add c k 8
theorem cw_add9 (c : Ctx) (k : Nat) : c.cw k + 9#32 = c.cw (k + 9) := cw_add c k 9
theorem cw_add10 (c : Ctx) (k : Nat) : c.cw k + 10#32 = c.cw (k + 10) := cw_add c k 10
theorem cw_add11 (c : Ctx) (k : Nat) : c.cw k + 11#32 = c.cw (k + 11) := cw_add c k 11
theorem cw_add12 (c : Ctx) (k : Nat) : c.cw k + 12#32 = c.cw (k + 12) := cw_add c k 12

theorem ins_cv (c : Ctx) (k : Nat) : setTop c.iv (bswap32 (c.cw k)) = c.cv k := rfl

theorem upd_upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (a b : α) :
    upd (upd r i a) i b = upd r i b := by
  funext j
  by_cases h : j = i
  · subst h; simp only [upd_same]
  · simp only [upd_ne _ _ h]

theorem rnd_fold (d x k : BitVec 128) :
    evalAesOp .AESMC d (evalAesOp .AESE x k) = rnd x k := rfl

theorem wst_fold (K : Nat → BitVec 128) (p : BitVec 128) (t : Nat) :
    rnd (wst K p t) (K t) = wst K p (t + 1) := rfl

/-! ## The state at the boundaries of the passes -/

/-- The callee-saved general registers that the passes must leave (or restore). -/
def Keep (c : Ctx) (r : BitVec 5 → BitVec 64) : Prop :=
  (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 28 → r i = c.s0.regs.regs i) ∧
    r 30#5 = c.s0.regs.regs 30#5

theorem Keep.upd {c : Ctx} {r : BitVec 5 → BitVec 64} (h : Keep c r) (k : BitVec 5)
    (hk : k.toNat < 19) (x : BitVec 64) : Keep c (upd r k x) := by
  refine ⟨fun i h1 h2 => ?_, ?_⟩
  · have : i ≠ k := fun e => by subst e; omega
    rw [upd_ne _ _ this]; exact h.1 i h1 h2
  · have : (30#5 : BitVec 5) ≠ k := fun e => by subst e; simp at hk
    rw [upd_ne _ _ this]; exact h.2

/-- The 80 bytes the prologue saves: `x29`, `x30`, `d8`-`d15`. -/
def saved80 (s0 : State) : List (BitVec 8) :=
  unpack64 (s0.regs.regs 29#5) ++ unpack64 (s0.regs.regs 30#5) ++
  unpack64 ((s0.vregs.regs 8#5).truncate 64) ++ unpack64 ((s0.vregs.regs 9#5).truncate 64) ++
  unpack64 ((s0.vregs.regs 10#5).truncate 64) ++ unpack64 ((s0.vregs.regs 11#5).truncate 64) ++
  unpack64 ((s0.vregs.regs 12#5).truncate 64) ++ unpack64 ((s0.vregs.regs 13#5).truncate 64) ++
  unpack64 ((s0.vregs.regs 14#5).truncate 64) ++ unpack64 ((s0.vregs.regs 15#5).truncate 64)

/-- The stack frame during the passes. -/
def Frame (c : Ctx) (fr : List (BitVec 8)) : Prop :=
  fr.length = 192 ∧ fr.drop 112 = saved80 c.s0

/-- The state at a boundary between two passes, `j` blocks done, without the callee-saved
registers. -/
structure Core (c : Ctx) (j : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64)
    (v : BitVec 5 → BitVec 128) (m : Memory) : Prop where
  r3 : r 3#5 = c.X3
  r5 : r 5#5 = W (BitVec.ofNat 32 (c.Nr - 6))
  r6 : r 6#5 = W (BitVec.ofNat 32 (c.Nr - 6))
  r7 : r 7#5 = c.X3 + BitVec.ofNat 64 32
  r0 : r 0#5 = c.X0 + BitVec.ofNat 64 (16 * j)
  r1 : r 1#5 = c.X1 + BitVec.ofNat 64 (16 * j)
  v0 : v 0#5 = c.iv
  v1 : v 1#5 = c.K c.Nr
  v2 : v 2#5 = c.K 0
  v3 : v 3#5 = c.K 1
  code : Loaded c.pl c.ex m
  mem : c.Mem m j fr
  frame : Frame c fr

/-- The continuation at offset `0x1ea8`: all blocks written. -/
def AtExit (c : Ctx) (Goal : State → Prop) : Prop :=
  ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (fr : List (BitVec 8)), Keep c r → Loaded c.pl c.ex m → c.Mem m c.n fr → Frame c fr →
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 7848) r (c.F + 112#64) ps m v) Goal

end AesGcmCtAes.Ctr32U12
end

section
/-! # The stack frame as owned bytes -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem splice_at (bs new : List (BitVec 8)) (off : Nat) (h : off ≤ bs.length) :
    ((splice bs off new).drop off).take new.length = new := by
  have l : (bs.take off).length = off := by simp; omega
  unfold splice
  rw [List.append_assoc, List.drop_left' l, List.take_left' rfl]

theorem splice_other (bs new : List (BitVec 8)) (off k n : Nat) (h : off + new.length ≤ bs.length)
    (hd : k + n ≤ off ∨ off + new.length ≤ k) :
    ((splice bs off new).drop k).take n = (bs.drop k).take n := by
  have l : (bs.take off).length = off := by simp; omega
  apply List.ext_getElem
  · simp [splice_length _ _ _ h]
  intro i h1 h2
  simp only [List.getElem_take, List.getElem_drop]
  unfold splice
  have l2 : (bs.take off ++ new).length = off + new.length := by rw [List.length_append, l]
  simp only [List.length_take, List.length_drop] at h1
  rw [splice_length _ _ _ h] at h1
  rcases hd with hd | hd
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take]
  · rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega

/-- The eight bytes at offset `off` of `fr` are those of `w`. -/
def Has (fr : List (BitVec 8)) (off : Nat) (w : BitVec 64) : Prop :=
  (fr.drop off).take 8 = unpack64 w

theorem has_same (fr : List (BitVec 8)) (off : Nat) (h : off ≤ fr.length) (w : BitVec 64) :
    Has (splice fr off (unpack64 w)) off w := by
  have := splice_at fr (unpack64 w) off h
  rwa [unpack64_length] at this

theorem has_other {fr : List (BitVec 8)} {k : Nat} {x : BitVec 64} (hx : Has fr k x) (off : Nat)
    (w : BitVec 64) (h : off + 8 ≤ fr.length) (hd : k + 8 ≤ off ∨ off + 8 ≤ k) :
    Has (splice fr off (unpack64 w)) k x := by
  unfold Has at *
  rw [splice_other _ _ _ _ _ (by simpa using h) (by simpa using hd)]
  exact hx

theorem fread {c : Ctx} {m : Memory} {j : Nat} {fr : List (BitVec 8)} (hm : c.Mem m j fr)
    (off : Nat) (w : BitVec 64) (hl : off + 8 ≤ fr.length) (h : Has fr off w) :
    m.canRead (c.F + BitVec.ofNat 64 off) 8 = true ∧
      m.read64 (c.F + BitVec.ofNat 64 off) = w := by
  obtain ⟨buf, _, _, _, hs⟩ := hm
  have r : Readable m c.F fr := readable_of_rw (F := (c.X1 ↦ₛ buf) ∗ c.G)
    (Satisfies.of_eq hs (by ac_rfl))
  refine ⟨canRead_slice r off 8 hl, ?_⟩
  apply AesGcmPort.eq_of_bytes
  intro i hi
  have hi' : i < 8 := by omega
  show (m.read64 (c.F + BitVec.ofNat 64 off)).extractLsb' (8 * i) 8 = w.extractLsb' (8 * i) 8
  rw [read64_of r off hl i hi']
  have e := congrArg (fun l : List (BitVec 8) => l[i]?) h
  simp only [List.getElem?_take, if_pos hi', List.getElem?_drop] at e
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa using hi')] at e
  rw [Option.some.inj e, unpack64_getElem _ _ hi']

theorem fwrite {c : Ctx} {m : Memory} {j : Nat} {fr : List (BitVec 8)} (hm : c.Mem m j fr)
    (off : Nat) (w : BitVec 64) (hl : off + 8 ≤ fr.length) :
    m.canWrite (c.F + BitVec.ofNat 64 off) 8 = true ∧
      c.Mem (m.write64 (c.F + BitVec.ofNat 64 off) w) j (splice fr off (unpack64 w)) := by
  obtain ⟨buf, h1, h2, h3, hs⟩ := hm
  have s := sat_write64' (a := c.F) (bs := fr) (F := (c.X1 ↦ₛ buf) ∗ c.G)
    (Satisfies.of_eq hs (by ac_rfl)) off hl w
  exact ⟨s.1, buf, h1, h2, h3, Satisfies.of_eq s.2 (by ac_rfl)⟩

end AesGcmCtAes.Ctr32U12
end

section
/-! Code slices and fetch lemmas of `aes_v8_ctr32_encrypt_blocks_unroll12_eor3` (generated). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem nr0 : (opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < 5248 ∨ 5248 + 2624 ≤ r.off)) = true := by
  unfold opensslDebianAesGcmCtText; decide +kernel

def words0 : List (BitVec 32) := [
  0xd503245f#32,
  0xa9bb7bfd#32,
  0x6d0127e8#32,
  0x6d022fea#32,
  0x6d0337ec#32,
  0x6d043fee#32,
  0x910003fd#32,
  0xb940f065#32,
  0xb9400c88#32,
  0x4c407898#32,
  0x4c40a862#32,
  0x510010a5#32,
  0xf100085f#32,
  0x8b051067#32,
  0x510008a5#32,
  0x910100e7#32,
  0x4c4078e1#32,
  0x91008067#32,
  0x2a0503e6#32,
  0x5ac00908#32,
  0x4eb81f19#32,
  0x1100050a#32,
  0x4eb81f1a#32,
  0x11000908#32,
  0x4eb81f00#32,
  0x5ac0094a#32,
  0x4e1c1d59#32,
  0x54004509#32,
  0xf100185f#32,
  0x5ac0090c#32,
  0xd1000c42#32,
  0x4e1c1d9a#32,
  0x54003b03#32,
  0xf100245f#32,
  0x4eb81f1b#32,
  0x1100050b#32,
  0x4eb81f1c#32,
  0x1100090d#32,
  0x5ac0096b#32,
  0x4eb81f1d#32,
  0x11000d08#32,
  0x5ac009ad#32,
  0x4e1c1d7b#32,
  0x5ac0090e#32,
  0x4e1c1dbc#32,
  0x4e1c1ddd#32,
  0xd1000c42#32,
  0x54002723#32,
  0xa9bf53f3#32,
  0xa9bf5bf5#32,
  0xa9bf63f7#32,
  0x6dbe27e8#32,
  0x6dbe2fea#32,
  0x1100050f#32,
  0x11000913#32,
  0x11000d14#32,
  0x11001115#32,
  0x11001516#32,
  0x11001908#32,
  0x4eb81f1e#32,
  0x5ac009ef#32,
  0x4eb81f1f#32,
  0x5ac00a73#32,
  0x4eb81f08#32,
  0x5ac00a94#32,
  0x4eb81f09#32,
  0x5ac00ab5#32,
  0x4eb81f0a#32,
  0x5ac00ad6#32,
  0x4eb81f0b#32,
  0x5ac00917#32,
  0xd1001842#32,
  0x4e1c1dfe#32,
  0x4e1c1e7f#32,
  0x4e1c1e88#32,
  0x4e1c1ea9#32,
  0x4e1c1eca#32,
  0x4e1c1eeb#32,
  0x14000002#32,
  0xd503201f#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x4e28485b#32,
  0x4e286b7b#32,
  0x4e28485c#32,
  0x4e286b9c#32,
  0x4e28485d#32,
  0x4e286bbd#32,
  0x4e28485e#32,
  0x4e286bde#32,
  0x4e28485f#32,
  0x4e286bff#32,
  0x4e284848#32,
  0x4e286908#32,
  0x4e284849#32,
  0x4e286929#32,
  0x4e28484a#32,
  0x4e28694a#32,
  0x4e28484b#32,
  0x4e28696b#32,
  0x4cdf78e2#32,
  0x710008c6#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4e28487a#32,
  0x4e286b5a#32,
  0x4e28487b#32,
  0x4e286b7b#32,
  0x4e28487c#32,
  0x4e286b9c#32,
  0x4e28487d#32,
  0x4e286bbd#32,
  0x4e28487e#32,
  0x4e286bde#32,
  0x4e28487f#32,
  0x4e286bff#32,
  0x4e284868#32,
  0x4e286908#32,
  0x4e284869#32,
  0x4e286929#32,
  0x4e28486a#32,
  0x4e28694a#32]

theorem fy {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) (w : BitVec 32) (ins : Instr)
    (h : decide (W[i]? = some w) = true ∧ decide (off = F + 4 * i ∧ off % 4 = 0 ∧
      5248 ≤ off ∧ off < 7872) = true ∧ decide (decode w = some ins) = true) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hw, hr, hd⟩ := h
  rw [decide_eq_true_iff] at hw hr hd
  exact fetch_slice hP hCL S i off hw ⟨hr.1, hr.2.1, by omega⟩
    (relocAt_none_of_range nr0 hr.2.2.1 (by omega)) hd

theorem sl0 : Slice 5248 words0 := by
  unfold Slice words0; decide +kernel

theorem f0 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5248) = some (Arm64.Instr.hint 0x22#7) :=
  fy hP hCL sl0 0 5248 (0xd503245f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f4 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5252) = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64)) :=
  fy hP hCL sl0 1 5252 (0xa9bb7bfd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f8 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5256) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fy hP hCL sl0 2 5256 (0x6d0127e8#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f12 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5260) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fy hP hCL sl0 3 5260 (0x6d022fea#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f16 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5264) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) :=
  fy hP hCL sl0 4 5264 (0x6d0337ec#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f20 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5268) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64)) :=
  fy hP hCL sl0 5 5268 (0x6d043fee#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f24 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5272) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fy hP hCL sl0 6 5272 (0x910003fd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f28 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5276) = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000f0#64)) :=
  fy hP hCL sl0 7 5276 (0xb940f065#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f32 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5280) = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x000000000000000c#64)) :=
  fy hP hCL sl0 8 5280 (0xb9400c88#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f36 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5284) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x04#5) false 0x00#5 0x18#5) :=
  fy hP hCL sl0 9 5284 (0x4c407898#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f40 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5288) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 2 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x02#5) :=
  fy hP hCL sl0 10 5288 (0x4c40a862#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f44 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5292) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  fy hP hCL sl0 11 5292 (0x510010a5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f48 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5296) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x002#12 false) :=
  fy hP hCL sl0 12 5296 (0xf100085f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f52 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5300) = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 4) :=
  fy hP hCL sl0 13 5300 (0x8b051067#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f56 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5304) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x002#12 false) :=
  fy hP hCL sl0 14 5304 (0x510008a5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f60 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5308) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 0x040#12 false) :=
  fy hP hCL sl0 15 5308 (0x910100e7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f64 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5312) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) false 0x00#5 0x01#5) :=
  fy hP hCL sl0 16 5312 (0x4c4078e1#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f68 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5316) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x03#5) 0x020#12 false) :=
  fy hP hCL sl0 17 5316 (0x91008067#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f72 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5320) = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :=
  fy hP hCL sl0 18 5320 (0x2a0503e6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f76 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5324) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5)) :=
  fy hP hCL sl0 19 5324 (0x5ac00908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f80 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5328) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x19#5) :=
  fy hP hCL sl0 20 5328 (0x4eb81f19#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f84 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5332) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fy hP hCL sl0 21 5332 (0x1100050a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f88 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5336) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x1a#5) :=
  fy hP hCL sl0 22 5336 (0x4eb81f1a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f92 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5340) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x002#12 false) :=
  fy hP hCL sl0 23 5340 (0x11000908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f96 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5344) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x00#5) :=
  fy hP hCL sl0 24 5344 (0x4eb81f00#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f100 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5348) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5)) :=
  fy hP hCL sl0 25 5348 (0x5ac0094a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f104 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5352) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0a#5 0x19#5) :=
  fy hP hCL sl0 26 5352 (0x4e1c1d59#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f108 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5356) = some (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x00000000000008a0#64) :=
  fy hP hCL sl0 27 5356 (0x54004509#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f112 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5360) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x006#12 false) :=
  fy hP hCL sl0 28 5360 (0xf100185f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f116 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5364) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x08#5)) :=
  fy hP hCL sl0 29 5364 (0x5ac0090c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f120 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5368) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x003#12 false) :=
  fy hP hCL sl0 30 5368 (0xd1000c42#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f124 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5372) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0c#5 0x1a#5) :=
  fy hP hCL sl0 31 5372 (0x4e1c1d9a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f128 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5376) = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000760#64) :=
  fy hP hCL sl0 32 5376 (0x54003b03#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f132 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5380) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x009#12 false) :=
  fy hP hCL sl0 33 5380 (0xf100245f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f136 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5384) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x1b#5) :=
  fy hP hCL sl0 34 5384 (0x4eb81f1b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f140 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5388) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fy hP hCL sl0 35 5388 (0x1100050b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f144 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5392) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x1c#5) :=
  fy hP hCL sl0 36 5392 (0x4eb81f1c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f148 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5396) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x08#5) 0x002#12 false) :=
  fy hP hCL sl0 37 5396 (0x1100090d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f152 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5400) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5)) :=
  fy hP hCL sl0 38 5400 (0x5ac0096b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f156 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5404) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x1d#5) :=
  fy hP hCL sl0 39 5404 (0x4eb81f1d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f160 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5408) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x003#12 false) :=
  fy hP hCL sl0 40 5408 (0x11000d08#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f164 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5412) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fy hP hCL sl0 41 5412 (0x5ac009ad#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f168 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5416) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0b#5 0x1b#5) :=
  fy hP hCL sl0 42 5416 (0x4e1c1d7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f172 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5420) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x08#5)) :=
  fy hP hCL sl0 43 5420 (0x5ac0090e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f176 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5424) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0d#5 0x1c#5) :=
  fy hP hCL sl0 44 5424 (0x4e1c1dbc#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f180 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5428) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0e#5 0x1d#5) :=
  fy hP hCL sl0 45 5428 (0x4e1c1ddd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f184 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5432) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x003#12 false) :=
  fy hP hCL sl0 46 5432 (0xd1000c42#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f188 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5436) = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x00000000000004e4#64) :=
  fy hP hCL sl0 47 5436 (0x54002723#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f192 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5440) = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xfffffffffffffff0#64)) :=
  fy hP hCL sl0 48 5440 (0xa9bf53f3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f196 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5444) = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xfffffffffffffff0#64)) :=
  fy hP hCL sl0 49 5444 (0xa9bf5bf5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f200 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5448) = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xfffffffffffffff0#64)) :=
  fy hP hCL sl0 50 5448 (0xa9bf63f7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f204 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5452) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) :=
  fy hP hCL sl0 51 5452 (0x6dbe27e8#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f208 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5456) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) :=
  fy hP hCL sl0 52 5456 (0x6dbe2fea#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f212 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5460) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fy hP hCL sl0 53 5460 (0x1100050f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f216 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5464) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x08#5) 0x002#12 false) :=
  fy hP hCL sl0 54 5464 (0x11000913#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f220 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5468) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x08#5) 0x003#12 false) :=
  fy hP hCL sl0 55 5468 (0x11000d14#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f224 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5472) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x08#5) 0x004#12 false) :=
  fy hP hCL sl0 56 5472 (0x11001115#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f228 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5476) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x08#5) 0x005#12 false) :=
  fy hP hCL sl0 57 5476 (0x11001516#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f232 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5480) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x006#12 false) :=
  fy hP hCL sl0 58 5480 (0x11001908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f236 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5484) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x1e#5) :=
  fy hP hCL sl0 59 5484 (0x4eb81f1e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f240 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5488) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5)) :=
  fy hP hCL sl0 60 5488 (0x5ac009ef#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f244 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5492) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x1f#5) :=
  fy hP hCL sl0 61 5492 (0x4eb81f1f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f248 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5496) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5)) :=
  fy hP hCL sl0 62 5496 (0x5ac00a73#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f252 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5500) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x08#5) :=
  fy hP hCL sl0 63 5500 (0x4eb81f08#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f256 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5504) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5)) :=
  fy hP hCL sl0 64 5504 (0x5ac00a94#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f260 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5508) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x09#5) :=
  fy hP hCL sl0 65 5508 (0x4eb81f09#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f264 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5512) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5)) :=
  fy hP hCL sl0 66 5512 (0x5ac00ab5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f268 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5516) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x0a#5) :=
  fy hP hCL sl0 67 5516 (0x4eb81f0a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f272 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5520) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5)) :=
  fy hP hCL sl0 68 5520 (0x5ac00ad6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f276 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5524) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x0b#5) :=
  fy hP hCL sl0 69 5524 (0x4eb81f0b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f280 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5528) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x08#5)) :=
  fy hP hCL sl0 70 5528 (0x5ac00917#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f284 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5532) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x006#12 false) :=
  fy hP hCL sl0 71 5532 (0xd1001842#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f288 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5536) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0f#5 0x1e#5) :=
  fy hP hCL sl0 72 5536 (0x4e1c1dfe#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f292 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5540) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x13#5 0x1f#5) :=
  fy hP hCL sl0 73 5540 (0x4e1c1e7f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f296 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5544) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x14#5 0x08#5) :=
  fy hP hCL sl0 74 5544 (0x4e1c1e88#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f300 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5548) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x15#5 0x09#5) :=
  fy hP hCL sl0 75 5548 (0x4e1c1ea9#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f304 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5552) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x16#5 0x0a#5) :=
  fy hP hCL sl0 76 5552 (0x4e1c1eca#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f308 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5556) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x17#5 0x0b#5) :=
  fy hP hCL sl0 77 5556 (0x4e1c1eeb#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f312 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5560) = some (Arm64.Instr.b 0x0000000000000008#64) :=
  fy hP hCL sl0 78 5560 (0x14000002#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f320 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5568) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl0 80 5568 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f324 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5572) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl0 81 5572 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f328 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5576) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl0 82 5576 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f332 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5580) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl0 83 5580 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f336 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5584) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl0 84 5584 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f340 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5588) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl0 85 5588 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f344 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5592) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x02#5) :=
  fy hP hCL sl0 86 5592 (0x4e28485b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f348 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5596) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl0 87 5596 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f352 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5600) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x02#5) :=
  fy hP hCL sl0 88 5600 (0x4e28485c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f356 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5604) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl0 89 5604 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f360 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5608) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x02#5) :=
  fy hP hCL sl0 90 5608 (0x4e28485d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f364 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5612) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl0 91 5612 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f368 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5616) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1e#5 0x02#5) :=
  fy hP hCL sl0 92 5616 (0x4e28485e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f372 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5620) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1e#5 0x1e#5) :=
  fy hP hCL sl0 93 5620 (0x4e286bde#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f376 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5624) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1f#5 0x02#5) :=
  fy hP hCL sl0 94 5624 (0x4e28485f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f380 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5628) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1f#5 0x1f#5) :=
  fy hP hCL sl0 95 5628 (0x4e286bff#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f384 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5632) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x08#5 0x02#5) :=
  fy hP hCL sl0 96 5632 (0x4e284848#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f388 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5636) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x08#5 0x08#5) :=
  fy hP hCL sl0 97 5636 (0x4e286908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f392 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5640) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x02#5) :=
  fy hP hCL sl0 98 5640 (0x4e284849#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f396 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5644) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl0 99 5644 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f400 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5648) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x02#5) :=
  fy hP hCL sl0 100 5648 (0x4e28484a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f404 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5652) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl0 101 5652 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f408 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5656) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x02#5) :=
  fy hP hCL sl0 102 5656 (0x4e28484b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f412 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5660) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl0 103 5660 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f416 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5664) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl0 104 5664 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f420 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5668) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x002#12 false) :=
  fy hP hCL sl0 105 5668 (0x710008c6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f424 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5672) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl0 106 5672 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f428 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5676) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl0 107 5676 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f432 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5680) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl0 108 5680 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f436 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5684) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl0 109 5684 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f440 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5688) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl0 110 5688 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f444 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5692) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl0 111 5692 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f448 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5696) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x03#5) :=
  fy hP hCL sl0 112 5696 (0x4e28487b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f452 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5700) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl0 113 5700 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f456 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5704) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x03#5) :=
  fy hP hCL sl0 114 5704 (0x4e28487c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f460 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5708) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl0 115 5708 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f464 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5712) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x03#5) :=
  fy hP hCL sl0 116 5712 (0x4e28487d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f468 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5716) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl0 117 5716 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f472 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5720) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1e#5 0x03#5) :=
  fy hP hCL sl0 118 5720 (0x4e28487e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f476 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5724) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1e#5 0x1e#5) :=
  fy hP hCL sl0 119 5724 (0x4e286bde#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f480 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5728) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1f#5 0x03#5) :=
  fy hP hCL sl0 120 5728 (0x4e28487f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f484 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5732) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1f#5 0x1f#5) :=
  fy hP hCL sl0 121 5732 (0x4e286bff#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f488 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5736) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x08#5 0x03#5) :=
  fy hP hCL sl0 122 5736 (0x4e284868#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f492 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5740) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x08#5 0x08#5) :=
  fy hP hCL sl0 123 5740 (0x4e286908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f496 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5744) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x03#5) :=
  fy hP hCL sl0 124 5744 (0x4e284869#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f500 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5748) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl0 125 5748 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f504 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5752) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x03#5) :=
  fy hP hCL sl0 126 5752 (0x4e28486a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f508 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5756) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl0 127 5756 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

def words1 : List (BitVec 32) := [
  0x4e28486b#32,
  0x4e28696b#32,
  0x4cdf78e3#32,
  0x54fff9ac#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x4e28485b#32,
  0x4e286b7b#32,
  0x4e28485c#32,
  0x4e286b9c#32,
  0x4e28485d#32,
  0x4e286bbd#32,
  0x4e28485e#32,
  0x4e286bde#32,
  0x4e28485f#32,
  0x4e286bff#32,
  0x4e284848#32,
  0x4e286908#32,
  0x4e284849#32,
  0x4e286929#32,
  0x4e28484a#32,
  0x4e28694a#32,
  0x4e28484b#32,
  0x4e28696b#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4e28487a#32,
  0x4e286b5a#32,
  0x4e28487b#32,
  0x4e286b7b#32,
  0x4e28487c#32,
  0x4e286b9c#32,
  0x4e28487d#32,
  0x4e286bbd#32,
  0x4e28487e#32,
  0x4e286bde#32,
  0x4e28487f#32,
  0x4e286bff#32,
  0x4e284868#32,
  0x4e286908#32,
  0x4e284869#32,
  0x4e286929#32,
  0x4e28486a#32,
  0x4e28694a#32,
  0x4e28486b#32,
  0x4e28696b#32,
  0x4cdf78e3#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x11000509#32,
  0x1100090a#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x11000d0c#32,
  0x1100110b#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x1100150d#32,
  0x1100190e#32,
  0x5ac00929#32,
  0x4e28485b#32,
  0x4e286b7b#32,
  0x11001d0f#32,
  0x11002113#32,
  0x5ac0094a#32,
  0x5ac0098c#32,
  0x4e28485c#32,
  0x4e286b9c#32,
  0x11002514#32,
  0x11002915#32,
  0x5ac0096b#32,
  0x5ac009ad#32,
  0x4e28485d#32,
  0x4e286bbd#32,
  0x11002d16#32,
  0x11003117#32,
  0x5ac009ce#32,
  0x5ac009ef#32,
  0x4e28485e#32,
  0x4e286bde#32,
  0x5ac00a73#32,
  0x5ac00a94#32,
  0x4e28485f#32,
  0x4e286bff#32,
  0x5ac00ab5#32,
  0x5ac00ad6#32,
  0x4e284848#32,
  0x4e286908#32,
  0x5ac00af7#32,
  0x4e284849#32,
  0x4e286929#32,
  0x4e28484a#32,
  0x4e28694a#32,
  0x4e28484b#32,
  0x4e28696b#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4e28487a#32,
  0x4e286b5a#32,
  0x4e28487b#32,
  0x4e286b7b#32,
  0x4cdf2004#32,
  0x4e28487c#32,
  0x4e286b9c#32,
  0x4e28487d#32,
  0x4e286bbd#32,
  0x4e28487e#32,
  0x4e286bde#32,
  0x4e28487f#32,
  0x4e286bff#32,
  0x4cdf2010#32,
  0x4e284868#32,
  0x4e286908#32,
  0x4e284869#32,
  0x4e286929#32,
  0x4e28486a#32,
  0x4e28694a#32,
  0x4e28486b#32]

theorem sl1 : Slice 5760 words1 := by
  unfold Slice words1; decide +kernel

theorem f512 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5760) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x03#5) :=
  fy hP hCL sl1 0 5760 (0x4e28486b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f516 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5764) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl1 1 5764 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f520 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5768) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl1 2 5768 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f524 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5772) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0xffffffffffffff34#64) :=
  fy hP hCL sl1 3 5772 (0x54fff9ac#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f528 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5776) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl1 4 5776 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f532 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5780) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl1 5 5780 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f536 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5784) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl1 6 5784 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f540 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5788) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl1 7 5788 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f544 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5792) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl1 8 5792 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f548 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5796) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl1 9 5796 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f552 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5800) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x02#5) :=
  fy hP hCL sl1 10 5800 (0x4e28485b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f556 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5804) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl1 11 5804 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f560 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5808) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x02#5) :=
  fy hP hCL sl1 12 5808 (0x4e28485c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f564 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5812) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl1 13 5812 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f568 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5816) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x02#5) :=
  fy hP hCL sl1 14 5816 (0x4e28485d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f572 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5820) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl1 15 5820 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f576 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5824) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1e#5 0x02#5) :=
  fy hP hCL sl1 16 5824 (0x4e28485e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f580 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5828) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1e#5 0x1e#5) :=
  fy hP hCL sl1 17 5828 (0x4e286bde#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f584 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5832) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1f#5 0x02#5) :=
  fy hP hCL sl1 18 5832 (0x4e28485f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f588 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5836) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1f#5 0x1f#5) :=
  fy hP hCL sl1 19 5836 (0x4e286bff#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f592 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5840) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x08#5 0x02#5) :=
  fy hP hCL sl1 20 5840 (0x4e284848#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f596 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5844) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x08#5 0x08#5) :=
  fy hP hCL sl1 21 5844 (0x4e286908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f600 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5848) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x02#5) :=
  fy hP hCL sl1 22 5848 (0x4e284849#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f604 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5852) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl1 23 5852 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f608 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5856) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x02#5) :=
  fy hP hCL sl1 24 5856 (0x4e28484a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f612 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5860) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl1 25 5860 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f616 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5864) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x02#5) :=
  fy hP hCL sl1 26 5864 (0x4e28484b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f620 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5868) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl1 27 5868 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f624 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5872) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl1 28 5872 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f628 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5876) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl1 29 5876 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f632 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5880) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl1 30 5880 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f636 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5884) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl1 31 5884 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f640 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5888) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl1 32 5888 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f644 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5892) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl1 33 5892 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f648 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5896) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl1 34 5896 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f652 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5900) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x03#5) :=
  fy hP hCL sl1 35 5900 (0x4e28487b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f656 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5904) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl1 36 5904 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f660 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5908) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x03#5) :=
  fy hP hCL sl1 37 5908 (0x4e28487c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f664 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5912) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl1 38 5912 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f668 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5916) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x03#5) :=
  fy hP hCL sl1 39 5916 (0x4e28487d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f672 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5920) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl1 40 5920 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f676 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5924) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1e#5 0x03#5) :=
  fy hP hCL sl1 41 5924 (0x4e28487e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f680 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5928) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1e#5 0x1e#5) :=
  fy hP hCL sl1 42 5928 (0x4e286bde#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f684 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5932) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1f#5 0x03#5) :=
  fy hP hCL sl1 43 5932 (0x4e28487f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f688 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5936) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1f#5 0x1f#5) :=
  fy hP hCL sl1 44 5936 (0x4e286bff#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f692 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5940) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x08#5 0x03#5) :=
  fy hP hCL sl1 45 5940 (0x4e284868#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f696 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5944) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x08#5 0x08#5) :=
  fy hP hCL sl1 46 5944 (0x4e286908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f700 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5948) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x03#5) :=
  fy hP hCL sl1 47 5948 (0x4e284869#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f704 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5952) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl1 48 5952 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f708 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5956) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x03#5) :=
  fy hP hCL sl1 49 5956 (0x4e28486a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f712 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5960) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl1 50 5960 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f716 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5964) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x03#5) :=
  fy hP hCL sl1 51 5964 (0x4e28486b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f720 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5968) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl1 52 5968 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f724 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5972) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl1 53 5972 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f728 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5976) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl1 54 5976 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f732 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5980) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl1 55 5980 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f736 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5984) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fy hP hCL sl1 56 5984 (0x11000509#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f740 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5988) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x08#5) 0x002#12 false) :=
  fy hP hCL sl1 57 5988 (0x1100090a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f744 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5992) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl1 58 5992 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f748 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5996) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl1 59 5996 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f752 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6000) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x08#5) 0x003#12 false) :=
  fy hP hCL sl1 60 6000 (0x11000d0c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f756 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6004) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x08#5) 0x004#12 false) :=
  fy hP hCL sl1 61 6004 (0x1100110b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f760 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6008) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl1 62 6008 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f764 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6012) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl1 63 6012 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f768 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6016) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x08#5) 0x005#12 false) :=
  fy hP hCL sl1 64 6016 (0x1100150d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f772 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6020) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x08#5) 0x006#12 false) :=
  fy hP hCL sl1 65 6020 (0x1100190e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f776 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6024) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5)) :=
  fy hP hCL sl1 66 6024 (0x5ac00929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f780 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6028) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x02#5) :=
  fy hP hCL sl1 67 6028 (0x4e28485b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f784 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6032) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl1 68 6032 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f788 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6036) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x08#5) 0x007#12 false) :=
  fy hP hCL sl1 69 6036 (0x11001d0f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f792 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6040) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x08#5) 0x008#12 false) :=
  fy hP hCL sl1 70 6040 (0x11002113#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f796 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6044) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5)) :=
  fy hP hCL sl1 71 6044 (0x5ac0094a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f800 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6048) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5)) :=
  fy hP hCL sl1 72 6048 (0x5ac0098c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f804 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6052) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x02#5) :=
  fy hP hCL sl1 73 6052 (0x4e28485c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f808 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6056) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl1 74 6056 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f812 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6060) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x08#5) 0x009#12 false) :=
  fy hP hCL sl1 75 6060 (0x11002514#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f816 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6064) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x08#5) 0x00a#12 false) :=
  fy hP hCL sl1 76 6064 (0x11002915#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f820 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6068) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5)) :=
  fy hP hCL sl1 77 6068 (0x5ac0096b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f824 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6072) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fy hP hCL sl1 78 6072 (0x5ac009ad#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f828 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6076) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x02#5) :=
  fy hP hCL sl1 79 6076 (0x4e28485d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f832 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6080) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl1 80 6080 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f836 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6084) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x08#5) 0x00b#12 false) :=
  fy hP hCL sl1 81 6084 (0x11002d16#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f840 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6088) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x08#5) 0x00c#12 false) :=
  fy hP hCL sl1 82 6088 (0x11003117#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f844 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6092) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5)) :=
  fy hP hCL sl1 83 6092 (0x5ac009ce#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f848 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6096) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5)) :=
  fy hP hCL sl1 84 6096 (0x5ac009ef#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f852 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6100) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1e#5 0x02#5) :=
  fy hP hCL sl1 85 6100 (0x4e28485e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f856 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6104) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1e#5 0x1e#5) :=
  fy hP hCL sl1 86 6104 (0x4e286bde#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f860 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6108) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5)) :=
  fy hP hCL sl1 87 6108 (0x5ac00a73#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f864 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6112) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5)) :=
  fy hP hCL sl1 88 6112 (0x5ac00a94#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f868 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6116) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1f#5 0x02#5) :=
  fy hP hCL sl1 89 6116 (0x4e28485f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f872 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6120) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1f#5 0x1f#5) :=
  fy hP hCL sl1 90 6120 (0x4e286bff#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f876 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6124) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5)) :=
  fy hP hCL sl1 91 6124 (0x5ac00ab5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f880 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6128) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5)) :=
  fy hP hCL sl1 92 6128 (0x5ac00ad6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f884 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6132) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x08#5 0x02#5) :=
  fy hP hCL sl1 93 6132 (0x4e284848#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f888 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6136) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x08#5 0x08#5) :=
  fy hP hCL sl1 94 6136 (0x4e286908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f892 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6140) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5)) :=
  fy hP hCL sl1 95 6140 (0x5ac00af7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f896 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6144) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x02#5) :=
  fy hP hCL sl1 96 6144 (0x4e284849#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f900 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6148) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl1 97 6148 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f904 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6152) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x02#5) :=
  fy hP hCL sl1 98 6152 (0x4e28484a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f908 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6156) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl1 99 6156 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f912 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6160) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x02#5) :=
  fy hP hCL sl1 100 6160 (0x4e28484b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f916 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6164) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl1 101 6164 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f920 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6168) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl1 102 6168 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f924 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6172) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl1 103 6172 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f928 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6176) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl1 104 6176 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f932 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6180) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl1 105 6180 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f936 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6184) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl1 106 6184 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f940 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6188) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl1 107 6188 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f944 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6192) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl1 108 6192 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f948 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6196) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x03#5) :=
  fy hP hCL sl1 109 6196 (0x4e28487b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f952 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6200) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl1 110 6200 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f956 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6204) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl1 111 6204 (0x4cdf2004#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f960 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6208) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x03#5) :=
  fy hP hCL sl1 112 6208 (0x4e28487c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f964 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6212) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl1 113 6212 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f968 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6216) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x03#5) :=
  fy hP hCL sl1 114 6216 (0x4e28487d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f972 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6220) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl1 115 6220 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f976 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6224) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1e#5 0x03#5) :=
  fy hP hCL sl1 116 6224 (0x4e28487e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f980 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6228) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1e#5 0x1e#5) :=
  fy hP hCL sl1 117 6228 (0x4e286bde#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f984 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6232) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1f#5 0x03#5) :=
  fy hP hCL sl1 118 6232 (0x4e28487f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f988 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6236) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1f#5 0x1f#5) :=
  fy hP hCL sl1 119 6236 (0x4e286bff#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f992 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6240) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x10#5) :=
  fy hP hCL sl1 120 6240 (0x4cdf2010#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f996 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6244) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x08#5 0x03#5) :=
  fy hP hCL sl1 121 6244 (0x4e284868#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1000 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6248) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x08#5 0x08#5) :=
  fy hP hCL sl1 122 6248 (0x4e286908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1004 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6252) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x03#5) :=
  fy hP hCL sl1 123 6252 (0x4e284869#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1008 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6256) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl1 124 6256 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1012 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6260) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x03#5) :=
  fy hP hCL sl1 125 6260 (0x4e28486a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1016 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6264) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl1 126 6264 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1020 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6268) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x03#5) :=
  fy hP hCL sl1 127 6268 (0x4e28486b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

def words2 : List (BitVec 32) := [
  0x4e28696b#32,
  0x4cdf2014#32,
  0x4cdf78e3#32,
  0xaa0303e7#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x4e28485b#32,
  0x4e286b7b#32,
  0x4e28485c#32,
  0x4e286b9c#32,
  0x4e28485d#32,
  0x4e286bbd#32,
  0x4e28485e#32,
  0x4e286bde#32,
  0x4e28485f#32,
  0x4e286bff#32,
  0x4e284848#32,
  0x4e286908#32,
  0x4e284849#32,
  0x4e286929#32,
  0x4e28484a#32,
  0x4e28694a#32,
  0x4e28484b#32,
  0x4e28696b#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0xce016084#32,
  0x4ea01c18#32,
  0x4e284879#32,
  0xce0164a5#32,
  0x4ea01c19#32,
  0x4e28487a#32,
  0xce0168c6#32,
  0x4ea01c1a#32,
  0x4e28487b#32,
  0xce016ce7#32,
  0x4ea01c1b#32,
  0x4e28487c#32,
  0xce017210#32,
  0x4ea01c1c#32,
  0x4e28487d#32,
  0xce017631#32,
  0x4ea01c1d#32,
  0x4e28487e#32,
  0xce017a52#32,
  0x4ea01c1e#32,
  0x4e28487f#32,
  0xce017e73#32,
  0x4ea01c1f#32,
  0x4e284868#32,
  0xce012294#32,
  0x4ea01c08#32,
  0x4e284869#32,
  0xce0126b5#32,
  0x4ea01c09#32,
  0x4e28486a#32,
  0xce012ad6#32,
  0x4ea01c0a#32,
  0x4e28486b#32,
  0xce012ef7#32,
  0x4ea01c0b#32,
  0x4cdf78e3#32,
  0x4e1c1d38#32,
  0x4e1c1d59#32,
  0x4e1c1d9a#32,
  0x4e1c1d7b#32,
  0x4c9f2024#32,
  0x4e1c1dbc#32,
  0x4e1c1ddd#32,
  0x4e1c1dfe#32,
  0x4e1c1e7f#32,
  0x4c9f2030#32,
  0x4e1c1e88#32,
  0x4e1c1ea9#32,
  0x4e1c1eca#32,
  0x4e1c1eeb#32,
  0x4c9f2034#32,
  0x2a0503e6#32,
  0x11003108#32,
  0xf1003042#32,
  0x54ffdf82#32,
  0x6cc22fea#32,
  0x6cc227e8#32,
  0xa8c163f7#32,
  0xa8c15bf5#32,
  0xa8c153f3#32,
  0x91003042#32,
  0xb40025e2#32,
  0x51003108#32,
  0xf100085f#32,
  0x54001ca9#32,
  0xf100185f#32,
  0xd1000c42#32,
  0x11000d08#32,
  0x540012c3#32,
  0xd1000c42#32,
  0x11000d08#32,
  0x54000063#32,
  0xd503201f#32,
  0xd503201f#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x4e28485b#32,
  0x4e286b7b#32,
  0x4e28485c#32,
  0x4e286b9c#32,
  0x4e28485d#32,
  0x4e286bbd#32,
  0x4cdf78e2#32,
  0x710008c6#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4e28487a#32,
  0x4e286b5a#32,
  0x4e28487b#32,
  0x4e286b7b#32,
  0x4e28487c#32,
  0x4e286b9c#32]

theorem sl2 : Slice 6272 words2 := by
  unfold Slice words2; decide +kernel

theorem f1024 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6272) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl2 0 6272 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1028 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6276) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :=
  fy hP hCL sl2 1 6276 (0x4cdf2014#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1032 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6280) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl2 2 6280 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1036 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6284) = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0) :=
  fy hP hCL sl2 3 6284 (0xaa0303e7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1040 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6288) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl2 4 6288 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1044 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6292) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl2 5 6292 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1048 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6296) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl2 6 6296 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1052 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6300) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl2 7 6300 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1056 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6304) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl2 8 6304 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1060 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6308) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl2 9 6308 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1064 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6312) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x02#5) :=
  fy hP hCL sl2 10 6312 (0x4e28485b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1068 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6316) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl2 11 6316 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1072 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6320) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x02#5) :=
  fy hP hCL sl2 12 6320 (0x4e28485c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1076 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6324) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl2 13 6324 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1080 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6328) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x02#5) :=
  fy hP hCL sl2 14 6328 (0x4e28485d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1084 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6332) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl2 15 6332 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1088 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6336) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1e#5 0x02#5) :=
  fy hP hCL sl2 16 6336 (0x4e28485e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1092 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6340) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1e#5 0x1e#5) :=
  fy hP hCL sl2 17 6340 (0x4e286bde#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1096 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6344) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1f#5 0x02#5) :=
  fy hP hCL sl2 18 6344 (0x4e28485f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1100 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6348) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1f#5 0x1f#5) :=
  fy hP hCL sl2 19 6348 (0x4e286bff#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1104 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6352) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x08#5 0x02#5) :=
  fy hP hCL sl2 20 6352 (0x4e284848#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1108 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6356) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x08#5 0x08#5) :=
  fy hP hCL sl2 21 6356 (0x4e286908#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1112 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6360) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x02#5) :=
  fy hP hCL sl2 22 6360 (0x4e284849#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1116 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6364) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl2 23 6364 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1120 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6368) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x02#5) :=
  fy hP hCL sl2 24 6368 (0x4e28484a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1124 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6372) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl2 25 6372 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1128 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6376) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x02#5) :=
  fy hP hCL sl2 26 6376 (0x4e28484b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1132 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6380) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl2 27 6380 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1136 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6384) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl2 28 6384 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1140 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6388) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl2 29 6388 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1144 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6392) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x18#5 0x04#5 0x04#5) :=
  fy hP hCL sl2 30 6392 (0xce016084#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1148 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6396) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x18#5) :=
  fy hP hCL sl2 31 6396 (0x4ea01c18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1152 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6400) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl2 32 6400 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1156 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6404) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x19#5 0x05#5 0x05#5) :=
  fy hP hCL sl2 33 6404 (0xce0164a5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1160 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6408) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x19#5) :=
  fy hP hCL sl2 34 6408 (0x4ea01c19#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1164 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6412) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl2 35 6412 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1168 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6416) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1a#5 0x06#5 0x06#5) :=
  fy hP hCL sl2 36 6416 (0xce0168c6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1172 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6420) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1a#5) :=
  fy hP hCL sl2 37 6420 (0x4ea01c1a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1176 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6424) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x03#5) :=
  fy hP hCL sl2 38 6424 (0x4e28487b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1180 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6428) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1b#5 0x07#5 0x07#5) :=
  fy hP hCL sl2 39 6428 (0xce016ce7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1184 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6432) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1b#5) :=
  fy hP hCL sl2 40 6432 (0x4ea01c1b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1188 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6436) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x03#5) :=
  fy hP hCL sl2 41 6436 (0x4e28487c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1192 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6440) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1c#5 0x10#5 0x10#5) :=
  fy hP hCL sl2 42 6440 (0xce017210#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1196 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6444) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1c#5) :=
  fy hP hCL sl2 43 6444 (0x4ea01c1c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1200 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6448) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x03#5) :=
  fy hP hCL sl2 44 6448 (0x4e28487d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1204 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6452) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x11#5 0x11#5) :=
  fy hP hCL sl2 45 6452 (0xce017631#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1208 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6456) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1d#5) :=
  fy hP hCL sl2 46 6456 (0x4ea01c1d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1212 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6460) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1e#5 0x03#5) :=
  fy hP hCL sl2 47 6460 (0x4e28487e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1216 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6464) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1e#5 0x12#5 0x12#5) :=
  fy hP hCL sl2 48 6464 (0xce017a52#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1220 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6468) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1e#5) :=
  fy hP hCL sl2 49 6468 (0x4ea01c1e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1224 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6472) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1f#5 0x03#5) :=
  fy hP hCL sl2 50 6472 (0x4e28487f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1228 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6476) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1f#5 0x13#5 0x13#5) :=
  fy hP hCL sl2 51 6476 (0xce017e73#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1232 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6480) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1f#5) :=
  fy hP hCL sl2 52 6480 (0x4ea01c1f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1236 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6484) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x08#5 0x03#5) :=
  fy hP hCL sl2 53 6484 (0x4e284868#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1240 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6488) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x08#5 0x14#5 0x14#5) :=
  fy hP hCL sl2 54 6488 (0xce012294#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1244 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6492) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x08#5) :=
  fy hP hCL sl2 55 6492 (0x4ea01c08#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1248 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6496) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x03#5) :=
  fy hP hCL sl2 56 6496 (0x4e284869#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1252 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6500) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x09#5 0x15#5 0x15#5) :=
  fy hP hCL sl2 57 6500 (0xce0126b5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1256 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6504) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x09#5) :=
  fy hP hCL sl2 58 6504 (0x4ea01c09#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1260 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6508) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x03#5) :=
  fy hP hCL sl2 59 6508 (0x4e28486a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1264 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6512) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x0a#5 0x16#5 0x16#5) :=
  fy hP hCL sl2 60 6512 (0xce012ad6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1268 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6516) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x0a#5) :=
  fy hP hCL sl2 61 6516 (0x4ea01c0a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1272 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6520) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x03#5) :=
  fy hP hCL sl2 62 6520 (0x4e28486b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1276 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6524) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x0b#5 0x17#5 0x17#5) :=
  fy hP hCL sl2 63 6524 (0xce012ef7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1280 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6528) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x0b#5) :=
  fy hP hCL sl2 64 6528 (0x4ea01c0b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1284 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6532) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl2 65 6532 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1288 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6536) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x09#5 0x18#5) :=
  fy hP hCL sl2 66 6536 (0x4e1c1d38#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1292 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6540) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0a#5 0x19#5) :=
  fy hP hCL sl2 67 6540 (0x4e1c1d59#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1296 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6544) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0c#5 0x1a#5) :=
  fy hP hCL sl2 68 6544 (0x4e1c1d9a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1300 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6548) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0b#5 0x1b#5) :=
  fy hP hCL sl2 69 6548 (0x4e1c1d7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1304 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6552) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl2 70 6552 (0x4c9f2024#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1308 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6556) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0d#5 0x1c#5) :=
  fy hP hCL sl2 71 6556 (0x4e1c1dbc#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1312 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6560) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0e#5 0x1d#5) :=
  fy hP hCL sl2 72 6560 (0x4e1c1ddd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1316 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6564) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0f#5 0x1e#5) :=
  fy hP hCL sl2 73 6564 (0x4e1c1dfe#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1320 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6568) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x13#5 0x1f#5) :=
  fy hP hCL sl2 74 6568 (0x4e1c1e7f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1324 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6572) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x10#5) :=
  fy hP hCL sl2 75 6572 (0x4c9f2030#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1328 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6576) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x14#5 0x08#5) :=
  fy hP hCL sl2 76 6576 (0x4e1c1e88#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1332 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6580) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x15#5 0x09#5) :=
  fy hP hCL sl2 77 6580 (0x4e1c1ea9#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1336 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6584) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x16#5 0x0a#5) :=
  fy hP hCL sl2 78 6584 (0x4e1c1eca#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1340 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6588) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x17#5 0x0b#5) :=
  fy hP hCL sl2 79 6588 (0x4e1c1eeb#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1344 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6592) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) :=
  fy hP hCL sl2 80 6592 (0x4c9f2034#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1348 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6596) = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :=
  fy hP hCL sl2 81 6596 (0x2a0503e6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1352 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6600) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x00c#12 false) :=
  fy hP hCL sl2 82 6600 (0x11003108#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1356 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6604) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x00c#12 false) :=
  fy hP hCL sl2 83 6604 (0xf1003042#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1360 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6608) = some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0xfffffffffffffbf0#64) :=
  fy hP hCL sl2 84 6608 (0x54ffdf82#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1364 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6612) = some (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fy hP hCL sl2 85 6612 (0x6cc22fea#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1368 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6616) = some (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fy hP hCL sl2 86 6616 (0x6cc227e8#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1372 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6620) = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fy hP hCL sl2 87 6620 (0xa8c163f7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1376 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6624) = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fy hP hCL sl2 88 6624 (0xa8c15bf5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1380 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6628) = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fy hP hCL sl2 89 6628 (0xa8c153f3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1384 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6632) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x00c#12 false) :=
  fy hP hCL sl2 90 6632 (0x91003042#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1388 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6636) = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) 0x00000000000004bc#64) :=
  fy hP hCL sl2 91 6636 (0xb40025e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1392 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6640) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x00c#12 false) :=
  fy hP hCL sl2 92 6640 (0x51003108#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1396 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6644) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x002#12 false) :=
  fy hP hCL sl2 93 6644 (0xf100085f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1400 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6648) = some (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000394#64) :=
  fy hP hCL sl2 94 6648 (0x54001ca9#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1404 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6652) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x006#12 false) :=
  fy hP hCL sl2 95 6652 (0xf100185f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1408 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6656) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x003#12 false) :=
  fy hP hCL sl2 96 6656 (0xd1000c42#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1412 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6660) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x003#12 false) :=
  fy hP hCL sl2 97 6660 (0x11000d08#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1416 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6664) = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000258#64) :=
  fy hP hCL sl2 98 6664 (0x540012c3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1420 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6668) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x003#12 false) :=
  fy hP hCL sl2 99 6668 (0xd1000c42#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1424 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6672) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x003#12 false) :=
  fy hP hCL sl2 100 6672 (0x11000d08#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1428 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6676) = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x000000000000000c#64) :=
  fy hP hCL sl2 101 6676 (0x54000063#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1432 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6680) = some (Arm64.Instr.nop) :=
  fy hP hCL sl2 102 6680 (0xd503201f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1436 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6684) = some (Arm64.Instr.nop) :=
  fy hP hCL sl2 103 6684 (0xd503201f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1440 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6688) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl2 104 6688 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1444 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6692) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl2 105 6692 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1448 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6696) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl2 106 6696 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1452 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6700) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl2 107 6700 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1456 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6704) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl2 108 6704 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1460 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6708) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl2 109 6708 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1464 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6712) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x02#5) :=
  fy hP hCL sl2 110 6712 (0x4e28485b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1468 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6716) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl2 111 6716 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1472 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6720) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x02#5) :=
  fy hP hCL sl2 112 6720 (0x4e28485c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1476 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6724) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl2 113 6724 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1480 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6728) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x02#5) :=
  fy hP hCL sl2 114 6728 (0x4e28485d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1484 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6732) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl2 115 6732 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1488 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6736) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl2 116 6736 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1492 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6740) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x002#12 false) :=
  fy hP hCL sl2 117 6740 (0x710008c6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1496 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6744) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl2 118 6744 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1500 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6748) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl2 119 6748 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1504 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6752) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl2 120 6752 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1508 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6756) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl2 121 6756 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1512 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6760) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl2 122 6760 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1516 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6764) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl2 123 6764 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1520 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6768) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x03#5) :=
  fy hP hCL sl2 124 6768 (0x4e28487b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1524 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6772) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl2 125 6772 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1528 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6776) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x03#5) :=
  fy hP hCL sl2 126 6776 (0x4e28487c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1532 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6780) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl2 127 6780 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

def words3 : List (BitVec 32) := [
  0x4e28487d#32,
  0x4e286bbd#32,
  0x4cdf78e3#32,
  0x54fffcac#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x4e28485b#32,
  0x4e286b7b#32,
  0x4e28485c#32,
  0x4e286b9c#32,
  0x4e28485d#32,
  0x4e286bbd#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4e28487a#32,
  0x4e286b5a#32,
  0x4e28487b#32,
  0x4e286b7b#32,
  0x4e28487c#32,
  0x4e286b9c#32,
  0x4e28487d#32,
  0x4e286bbd#32,
  0x4cdf78e3#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x11000509#32,
  0x1100090a#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x11000d0c#32,
  0x1100110b#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x1100150d#32,
  0x1100190e#32,
  0x5ac00929#32,
  0x4e28485b#32,
  0x4e286b7b#32,
  0x5ac0094a#32,
  0x5ac0098c#32,
  0x4e28485c#32,
  0x4e286b9c#32,
  0x5ac0096b#32,
  0x5ac009ad#32,
  0x4e28485d#32,
  0x4e286bbd#32,
  0x5ac009ce#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4cdf2004#32,
  0x4e28487a#32,
  0x4e286b5a#32,
  0x4e28487b#32,
  0x4e286b7b#32,
  0x4cdfa010#32,
  0x4e28487c#32,
  0x4e286b9c#32,
  0x4e28487d#32,
  0x4e286bbd#32,
  0x4cdf78e3#32,
  0xaa0303e7#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x4e28485b#32,
  0x4e286b7b#32,
  0x4e28485c#32,
  0x4e286b9c#32,
  0x4e28485d#32,
  0x4e286bbd#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0xce016084#32,
  0x4e284879#32,
  0xce0164a5#32,
  0x4e28487a#32,
  0xce0168c6#32,
  0x4e28487b#32,
  0xce016ce7#32,
  0x4e28487c#32,
  0xce017210#32,
  0x4e28487d#32,
  0xce017631#32,
  0x4cdf78e3#32,
  0x4ea01c18#32,
  0x4ea01c19#32,
  0x4ea01c1a#32,
  0x4ea01c1b#32,
  0x4ea01c1c#32,
  0x4ea01c1d#32,
  0x4e1c1d38#32,
  0x4e1c1d59#32,
  0x4c9f2024#32,
  0x4e1c1d9a#32,
  0x4e1c1d7b#32,
  0x4c9fa030#32,
  0x4e1c1dbc#32,
  0x4e1c1ddd#32,
  0xb4001362#32,
  0x2a0503e6#32,
  0xf100085f#32,
  0x54000a29#32,
  0xd1000c42#32,
  0x11000d08#32,
  0x14000003#32,
  0xd503201f#32,
  0xd503201f#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x4cdf78e2#32,
  0x710008c6#32]

theorem sl3 : Slice 6784 words3 := by
  unfold Slice words3; decide +kernel

theorem f1536 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6784) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x03#5) :=
  fy hP hCL sl3 0 6784 (0x4e28487d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1540 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6788) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl3 1 6788 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1544 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6792) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl3 2 6792 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1548 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6796) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0xffffffffffffff94#64) :=
  fy hP hCL sl3 3 6796 (0x54fffcac#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1552 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6800) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl3 4 6800 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1556 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6804) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl3 5 6804 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1560 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6808) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl3 6 6808 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1564 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6812) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl3 7 6812 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1568 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6816) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl3 8 6816 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1572 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6820) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl3 9 6820 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1576 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6824) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x02#5) :=
  fy hP hCL sl3 10 6824 (0x4e28485b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1580 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6828) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl3 11 6828 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1584 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6832) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x02#5) :=
  fy hP hCL sl3 12 6832 (0x4e28485c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1588 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6836) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl3 13 6836 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1592 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6840) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x02#5) :=
  fy hP hCL sl3 14 6840 (0x4e28485d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1596 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6844) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl3 15 6844 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1600 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6848) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl3 16 6848 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1604 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6852) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl3 17 6852 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1608 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6856) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl3 18 6856 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1612 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6860) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl3 19 6860 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1616 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6864) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl3 20 6864 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1620 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6868) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl3 21 6868 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1624 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6872) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl3 22 6872 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1628 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6876) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x03#5) :=
  fy hP hCL sl3 23 6876 (0x4e28487b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1632 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6880) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl3 24 6880 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1636 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6884) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x03#5) :=
  fy hP hCL sl3 25 6884 (0x4e28487c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1640 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6888) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl3 26 6888 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1644 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6892) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x03#5) :=
  fy hP hCL sl3 27 6892 (0x4e28487d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1648 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6896) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl3 28 6896 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1652 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6900) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl3 29 6900 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1656 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6904) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl3 30 6904 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1660 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6908) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl3 31 6908 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1664 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6912) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fy hP hCL sl3 32 6912 (0x11000509#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1668 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6916) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x08#5) 0x002#12 false) :=
  fy hP hCL sl3 33 6916 (0x1100090a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1672 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6920) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl3 34 6920 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1676 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6924) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl3 35 6924 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1680 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6928) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x08#5) 0x003#12 false) :=
  fy hP hCL sl3 36 6928 (0x11000d0c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1684 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6932) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x08#5) 0x004#12 false) :=
  fy hP hCL sl3 37 6932 (0x1100110b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1688 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6936) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl3 38 6936 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1692 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6940) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl3 39 6940 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1696 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6944) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x08#5) 0x005#12 false) :=
  fy hP hCL sl3 40 6944 (0x1100150d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1700 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6948) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x08#5) 0x006#12 false) :=
  fy hP hCL sl3 41 6948 (0x1100190e#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1704 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6952) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5)) :=
  fy hP hCL sl3 42 6952 (0x5ac00929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1708 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6956) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x02#5) :=
  fy hP hCL sl3 43 6956 (0x4e28485b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1712 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6960) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl3 44 6960 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1716 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6964) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5)) :=
  fy hP hCL sl3 45 6964 (0x5ac0094a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1720 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6968) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5)) :=
  fy hP hCL sl3 46 6968 (0x5ac0098c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1724 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6972) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x02#5) :=
  fy hP hCL sl3 47 6972 (0x4e28485c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1728 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6976) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl3 48 6976 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1732 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6980) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5)) :=
  fy hP hCL sl3 49 6980 (0x5ac0096b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1736 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6984) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fy hP hCL sl3 50 6984 (0x5ac009ad#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1740 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6988) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x02#5) :=
  fy hP hCL sl3 51 6988 (0x4e28485d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1744 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6992) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl3 52 6992 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1748 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 6996) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5)) :=
  fy hP hCL sl3 53 6996 (0x5ac009ce#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1752 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7000) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl3 54 7000 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1756 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7004) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl3 55 7004 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1760 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7008) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl3 56 7008 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1764 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7012) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl3 57 7012 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1768 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7016) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl3 58 7016 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1772 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7020) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 4 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl3 59 7020 (0x4cdf2004#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1776 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7024) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl3 60 7024 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1780 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7028) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl3 61 7028 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1784 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7032) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x03#5) :=
  fy hP hCL sl3 62 7032 (0x4e28487b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1788 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7036) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl3 63 7036 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1792 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7040) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 2 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x10#5) :=
  fy hP hCL sl3 64 7040 (0x4cdfa010#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1796 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7044) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x03#5) :=
  fy hP hCL sl3 65 7044 (0x4e28487c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1800 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7048) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl3 66 7048 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1804 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7052) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x03#5) :=
  fy hP hCL sl3 67 7052 (0x4e28487d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1808 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7056) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl3 68 7056 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1812 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7060) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl3 69 7060 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1816 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7064) = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0) :=
  fy hP hCL sl3 70 7064 (0xaa0303e7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1820 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7068) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl3 71 7068 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1824 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7072) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl3 72 7072 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1828 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7076) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl3 73 7076 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1832 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7080) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl3 74 7080 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1836 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7084) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl3 75 7084 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1840 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7088) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl3 76 7088 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1844 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7092) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x02#5) :=
  fy hP hCL sl3 77 7092 (0x4e28485b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1848 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7096) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1b#5 0x1b#5) :=
  fy hP hCL sl3 78 7096 (0x4e286b7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1852 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7100) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x02#5) :=
  fy hP hCL sl3 79 7100 (0x4e28485c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1856 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7104) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1c#5 0x1c#5) :=
  fy hP hCL sl3 80 7104 (0x4e286b9c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1860 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7108) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x02#5) :=
  fy hP hCL sl3 81 7108 (0x4e28485d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1864 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7112) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1d#5 0x1d#5) :=
  fy hP hCL sl3 82 7112 (0x4e286bbd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1868 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7116) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl3 83 7116 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1872 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7120) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl3 84 7120 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1876 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7124) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x18#5 0x04#5 0x04#5) :=
  fy hP hCL sl3 85 7124 (0xce016084#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1880 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7128) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl3 86 7128 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1884 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7132) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x19#5 0x05#5 0x05#5) :=
  fy hP hCL sl3 87 7132 (0xce0164a5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1888 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7136) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl3 88 7136 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1892 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7140) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1a#5 0x06#5 0x06#5) :=
  fy hP hCL sl3 89 7140 (0xce0168c6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1896 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7144) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1b#5 0x03#5) :=
  fy hP hCL sl3 90 7144 (0x4e28487b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1900 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7148) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1b#5 0x07#5 0x07#5) :=
  fy hP hCL sl3 91 7148 (0xce016ce7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1904 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7152) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1c#5 0x03#5) :=
  fy hP hCL sl3 92 7152 (0x4e28487c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1908 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7156) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1c#5 0x10#5 0x10#5) :=
  fy hP hCL sl3 93 7156 (0xce017210#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1912 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7160) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1d#5 0x03#5) :=
  fy hP hCL sl3 94 7160 (0x4e28487d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1916 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7164) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x11#5 0x11#5) :=
  fy hP hCL sl3 95 7164 (0xce017631#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1920 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7168) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl3 96 7168 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1924 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7172) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x18#5) :=
  fy hP hCL sl3 97 7172 (0x4ea01c18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1928 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7176) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x19#5) :=
  fy hP hCL sl3 98 7176 (0x4ea01c19#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1932 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7180) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1a#5) :=
  fy hP hCL sl3 99 7180 (0x4ea01c1a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1936 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7184) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1b#5) :=
  fy hP hCL sl3 100 7184 (0x4ea01c1b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1940 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7188) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1c#5) :=
  fy hP hCL sl3 101 7188 (0x4ea01c1c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1944 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7192) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1d#5) :=
  fy hP hCL sl3 102 7192 (0x4ea01c1d#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1948 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7196) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x09#5 0x18#5) :=
  fy hP hCL sl3 103 7196 (0x4e1c1d38#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1952 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7200) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0a#5 0x19#5) :=
  fy hP hCL sl3 104 7200 (0x4e1c1d59#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1956 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7204) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 4 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl3 105 7204 (0x4c9f2024#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1960 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7208) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0c#5 0x1a#5) :=
  fy hP hCL sl3 106 7208 (0x4e1c1d9a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1964 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7212) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0b#5 0x1b#5) :=
  fy hP hCL sl3 107 7212 (0x4e1c1d7b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1968 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7216) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 2 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x10#5) :=
  fy hP hCL sl3 108 7216 (0x4c9fa030#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1972 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7220) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0d#5 0x1c#5) :=
  fy hP hCL sl3 109 7220 (0x4e1c1dbc#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1976 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7224) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0e#5 0x1d#5) :=
  fy hP hCL sl3 110 7224 (0x4e1c1ddd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1980 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7228) = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) 0x000000000000026c#64) :=
  fy hP hCL sl3 111 7228 (0xb4001362#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1984 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7232) = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :=
  fy hP hCL sl3 112 7232 (0x2a0503e6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1988 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7236) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x002#12 false) :=
  fy hP hCL sl3 113 7236 (0xf100085f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1992 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7240) = some (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000144#64) :=
  fy hP hCL sl3 114 7240 (0x54000a29#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f1996 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7244) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x003#12 false) :=
  fy hP hCL sl3 115 7244 (0xd1000c42#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2000 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7248) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x003#12 false) :=
  fy hP hCL sl3 116 7248 (0x11000d08#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2004 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7252) = some (Arm64.Instr.b 0x000000000000000c#64) :=
  fy hP hCL sl3 117 7252 (0x14000003#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2016 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7264) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl3 120 7264 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2020 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7268) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl3 121 7268 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2024 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7272) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl3 122 7272 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2028 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7276) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl3 123 7276 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2032 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7280) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl3 124 7280 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2036 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7284) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl3 125 7284 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2040 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7288) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl3 126 7288 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2044 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7292) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x002#12 false) :=
  fy hP hCL sl3 127 7292 (0x710008c6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

def words4 : List (BitVec 32) := [
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4e28487a#32,
  0x4e286b5a#32,
  0x4cdf78e3#32,
  0x54fffe2c#32,
  0x4e284858#32,
  0x4e286b09#32,
  0x4e284859#32,
  0x4e286b2a#32,
  0x4cdf6004#32,
  0x4ea01c18#32,
  0x4e28485a#32,
  0x4e286b5a#32,
  0x4cdf78e2#32,
  0x4ea01c19#32,
  0x4e284869#32,
  0x4e286929#32,
  0x4e28486a#32,
  0x4e28694a#32,
  0x4e28487a#32,
  0x4e286b4b#32,
  0x4cdf78e3#32,
  0x4ea01c1a#32,
  0x11000509#32,
  0x4e284849#32,
  0x4e286929#32,
  0x4e28484a#32,
  0x4e28694a#32,
  0x1100090a#32,
  0x4e28484b#32,
  0x4e28696b#32,
  0x4cdf78e2#32,
  0x11000d08#32,
  0x4e284869#32,
  0x4e286929#32,
  0x4e28486a#32,
  0x4e28694a#32,
  0x5ac00929#32,
  0x4e28486b#32,
  0x4e28696b#32,
  0x4cdf78e3#32,
  0x4e1c1d38#32,
  0xaa0303e7#32,
  0x5ac0094a#32,
  0x4e284849#32,
  0x4e286929#32,
  0x4e28484a#32,
  0x4e28694a#32,
  0x4e1c1d59#32,
  0x5ac0090c#32,
  0x4e28484b#32,
  0x4e28696b#32,
  0x4e1c1d9a#32,
  0x4e284869#32,
  0x4e28486a#32,
  0x4e28486b#32,
  0xce012484#32,
  0x4cdf78e2#32,
  0xce0128a5#32,
  0x2a0503e6#32,
  0xce012cc6#32,
  0x4cdf78e3#32,
  0x4c9f6024#32,
  0xb4000902#32,
  0xf100045f#32,
  0x54000580#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4cdf78e2#32,
  0x710008c6#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4cdf78e3#32,
  0x54fffeac#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4cdf78e3#32,
  0x4cdfa004#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4e284879#32,
  0x4e286b39#32,
  0x4cdf78e3#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284859#32,
  0x4e286b39#32,
  0x4e284878#32,
  0x4e284879#32,
  0xce016084#32,
  0xce0164a5#32,
  0x4c9fa024#32,
  0x1400001b#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4cdf78e2#32,
  0x710008c6#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4cdf78e3#32,
  0x54ffff2c#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4cdf78e3#32,
  0x4c407004#32,
  0x4e284858#32]

theorem sl4 : Slice 7296 words4 := by
  unfold Slice words4; decide +kernel

theorem f2048 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7296) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl4 0 7296 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2052 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7300) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 1 7300 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2056 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7304) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl4 2 7304 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2060 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7308) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl4 3 7308 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2064 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7312) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl4 4 7312 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2068 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7316) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl4 5 7316 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2072 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7320) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 6 7320 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2076 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7324) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0xffffffffffffffc4#64) :=
  fy hP hCL sl4 7 7324 (0x54fffe2c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2080 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7328) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl4 8 7328 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2084 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7332) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x18#5) :=
  fy hP hCL sl4 9 7332 (0x4e286b09#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2088 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7336) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl4 10 7336 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2092 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7340) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x19#5) :=
  fy hP hCL sl4 11 7340 (0x4e286b2a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2096 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7344) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 3 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl4 12 7344 (0x4cdf6004#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2100 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7348) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x18#5) :=
  fy hP hCL sl4 13 7348 (0x4ea01c18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2104 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7352) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x02#5) :=
  fy hP hCL sl4 14 7352 (0x4e28485a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2108 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7356) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x1a#5 0x1a#5) :=
  fy hP hCL sl4 15 7356 (0x4e286b5a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2112 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7360) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl4 16 7360 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2116 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7364) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x19#5) :=
  fy hP hCL sl4 17 7364 (0x4ea01c19#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2120 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7368) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x03#5) :=
  fy hP hCL sl4 18 7368 (0x4e284869#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2124 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7372) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl4 19 7372 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2128 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7376) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x03#5) :=
  fy hP hCL sl4 20 7376 (0x4e28486a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2132 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7380) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl4 21 7380 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2136 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7384) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x1a#5 0x03#5) :=
  fy hP hCL sl4 22 7384 (0x4e28487a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2140 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7388) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x1a#5) :=
  fy hP hCL sl4 23 7388 (0x4e286b4b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2144 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7392) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 24 7392 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2148 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7396) = some (Arm64.Instr.simdThreeSame true false 0x2#2 0x00#5 0x03#5 0x00#5 0x1a#5) :=
  fy hP hCL sl4 25 7396 (0x4ea01c1a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2152 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7400) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fy hP hCL sl4 26 7400 (0x11000509#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2156 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7404) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x02#5) :=
  fy hP hCL sl4 27 7404 (0x4e284849#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2160 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7408) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl4 28 7408 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2164 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7412) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x02#5) :=
  fy hP hCL sl4 29 7412 (0x4e28484a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2168 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7416) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl4 30 7416 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2172 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7420) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x08#5) 0x002#12 false) :=
  fy hP hCL sl4 31 7420 (0x1100090a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2176 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7424) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x02#5) :=
  fy hP hCL sl4 32 7424 (0x4e28484b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2180 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7428) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl4 33 7428 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2184 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7432) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl4 34 7432 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2188 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7436) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x003#12 false) :=
  fy hP hCL sl4 35 7436 (0x11000d08#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2192 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7440) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x03#5) :=
  fy hP hCL sl4 36 7440 (0x4e284869#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2196 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7444) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl4 37 7444 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2200 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7448) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x03#5) :=
  fy hP hCL sl4 38 7448 (0x4e28486a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2204 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7452) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl4 39 7452 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2208 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7456) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5)) :=
  fy hP hCL sl4 40 7456 (0x5ac00929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2212 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7460) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x03#5) :=
  fy hP hCL sl4 41 7460 (0x4e28486b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2216 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7464) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl4 42 7464 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2220 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7468) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 43 7468 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2224 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7472) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x09#5 0x18#5) :=
  fy hP hCL sl4 44 7472 (0x4e1c1d38#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2228 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7476) = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0) :=
  fy hP hCL sl4 45 7476 (0xaa0303e7#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2232 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7480) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5)) :=
  fy hP hCL sl4 46 7480 (0x5ac0094a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2236 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7484) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x02#5) :=
  fy hP hCL sl4 47 7484 (0x4e284849#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2240 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7488) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x09#5 0x09#5) :=
  fy hP hCL sl4 48 7488 (0x4e286929#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2244 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7492) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x02#5) :=
  fy hP hCL sl4 49 7492 (0x4e28484a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2248 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7496) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0a#5 0x0a#5) :=
  fy hP hCL sl4 50 7496 (0x4e28694a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2252 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7500) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0a#5 0x19#5) :=
  fy hP hCL sl4 51 7500 (0x4e1c1d59#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2256 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7504) = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x08#5)) :=
  fy hP hCL sl4 52 7504 (0x5ac0090c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2260 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7508) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x02#5) :=
  fy hP hCL sl4 53 7508 (0x4e28484b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2264 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7512) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x0b#5 0x0b#5) :=
  fy hP hCL sl4 54 7512 (0x4e28696b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2268 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7516) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x3#4 0x0c#5 0x1a#5) :=
  fy hP hCL sl4 55 7516 (0x4e1c1d9a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2272 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7520) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x09#5 0x03#5) :=
  fy hP hCL sl4 56 7520 (0x4e284869#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2276 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7524) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0a#5 0x03#5) :=
  fy hP hCL sl4 57 7524 (0x4e28486a#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2280 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7528) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x0b#5 0x03#5) :=
  fy hP hCL sl4 58 7528 (0x4e28486b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2284 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7532) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x09#5 0x04#5 0x04#5) :=
  fy hP hCL sl4 59 7532 (0xce012484#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2288 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7536) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl4 60 7536 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2292 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7540) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x0a#5 0x05#5 0x05#5) :=
  fy hP hCL sl4 61 7540 (0xce0128a5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2296 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7544) = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :=
  fy hP hCL sl4 62 7544 (0x2a0503e6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2300 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7548) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x0b#5 0x06#5 0x06#5) :=
  fy hP hCL sl4 63 7548 (0xce012cc6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2304 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7552) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 64 7552 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2308 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7556) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 3 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl4 65 7556 (0x4c9f6024#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2312 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7560) = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) 0x0000000000000120#64) :=
  fy hP hCL sl4 66 7560 (0xb4000902#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2316 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7564) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x001#12 false) :=
  fy hP hCL sl4 67 7564 (0xf100045f#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2320 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7568) = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000000b0#64) :=
  fy hP hCL sl4 68 7568 (0x54000580#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2324 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7572) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl4 69 7572 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2328 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7576) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 70 7576 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2332 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7580) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl4 71 7580 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2336 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7584) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl4 72 7584 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2340 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7588) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl4 73 7588 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2344 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7592) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x002#12 false) :=
  fy hP hCL sl4 74 7592 (0x710008c6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2348 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7596) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl4 75 7596 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2352 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7600) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 76 7600 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2356 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7604) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl4 77 7604 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2360 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7608) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl4 78 7608 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2364 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7612) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 79 7612 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2368 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7616) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0xffffffffffffffd4#64) :=
  fy hP hCL sl4 80 7616 (0x54fffeac#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2372 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7620) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl4 81 7620 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2376 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7624) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 82 7624 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2380 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7628) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl4 83 7628 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2384 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7632) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl4 84 7632 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2388 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7636) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl4 85 7636 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2392 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7640) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl4 86 7640 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2396 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7644) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 87 7644 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2400 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7648) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl4 88 7648 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2404 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7652) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl4 89 7652 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2408 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7656) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 90 7656 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2412 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7660) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 2 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl4 91 7660 (0x4cdfa004#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2416 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7664) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl4 92 7664 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2420 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7668) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 93 7668 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2424 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7672) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl4 94 7672 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2428 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7676) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl4 95 7676 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2432 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7680) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl4 96 7680 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2436 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7684) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl4 97 7684 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2440 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7688) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 98 7688 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2444 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7692) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl4 99 7692 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2448 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7696) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl4 100 7696 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2452 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7700) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 101 7700 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2456 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7704) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl4 102 7704 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2460 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7708) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 103 7708 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2464 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7712) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x02#5) :=
  fy hP hCL sl4 104 7712 (0x4e284859#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2468 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7716) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x19#5 0x19#5) :=
  fy hP hCL sl4 105 7716 (0x4e286b39#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2472 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7720) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl4 106 7720 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2476 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7724) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x19#5 0x03#5) :=
  fy hP hCL sl4 107 7724 (0x4e284879#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2480 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7728) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x18#5 0x04#5 0x04#5) :=
  fy hP hCL sl4 108 7728 (0xce016084#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2484 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7732) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x19#5 0x05#5 0x05#5) :=
  fy hP hCL sl4 109 7732 (0xce0164a5#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2488 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7736) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 2 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl4 110 7736 (0x4c9fa024#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2492 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7740) = some (Arm64.Instr.b 0x000000000000006c#64) :=
  fy hP hCL sl4 111 7740 (0x1400001b#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2496 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7744) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl4 112 7744 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2500 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7748) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 113 7748 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2504 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7752) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl4 114 7752 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2508 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7756) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x002#12 false) :=
  fy hP hCL sl4 115 7756 (0x710008c6#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2512 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7760) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl4 116 7760 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2516 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7764) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 117 7764 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2520 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7768) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 118 7768 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2524 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7772) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0xffffffffffffffe4#64) :=
  fy hP hCL sl4 119 7772 (0x54ffff2c#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2528 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7776) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl4 120 7776 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2532 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7780) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 121 7780 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2536 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7784) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl4 122 7784 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2540 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7788) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl4 123 7788 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2544 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7792) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl4 124 7792 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2548 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7796) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl4 125 7796 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2552 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7800) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x04#5) :=
  fy hP hCL sl4 126 7800 (0x4c407004#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2556 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7804) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl4 127 7804 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

def words5 : List (BitVec 32) := [
  0x4e286b18#32,
  0x4cdf78e2#32,
  0x4e284878#32,
  0x4e286b18#32,
  0x4cdf78e3#32,
  0x4e284858#32,
  0x4e286b18#32,
  0x4e284878#32,
  0xce016084#32,
  0x4c9f7024#32,
  0x6d4127e8#32,
  0x6d422fea#32,
  0x6d4337ec#32,
  0x6d443fee#32,
  0xf84507fd#32,
  0xd65f03c0#32]

theorem sl5 : Slice 7808 words5 := by
  unfold Slice words5; decide +kernel

theorem f2560 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7808) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl5 0 7808 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2564 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7812) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x02#5) :=
  fy hP hCL sl5 1 7812 (0x4cdf78e2#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2568 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7816) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl5 2 7816 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2572 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7820) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl5 3 7820 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2576 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7824) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x07#5) true 0x1f#5 0x03#5) :=
  fy hP hCL sl5 4 7824 (0x4cdf78e3#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2580 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7828) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x02#5) :=
  fy hP hCL sl5 5 7828 (0x4e284858#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2584 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7832) = some (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x18#5 0x18#5) :=
  fy hP hCL sl5 6 7832 (0x4e286b18#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2588 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7836) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x18#5 0x03#5) :=
  fy hP hCL sl5 7 7836 (0x4e284878#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2592 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7840) = some (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x18#5 0x04#5 0x04#5) :=
  fy hP hCL sl5 8 7840 (0xce016084#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2596 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7844) = some (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x04#5) :=
  fy hP hCL sl5 9 7844 (0x4c9f7024#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2600 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7848) = some (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fy hP hCL sl5 10 7848 (0x6d4127e8#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2604 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7852) = some (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fy hP hCL sl5 11 7852 (0x6d422fea#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2608 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7856) = some (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) :=
  fy hP hCL sl5 12 7856 (0x6d4337ec#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2612 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7860) = some (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64)) :=
  fy hP hCL sl5 13 7860 (0x6d443fee#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2616 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7864) = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64)) :=
  fy hP hCL sl5 14 7864 (0xf84507fd#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

theorem f2620 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 7868) = some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fy hP hCL sl5 15 7868 (0xd65f03c0#32) _ (by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

end AesGcmCtAes.Ctr32U12
end

section
/-! # The two-block and one-block tails, offsets `0x1d8c` to `0x1ea8` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

set_option maxHeartbeats 4000000 in
/-- One last block. -/
theorem pass1 (c : Ctx) (j : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (S : Core c j fr r v m) (hK : Keep c r)
    (hs : St c [24#5] v j 0) (hn : j + 1 = c.n) (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 7744) r (c.F + 112#64) ps m v)
      Goal := by
  have hP := c.hP
  have hm0 := S.mem
  have hCL : (P c.pl c.ex).CodeLoaded m := S.code
  have hnr := c.nr
  have C : LoopCode c [24#5] 7744 0xffffffffffffffe4#64 :=
    { p1 := ⟨fun _ hCL => f2496 hP hCL, fun _ hCL => f2500 hP hCL, trivial⟩
      ld2 := fun _ hCL => f2504 hP hCL
      sub := fun _ hCL => f2508 hP hCL
      p2 := ⟨fun _ hCL => f2512 hP hCL, fun _ hCL => f2516 hP hCL, trivial⟩
      ld3 := fun _ hCL => f2520 hP hCL
      br := fun _ hCL => f2524 hP hCL
      back := by decide
      nd := by decide
      n2 := by decide
      n3 := by decide }
  refine rounds_loop c C j j fr m hm0 hCL _ Goal 7776 rfl ((c.Nr - 6) / 2 - 1) 0 r ps v (by omega) hs S.v2
    S.v3 S.r7 S.r6 fun r' ps' v' s' w2 w3 w7 kr kv => ?_
  obtain ⟨t, hN⟩ : ∃ t, c.Nr = t + 6 := ⟨c.Nr - 6, by omega⟩
  have et : c.Nr - 6 = t := by omega
  rw [et] at s' w2 w3 w7
  have h24 : v' 24#5 = wst c.K (c.cv (j + 0)) t := s' 0 (by decide)
  have h1 : v' 1#5 = c.K (t + 6) := by
    rw [kv 1#5 (by decide) (by decide) (by decide), S.v1, hN]
  have r0 : r' 0#5 = c.X0 + BitVec.ofNat 64 (16 * (j + 0)) := by
    rw [kr 0#5 (by decide) (by decide), S.r0, Nat.add_zero]
  have r1 : r' 1#5 = c.X1 + BitVec.ofNat 64 (16 * (j + 0)) := by
    rw [kr 1#5 (by decide) (by decide), S.r1, Nat.add_zero]
  have hm := hm0
  have hK' : Keep c r' := ⟨fun i a b => by
      rw [kr i (fun e => by subst e; simp at a) (fun e => by subst e; simp at a)]; exact hK.1 i a b,
    by rw [kr 30#5 (by decide) (by decide)]; exact hK.2⟩

  refine Reach.mk c.hrun (f2528 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2532 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine ldk (i := t + 2) (f2536 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2540 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2544 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine ldk (i := t + 3) (f2548 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine ld1n (i := j + 0) (f2552 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]) (by omega) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2556 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2560 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine ldk (i := t + 4) (f2564 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2568 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2572 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine ldk (i := t + 5) (f2576 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2580 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2584 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2588 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine Reach.mk c.hrun (f2592 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  refine st1 (i := j + 0) (f2596 hP hCL) hCL hm (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]) (by omega) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) fun m7844 hCL hm => ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h1, w2, w3, w7, r0, r1]
  have e : j + 0 + 1 = c.n := by omega
  rw [e] at hm
  refine E _ _ _ _ _ ?_ hCL hm S.frame
  repeat' (refine Keep.upd ?_ _ (by decide) _)
  exact hK'

set_option maxHeartbeats 4000000 in
/-- Two last blocks. -/
theorem pass2 (c : Ctx) (j : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (S : Core c j fr r v m) (hK : Keep c r)
    (hs : St c [24#5, 25#5] v j 0) (hn : j + 2 = c.n) (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 7572) r (c.F + 112#64) ps m v)
      Goal := by
  have hP := c.hP
  have hm0 := S.mem
  have hCL : (P c.pl c.ex).CodeLoaded m := S.code
  have hnr := c.nr
  have C : LoopCode c [24#5, 25#5] 7572 0xffffffffffffffd4#64 :=
    { p1 := ⟨fun _ hCL => f2324 hP hCL, fun _ hCL => f2328 hP hCL, ⟨fun _ hCL => f2332 hP hCL, fun _ hCL => f2336 hP hCL, trivial⟩⟩
      ld2 := fun _ hCL => f2340 hP hCL
      sub := fun _ hCL => f2344 hP hCL
      p2 := ⟨fun _ hCL => f2348 hP hCL, fun _ hCL => f2352 hP hCL, ⟨fun _ hCL => f2356 hP hCL, fun _ hCL => f2360 hP hCL, trivial⟩⟩
      ld3 := fun _ hCL => f2364 hP hCL
      br := fun _ hCL => f2368 hP hCL
      back := by decide
      nd := by decide
      n2 := by decide
      n3 := by decide }
  refine rounds_loop c C j j fr m hm0 hCL _ Goal 7620 rfl ((c.Nr - 6) / 2 - 1) 0 r ps v (by omega) hs S.v2
    S.v3 S.r7 S.r6 fun r' ps' v' s' w2 w3 w7 kr kv => ?_
  obtain ⟨t, hN⟩ : ∃ t, c.Nr = t + 6 := ⟨c.Nr - 6, by omega⟩
  have et : c.Nr - 6 = t := by omega
  rw [et] at s' w2 w3 w7
  have h24 : v' 24#5 = wst c.K (c.cv (j + 0)) t := s' 0 (by decide)
  have h25 : v' 25#5 = wst c.K (c.cv (j + 1)) t := s' 1 (by decide)
  have h1 : v' 1#5 = c.K (t + 6) := by
    rw [kv 1#5 (by decide) (by decide) (by decide), S.v1, hN]
  have r0 : r' 0#5 = c.X0 + BitVec.ofNat 64 (16 * (j + 0)) := by
    rw [kr 0#5 (by decide) (by decide), S.r0, Nat.add_zero]
  have r1 : r' 1#5 = c.X1 + BitVec.ofNat 64 (16 * (j + 0)) := by
    rw [kr 1#5 (by decide) (by decide), S.r1, Nat.add_zero]
  have r3 : r' 3#5 = c.X3 := by rw [kr 3#5 (by decide) (by decide), S.r3]
  have hm := hm0
  have hK' : Keep c r' := ⟨fun i a b => by
      rw [kr i (fun e => by subst e; simp at a) (fun e => by subst e; simp at a)]; exact hK.1 i a b,
    by rw [kr 30#5 (by decide) (by decide)]; exact hK.2⟩

  refine Reach.mk c.hrun (f2372 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2376 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2380 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2384 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine ldk (i := t + 2) (f2388 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2392 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2396 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2400 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2404 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine ldk (i := t + 3) (f2408 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine ld2 (i := j + 0) (f2412 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]) (by omega) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2416 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2420 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2424 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2428 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine ldk (i := t + 4) (f2432 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2436 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2440 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2444 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2448 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine ldk (i := t + 5) (f2452 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2456 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2460 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2464 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2468 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2472 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2476 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2480 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2484 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine st2 (i := j + 0) (f2488 hP hCL) hCL hm (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]) (by omega) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) fun m7736 hCL hm => ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h1, w2, w3, w7, r0, r1, r3]
  refine Reach.mk c.hrun (f2492 hP hCL) ?_
  rw [ex_b, show c.pl.base + BitVec.ofNat 64 7740 + 108#64 = c.pl.base + BitVec.ofNat 64 7848 by
    rw [BitVec.add_assoc]; rfl]
  have e : j + 0 + 2 = c.n := by omega
  rw [e] at hm
  refine E _ _ _ _ _ ?_ hCL hm S.frame
  repeat' (refine Keep.upd ?_ _ (by decide) _)
  exact hK'

/-- Offset `0x1d8c`: one or two blocks left. -/
theorem tail (c : Ctx) (j : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (S : Core c j fr r v m) (hK : Keep c r)
    (hs : St c [24#5, 25#5] v j 0) (R : Nat) (hR : R = 1 ∨ R = 2) (hn : j + R = c.n)
    (h2 : r 2#5 = BitVec.ofNat 64 R) (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 7564) r (c.F + 112#64) ps m v)
      Goal := by
  have hP := c.hP
  have hCL : (P c.pl c.ex).CodeLoaded m := S.code
  refine Reach.mk c.hrun (f2316 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4, h2]
  refine Reach.mk c.hrun (f2320 hP hCL) ?_
  rw [ex_bcond, show BitVec.zeroExtend 64 1#12 = 1#64 from rfl]
  have cd : ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 R) (~~~1#64) true).2 =
      decide (R = 1) := by
    rcases hR with h | h <;> subst h <;> decide
  rw [cd]
  by_cases h1 : R = 1
  · rw [decide_eq_true h1, if_pos rfl, show c.pl.base + BitVec.ofNat 64 (7564 + 4) + 176#64 =
      c.pl.base + BitVec.ofNat 64 7744 by rw [BitVec.add_assoc]; rfl]
    refine pass1 c j fr r _ m v S hK (fun q hq => ?_) (by omega) Goal E
    have : q = 0 := by simpa using hq
    subst this; exact hs 0 (by decide)
  · rw [decide_eq_false h1, if_neg (by decide), pc4]
    exact pass2 c j fr r _ m v S hK hs (by omega) Goal E

end AesGcmCtAes.Ctr32U12
end

section
/-! # The three-block pass, offsets `0x1c60` to `0x1d88` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem cbz_val (a b : Nat) (h : a ≤ b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 (b - a) = 0#64) ↔ b = a := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro e; subst e; simp

theorem Ctx.n_lt (c : Ctx) : c.n < 2 ^ 63 := by
  have := c.hn; have := c.hx; omega

theorem sub_ofNat (a b c : Nat) (h : a = c + b) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  rw [h, BitVec.ofNat_add, BitVec.add_sub_cancel]

set_option maxHeartbeats 4000000 in
/-- Three blocks, then at most two more. -/
theorem pass3 (c : Ctx) (j : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (S : Core c j fr r v m) (hK : Keep c r)
    (hs : St c [24#5, 25#5, 26#5] v j 0) (hn : j + 3 ≤ c.n) (hn5 : c.n ≤ j + 5)
    (h2 : r 2#5 = BitVec.ofNat 64 (c.n - (j + 3))) (h8 : r 8#5 = W (c.cw (j + 2)))
    (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 7264) r (c.F + 112#64) ps m v)
      Goal := by
  have hP := c.hP
  have hm0 := S.mem
  have hCL : (P c.pl c.ex).CodeLoaded m := S.code
  have hnr := c.nr
  have C : LoopCode c [24#5, 25#5, 26#5] 7264 0xffffffffffffffc4#64 :=
    { p1 := ⟨fun _ hCL => f2016 hP hCL, fun _ hCL => f2020 hP hCL, ⟨fun _ hCL => f2024 hP hCL, fun _ hCL => f2028 hP hCL, ⟨fun _ hCL => f2032 hP hCL, fun _ hCL => f2036 hP hCL, trivial⟩⟩⟩
      ld2 := fun _ hCL => f2040 hP hCL
      sub := fun _ hCL => f2044 hP hCL
      p2 := ⟨fun _ hCL => f2048 hP hCL, fun _ hCL => f2052 hP hCL, ⟨fun _ hCL => f2056 hP hCL, fun _ hCL => f2060 hP hCL, ⟨fun _ hCL => f2064 hP hCL, fun _ hCL => f2068 hP hCL, trivial⟩⟩⟩
      ld3 := fun _ hCL => f2072 hP hCL
      br := fun _ hCL => f2076 hP hCL
      back := by decide
      nd := by decide
      n2 := by decide
      n3 := by decide }
  refine rounds_loop c C j j fr m hm0 hCL _ Goal 7328 rfl ((c.Nr - 6) / 2 - 1) 0 r ps v (by omega)
    hs S.v2 S.v3 S.r7 S.r6 fun r' ps' v' s' w2 w3 w7 kr kv => ?_
  obtain ⟨t, hN⟩ : ∃ t, c.Nr = t + 6 := ⟨c.Nr - 6, by omega⟩
  have et : c.Nr - 6 = t := by omega
  rw [et] at s' w2 w3 w7
  have h24 : v' 24#5 = wst c.K (c.cv (j + 0)) t := s' 0 (by decide)
  have h25 : v' 25#5 = wst c.K (c.cv (j + 1)) t := s' 1 (by decide)
  have h26 : v' 26#5 = wst c.K (c.cv (j + 2)) t := s' 2 (by decide)
  have h0 : v' 0#5 = c.iv := by rw [kv 0#5 (by decide) (by decide) (by decide), S.v0]
  have h1 : v' 1#5 = c.K (t + 6) := by
    rw [kv 1#5 (by decide) (by decide) (by decide), S.v1, hN]
  have r0 : r' 0#5 = c.X0 + BitVec.ofNat 64 (16 * (j + 0)) := by
    rw [kr 0#5 (by decide) (by decide), S.r0, Nat.add_zero]
  have r1 : r' 1#5 = c.X1 + BitVec.ofNat 64 (16 * (j + 0)) := by
    rw [kr 1#5 (by decide) (by decide), S.r1, Nat.add_zero]
  have r2 : r' 2#5 = BitVec.ofNat 64 (c.n - (j + 3)) := by rw [kr 2#5 (by decide) (by decide), h2]
  have r3 : r' 3#5 = c.X3 := by rw [kr 3#5 (by decide) (by decide), S.r3]
  have r5 : r' 5#5 = W (BitVec.ofNat 32 (c.Nr - 6)) := by
    rw [kr 5#5 (by decide) (by decide), S.r5]
  have r8 : r' 8#5 = W (c.cw (j + 2)) := by rw [kr 8#5 (by decide) (by decide), h8]
  have hm := hm0
  have hK' : Keep c r' := ⟨fun i a b => by
      rw [kr i (fun e => by subst e; simp at a) (fun e => by subst e; simp at a)]; exact hK.1 i a b,
    by rw [kr 30#5 (by decide) (by decide)]; exact hK.2⟩

  refine Reach.mk c.hrun (f2080 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2084 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2088 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2092 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ld3 (i := j + 0) (f2096 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2100 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2104 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2108 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := t + 2) (f2112 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2116 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2120 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2124 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2128 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2132 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2136 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2140 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := t + 3) (f2144 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2148 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2152 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2156 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2160 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2164 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2168 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2172 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2176 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2180 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := t + 4) (f2184 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2188 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2192 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2196 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2200 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2204 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2208 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2212 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2216 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := t + 5) (f2220 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2224 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2228 hP hCL) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2232 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2236 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2240 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2244 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2248 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2252 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2256 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2260 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2264 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2268 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2272 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2276 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2280 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2284 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := 0) (f2288 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact (BitVec.add_zero _).symm) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2292 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2296 hP hCL) ?_
  rw [ex_movw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f2300 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := 1) (f2304 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine st3 (i := j + 0) (f2308 hP hCL) hCL hm (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) fun m7556 hCL hm => ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  have hlt := c.n_lt
  refine Reach.mk c.hrun (f2312 hP hCL) ?_
  rw [ex_cbz 2#5 (by decide)]
  simp (disch := decide) only [upd_ne, upd_same, r2, cbz_val (j + 3) c.n hn (by omega)]
  by_cases hd : c.n = j + 3
  · rw [if_pos hd, show c.pl.base + BitVec.ofNat 64 (7556 + 4) + 288#64 =
      c.pl.base + BitVec.ofNat 64 7848 by rw [BitVec.add_assoc]; rfl]
    have e : j + 0 + 3 = c.n := by omega
    rw [e] at hm
    refine E _ _ _ _ _ ?_ hCL hm S.frame
    repeat' (refine Keep.upd ?_ _ (by decide) _)
    exact hK'
  · rw [if_neg hd, pc4]
    rw [show j + 0 + 3 = j + 3 by omega] at hm
    refine tail c (j + 3) fr _ _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL, hm, S.frame⟩ ?_ ?_
      (c.n - (j + 3)) (by omega) (by omega) ?_ Goal E
    case refine_12 =>
      intro q hq
      have : q = 0 ∨ q = 1 := by simp at hq; omega
      rcases this with h | h <;> subst h <;>
        simp (disch := decide) only [List.getElem_cons_zero, List.getElem_cons_succ, upd_ne,
          upd_same, h0, wst] <;> rfl
    case refine_11 =>
      repeat' (refine Keep.upd ?_ _ (by decide) _)
      exact hK'
    all_goals
      simp (disch := decide) only [upd_ne, upd_same, upd_upd, h0, h1, r2, r3, r5, hN, Nat.add_zero,
        Nat.add_assoc, Nat.reduceAdd]
    all_goals rfl

end AesGcmCtAes.Ctr32U12
end

section
/-! # The six-block pass, offsets `0x1a20` to `0x1c54` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

set_option maxHeartbeats 4000000 in
/-- Six blocks, then at most five more. -/
theorem pass6 (c : Ctx) (j : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (S : Core c j fr r v m) (hK : Keep c r)
    (hs : St c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5] v j 0) (hn : j + 6 ≤ c.n) (hn11 : c.n ≤ j + 11)
    (h2 : r 2#5 = BitVec.ofNat 64 (c.n - (j + 6))) (h8 : r 8#5 = W (c.cw (j + 5)))
    (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 6688) r (c.F + 112#64) ps m v)
      Goal := by
  have hP := c.hP
  have hm0 := S.mem
  have hCL : (P c.pl c.ex).CodeLoaded m := S.code
  have hnr := c.nr
  have C : LoopCode c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5] 6688 0xffffffffffffff94#64 :=
    { p1 := ⟨fun _ hCL => f1440 hP hCL, fun _ hCL => f1444 hP hCL, ⟨fun _ hCL => f1448 hP hCL, fun _ hCL => f1452 hP hCL, ⟨fun _ hCL => f1456 hP hCL, fun _ hCL => f1460 hP hCL, ⟨fun _ hCL => f1464 hP hCL, fun _ hCL => f1468 hP hCL, ⟨fun _ hCL => f1472 hP hCL, fun _ hCL => f1476 hP hCL, ⟨fun _ hCL => f1480 hP hCL, fun _ hCL => f1484 hP hCL, trivial⟩⟩⟩⟩⟩⟩
      ld2 := fun _ hCL => f1488 hP hCL
      sub := fun _ hCL => f1492 hP hCL
      p2 := ⟨fun _ hCL => f1496 hP hCL, fun _ hCL => f1500 hP hCL, ⟨fun _ hCL => f1504 hP hCL, fun _ hCL => f1508 hP hCL, ⟨fun _ hCL => f1512 hP hCL, fun _ hCL => f1516 hP hCL, ⟨fun _ hCL => f1520 hP hCL, fun _ hCL => f1524 hP hCL, ⟨fun _ hCL => f1528 hP hCL, fun _ hCL => f1532 hP hCL, ⟨fun _ hCL => f1536 hP hCL, fun _ hCL => f1540 hP hCL, trivial⟩⟩⟩⟩⟩⟩
      ld3 := fun _ hCL => f1544 hP hCL
      br := fun _ hCL => f1548 hP hCL
      back := by decide
      nd := by decide
      n2 := by decide
      n3 := by decide }
  refine rounds_loop c C j j fr m hm0 hCL _ Goal 6800 rfl ((c.Nr - 6) / 2 - 1) 0 r ps v (by omega)
    hs S.v2 S.v3 S.r7 S.r6 fun r' ps' v' s' w2 w3 w7 kr kv => ?_
  obtain ⟨t, hN⟩ : ∃ t, c.Nr = t + 6 := ⟨c.Nr - 6, by omega⟩
  have et : c.Nr - 6 = t := by omega
  rw [et] at s' w2 w3 w7
  have h24 : v' 24#5 = wst c.K (c.cv (j + 0)) t := s' 0 (by decide)
  have h25 : v' 25#5 = wst c.K (c.cv (j + 1)) t := s' 1 (by decide)
  have h26 : v' 26#5 = wst c.K (c.cv (j + 2)) t := s' 2 (by decide)
  have h27 : v' 27#5 = wst c.K (c.cv (j + 3)) t := s' 3 (by decide)
  have h28 : v' 28#5 = wst c.K (c.cv (j + 4)) t := s' 4 (by decide)
  have h29 : v' 29#5 = wst c.K (c.cv (j + 5)) t := s' 5 (by decide)
  have h0 : v' 0#5 = c.iv := by rw [kv 0#5 (by decide) (by decide) (by decide), S.v0]
  have h1 : v' 1#5 = c.K (t + 6) := by
    rw [kv 1#5 (by decide) (by decide) (by decide), S.v1, hN]
  have r0 : r' 0#5 = c.X0 + BitVec.ofNat 64 (16 * (j + 0)) := by
    rw [kr 0#5 (by decide) (by decide), S.r0, Nat.add_zero]
  have r1 : r' 1#5 = c.X1 + BitVec.ofNat 64 (16 * (j + 0)) := by
    rw [kr 1#5 (by decide) (by decide), S.r1, Nat.add_zero]
  have r2 : r' 2#5 = BitVec.ofNat 64 (c.n - (j + 6)) := by rw [kr 2#5 (by decide) (by decide), h2]
  have r3 : r' 3#5 = c.X3 := by rw [kr 3#5 (by decide) (by decide), S.r3]
  have r5 : r' 5#5 = W (BitVec.ofNat 32 (c.Nr - 6)) := by
    rw [kr 5#5 (by decide) (by decide), S.r5]
  have r8 : r' 8#5 = W (c.cw (j + 5)) := by rw [kr 8#5 (by decide) (by decide), h8]
  have hm := hm0
  have hK' : Keep c r' := ⟨fun i a b => by
      rw [kr i (fun e => by subst e; simp at a) (fun e => by subst e; simp at a)]; exact hK.1 i a b,
    by rw [kr 30#5 (by decide) (by decide)]; exact hK.2⟩

  refine Reach.mk c.hrun (f1552 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1556 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1560 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1564 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1568 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1572 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1576 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1580 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1584 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1588 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1592 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1596 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := t + 2) (f1600 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1604 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1608 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1612 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1616 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1620 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1624 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1628 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1632 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1636 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1640 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1644 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1648 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := t + 3) (f1652 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1656 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1660 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1664 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1668 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1672 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1676 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1680 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1684 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1688 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1692 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1696 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1700 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1704 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1708 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1712 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1716 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1720 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1724 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1728 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1732 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1736 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1740 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1744 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1748 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := t + 4) (f1752 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1756 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1760 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1764 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1768 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ld4 (i := j + 0) (f1772 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1776 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1780 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1784 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1788 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ld2 (i := j + 4) (f1792 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1796 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1800 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1804 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1808 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := t + 5) (f1812 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1816 hP hCL) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1820 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1824 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1828 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1832 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1836 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1840 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1844 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1848 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1852 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1856 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1860 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1864 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := 0) (f1868 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact (BitVec.add_zero _).symm) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1872 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1876 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1880 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1884 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1888 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1892 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1896 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1900 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1904 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1908 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1912 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1916 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine ldk (i := 1) (f1920 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1924 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1928 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1932 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1936 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1940 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1944 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1948 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1952 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine st4 (i := j + 0) (f1956 hP hCL) hCL hm (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) fun m7204 hCL hm => ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1960 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1964 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine st2 (i := j + 4) (f1968 hP hCL) hCL hm (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]) (by omega) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) fun m7216 hCL hm => ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1972 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  refine Reach.mk c.hrun (f1976 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, h24, h25, h26, h27, h28, h29, h0, h1, w2, w3, w7, r0, r1, r2, r3, r5, r8]
  have hlt := c.n_lt
  refine Reach.mk c.hrun (f1980 hP hCL) ?_
  rw [ex_cbz 2#5 (by decide)]
  simp (disch := decide) only [upd_ne, upd_same, r2, cbz_val (j + 6) c.n hn (by omega)]
  by_cases hd : c.n = j + 6
  · rw [if_pos hd, show c.pl.base + BitVec.ofNat 64 7228 + 620#64 =
      c.pl.base + BitVec.ofNat 64 7848 by rw [BitVec.add_assoc]; rfl]
    have e : j + 0 + 4 + 2 = c.n := by omega
    rw [e] at hm
    refine E _ _ _ _ _ ?_ hCL hm S.frame
    repeat' (refine Keep.upd ?_ _ (by decide) _)
    exact hK'
  rw [if_neg hd, pc4]
  rw [show j + 0 + 4 + 2 = j + 6 by omega] at hm
  refine Reach.mk c.hrun (f1984 hP hCL) ?_
  rw [ex_movw _ _ (by decide) (by decide), pc4]
  refine Reach.mk c.hrun (f1988 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4]
  refine Reach.mk c.hrun (f1992 hP hCL) ?_
  have e2 : BitVec.zeroExtend 64 2#12 = 2#64 := rfl
  simp (disch := decide) only [ex_bcond, upd_ne, upd_same, r2, e2]
  have cd : ∀ R, R ≤ 5 → ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 R) (~~~2#64) true).2 =
      decide (R ≤ 2) := by
    intro R hR; interval_cases R <;> decide
  rw [cd _ (by omega)]
  by_cases hd2 : c.n - (j + 6) ≤ 2
  · rw [decide_eq_true hd2, if_pos rfl, show c.pl.base + BitVec.ofNat 64 (7228 + 4 + 4 + 4) + 324#64 =
      c.pl.base + BitVec.ofNat 64 7564 by rw [BitVec.add_assoc]; rfl]
    refine tail c (j + 6) fr _ _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL, hm, S.frame⟩ ?_ ?_
      (c.n - (j + 6)) (by omega) (by omega) ?_ Goal E
    case refine_12 =>
      intro q hq
      have : q = 0 ∨ q = 1 := by simp at hq; omega
      rcases this with h | h <;> subst h <;>
        simp (disch := decide) only [List.getElem_cons_zero, List.getElem_cons_succ, upd_ne,
          upd_same, h0, wst] <;> rfl
    case refine_11 =>
      repeat' (refine Keep.upd ?_ _ (by decide) _)
      exact hK'
    all_goals
      simp (disch := decide) only [upd_ne, upd_same, upd_upd, h0, h1, r2, r3, r5, hN, L_W,
        Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    all_goals rfl
  rw [decide_eq_false hd2, if_neg (by decide), pc4]
  refine Reach.mk c.hrun (f1996 hP hCL) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4]
  refine Reach.mk c.hrun (f2000 hP hCL) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4]
  refine Reach.mk c.hrun (f2004 hP hCL) ?_
  rw [ex_b, show c.pl.base + BitVec.ofNat 64 (7228 + 4 + 4 + 4 + 4 + 4 + 4) + 12#64 =
      c.pl.base + BitVec.ofNat 64 7264 by rw [BitVec.add_assoc]; rfl]
  refine pass3 c (j + 6) fr _ _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL, hm, S.frame⟩ ?_ ?_
    (by omega) (by omega) ?_ ?_ Goal E
  case refine_12 =>
    intro q hq
    have : q = 0 ∨ q = 1 ∨ q = 2 := by simp at hq; omega
    rcases this with h | h | h <;> subst h <;>
      simp (disch := decide) only [List.getElem_cons_zero, List.getElem_cons_succ, upd_ne,
        upd_same, h0, wst] <;> rfl
  case refine_11 =>
    repeat' (refine Keep.upd ?_ _ (by decide) _)
    exact hK'
  case refine_13 =>
    simp (disch := decide) only [upd_ne, upd_same, r2]
    exact sub_ofNat _ 3 _ (by omega)
  case refine_14 =>
    simp (disch := decide) only [upd_ne, upd_same, r8, L_W, BitVec.reduceSetWidth, cw_add3,
      Nat.add_assoc, Nat.reduceAdd]
  all_goals
    simp (disch := decide) only [upd_ne, upd_same, upd_upd, h0, h1, r2, r3, r5, hN, L_W,
      Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
  all_goals rfl

end AesGcmCtAes.Ctr32U12
end

section
/-! # The twelve-block pass, offsets `0x1758` to `0x188c` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

set_option maxHeartbeats 4000000 in
theorem seg12b (c : Ctx) (j t : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hCL : (P c.pl c.ex).CodeLoaded m)
    (hm0 : c.Mem m j fr) (hN : c.Nr = t + 6) (hn : j + 12 ≤ c.n)
    (r0 : r 0#5 = c.X0 + BitVec.ofNat 64 (16 * (j + 0))) (r3 : r 3#5 = c.X3)
    (r7 : r 7#5 = c.X3 + BitVec.ofNat 64 (16 * (t + 4))) (r8 : r 8#5 = W (c.cw (j + 11)))
    (w2 : v 2#5 = c.K (t + 2)) (w3 : v 3#5 = c.K (t + 3))
    (vs24 : v 24#5 = wst c.K (c.cv (j + 0)) (t + 2))
    (vs25 : v 25#5 = wst c.K (c.cv (j + 1)) (t + 2))
    (vs26 : v 26#5 = wst c.K (c.cv (j + 2)) (t + 2))
    (vs27 : v 27#5 = wst c.K (c.cv (j + 3)) (t + 2))
    (vs28 : v 28#5 = wst c.K (c.cv (j + 4)) (t + 2))
    (vs29 : v 29#5 = wst c.K (c.cv (j + 5)) (t + 2))
    (vs30 : v 30#5 = wst c.K (c.cv (j + 6)) (t + 2))
    (vs31 : v 31#5 = wst c.K (c.cv (j + 7)) (t + 2))
    (vs8 : v 8#5 = wst c.K (c.cv (j + 8)) (t + 2))
    (vs9 : v 9#5 = wst c.K (c.cv (j + 9)) (t + 2))
    (vs10 : v 10#5 = wst c.K (c.cv (j + 10)) (t + 2))
    (vs11 : v 11#5 = wst c.K (c.cv (j + 11)) (t + 2))
    (sp : BitVec 64) (Goal : State → Prop)
    (cont : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128),
      r' 0#5 = c.X0 + BitVec.ofNat 64 (16 * (j + 12)) → r' 7#5 = c.X3 →
      r' 9#5 = W (bswap32 (c.cw (j + 12))) →
      r' 10#5 = W (bswap32 (c.cw (j + 13))) →
      r' 12#5 = W (bswap32 (c.cw (j + 14))) →
      r' 11#5 = W (bswap32 (c.cw (j + 15))) →
      r' 13#5 = W (bswap32 (c.cw (j + 16))) →
      r' 14#5 = W (bswap32 (c.cw (j + 17))) →
      r' 15#5 = W (bswap32 (c.cw (j + 18))) →
      r' 19#5 = W (bswap32 (c.cw (j + 19))) →
      r' 20#5 = W (bswap32 (c.cw (j + 20))) →
      r' 21#5 = W (bswap32 (c.cw (j + 21))) →
      r' 22#5 = W (bswap32 (c.cw (j + 22))) →
      r' 23#5 = W (bswap32 (c.cw (j + 23))) →
      (∀ i : BitVec 5, i.toNat ∈ [1, 2, 3, 4, 5, 6, 8, 24, 25, 26, 27, 28, 29, 30] → r' i = r i) →
      v' 2#5 = c.K (t + 4) → v' 3#5 = c.K (t + 5) →
      v' 24#5 = wst c.K (c.cv (j + 0)) (t + 4) →
      v' 25#5 = wst c.K (c.cv (j + 1)) (t + 4) →
      v' 26#5 = wst c.K (c.cv (j + 2)) (t + 4) →
      v' 27#5 = wst c.K (c.cv (j + 3)) (t + 4) →
      v' 28#5 = wst c.K (c.cv (j + 4)) (t + 4) →
      v' 29#5 = wst c.K (c.cv (j + 5)) (t + 4) →
      v' 30#5 = wst c.K (c.cv (j + 6)) (t + 4) →
      v' 31#5 = wst c.K (c.cv (j + 7)) (t + 4) →
      v' 8#5 = wst c.K (c.cv (j + 8)) (t + 4) →
      v' 9#5 = wst c.K (c.cv (j + 9)) (t + 4) →
      v' 10#5 = wst c.K (c.cv (j + 10)) (t + 4) →
      v' 11#5 = wst c.K (c.cv (j + 11)) (t + 4) →
      v' 4#5 = c.d m (j + 0) →
      v' 5#5 = c.d m (j + 1) →
      v' 6#5 = c.d m (j + 2) →
      v' 7#5 = c.d m (j + 3) →
      v' 16#5 = c.d m (j + 4) →
      v' 17#5 = c.d m (j + 5) →
      v' 18#5 = c.d m (j + 6) →
      v' 19#5 = c.d m (j + 7) →
      v' 20#5 = c.d m (j + 8) →
      v' 21#5 = c.d m (j + 9) →
      v' 22#5 = c.d m (j + 10) →
      v' 23#5 = c.d m (j + 11) →
      v' 0#5 = v 0#5 → v' 1#5 = v 1#5 →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 6288) r' sp ps m v') Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 5976) r sp ps m v) Goal := by
  have hP := c.hP
  have hnr := c.nr

  refine Reach.mk c.hrun (f728 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f732 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f736 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f740 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f744 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f748 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f752 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f756 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f760 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f764 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f768 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f772 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f776 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f780 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f784 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f788 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f792 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f796 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f800 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f804 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f808 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f812 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f816 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f820 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f824 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f828 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f832 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f836 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f840 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f844 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f848 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f852 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f856 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f860 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f864 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f868 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f872 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f876 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f880 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f884 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f888 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f892 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f896 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f900 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f904 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f908 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f912 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f916 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine ldk (i := t + 4) (f920 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f924 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f928 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f932 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f936 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f940 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f944 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f948 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f952 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine ld4 (i := j + 0) (f956 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]) (by omega) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f960 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f964 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f968 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f972 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f976 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f980 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f984 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f988 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine ld4 (i := j + 4) (f992 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]) (by omega) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f996 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f1000 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f1004 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f1008 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f1012 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f1016 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f1020 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f1024 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine ld4 (i := j + 8) (f1028 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]) (by omega) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine ldk (i := t + 5) (f1032 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine Reach.mk c.hrun (f1036 hP hCL) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, vs24, vs25, vs26, vs27, vs28, vs29, vs30, vs31, vs8, vs9, vs10, vs11, r0, r3, r7, r8, w2, w3]
  refine cont _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_15 =>
    intro i hi
    repeat (rw [upd_ne _ _ (by rintro rfl; revert hi; decide)])
  all_goals first
    | with_reducible rfl
    | (simp (disch := decide) only [upd_ne, upd_same, Nat.add_assoc, Nat.reduceAdd, r3])
end AesGcmCtAes.Ctr32U12
end

section
/-! # The twelve-block pass, offsets `0x1890` to `0x19d0` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

set_option maxHeartbeats 4000000 in
theorem seg12c (c : Ctx) (j t : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hCL : (P c.pl c.ex).CodeLoaded m)
    (hm0 : c.Mem m j fr) (hN : c.Nr = t + 6) (hn : j + 12 ≤ c.n)
    (r1 : r 1#5 = c.X1 + BitVec.ofNat 64 (16 * (j + 0))) (r3 : r 3#5 = c.X3)
    (r5 : r 5#5 = W (BitVec.ofNat 32 (c.Nr - 6))) (r7 : r 7#5 = c.X3)
    (r8 : r 8#5 = W (c.cw (j + 11))) (r2 : r 2#5 = BitVec.ofNat 64 (c.n - (j + 12)))
    (g9 : r 9#5 = W (bswap32 (c.cw (j + 12))))
    (g10 : r 10#5 = W (bswap32 (c.cw (j + 13))))
    (g12 : r 12#5 = W (bswap32 (c.cw (j + 14))))
    (g11 : r 11#5 = W (bswap32 (c.cw (j + 15))))
    (g13 : r 13#5 = W (bswap32 (c.cw (j + 16))))
    (g14 : r 14#5 = W (bswap32 (c.cw (j + 17))))
    (g15 : r 15#5 = W (bswap32 (c.cw (j + 18))))
    (g19 : r 19#5 = W (bswap32 (c.cw (j + 19))))
    (g20 : r 20#5 = W (bswap32 (c.cw (j + 20))))
    (g21 : r 21#5 = W (bswap32 (c.cw (j + 21))))
    (g22 : r 22#5 = W (bswap32 (c.cw (j + 22))))
    (g23 : r 23#5 = W (bswap32 (c.cw (j + 23))))
    (w0 : v 0#5 = c.iv) (w1 : v 1#5 = c.K (t + 6)) (w2 : v 2#5 = c.K (t + 4))
    (w3 : v 3#5 = c.K (t + 5))
    (vs24 : v 24#5 = wst c.K (c.cv (j + 0)) (t + 4))
    (vs25 : v 25#5 = wst c.K (c.cv (j + 1)) (t + 4))
    (vs26 : v 26#5 = wst c.K (c.cv (j + 2)) (t + 4))
    (vs27 : v 27#5 = wst c.K (c.cv (j + 3)) (t + 4))
    (vs28 : v 28#5 = wst c.K (c.cv (j + 4)) (t + 4))
    (vs29 : v 29#5 = wst c.K (c.cv (j + 5)) (t + 4))
    (vs30 : v 30#5 = wst c.K (c.cv (j + 6)) (t + 4))
    (vs31 : v 31#5 = wst c.K (c.cv (j + 7)) (t + 4))
    (vs8 : v 8#5 = wst c.K (c.cv (j + 8)) (t + 4))
    (vs9 : v 9#5 = wst c.K (c.cv (j + 9)) (t + 4))
    (vs10 : v 10#5 = wst c.K (c.cv (j + 10)) (t + 4))
    (vs11 : v 11#5 = wst c.K (c.cv (j + 11)) (t + 4))
    (d4 : v 4#5 = c.d m (j + 0))
    (d5 : v 5#5 = c.d m (j + 1))
    (d6 : v 6#5 = c.d m (j + 2))
    (d7 : v 7#5 = c.d m (j + 3))
    (d16 : v 16#5 = c.d m (j + 4))
    (d17 : v 17#5 = c.d m (j + 5))
    (d18 : v 18#5 = c.d m (j + 6))
    (d19 : v 19#5 = c.d m (j + 7))
    (d20 : v 20#5 = c.d m (j + 8))
    (d21 : v 21#5 = c.d m (j + 9))
    (d22 : v 22#5 = c.d m (j + 10))
    (d23 : v 23#5 = c.d m (j + 11))
    (sp : BitVec 64) (Goal : State → Prop)
    (cont : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (v' : BitVec 5 → BitVec 128) (m' : Memory),
      (P c.pl c.ex).CodeLoaded m' → c.Mem m' (j + 12) fr →
      r' 1#5 = c.X1 + BitVec.ofNat 64 (16 * (j + 12)) → r' 2#5 = r 2#5 - 12#64 →
      r' 6#5 = r 5#5 → r' 7#5 = c.X3 + BitVec.ofNat 64 32 → r' 8#5 = W (c.cw (j + 23)) →
      (∀ i : BitVec 5, i.toNat ∈ [0, 3, 5, 24, 25, 26, 27, 28, 29, 30] → r' i = r i) →
      v' 0#5 = c.iv → v' 1#5 = v 1#5 → v' 2#5 = c.K 0 → v' 3#5 = c.K 1 →
      v' 24#5 = c.cv (j + 12) →
      v' 25#5 = c.cv (j + 13) →
      v' 26#5 = c.cv (j + 14) →
      v' 27#5 = c.cv (j + 15) →
      v' 28#5 = c.cv (j + 16) →
      v' 29#5 = c.cv (j + 17) →
      v' 30#5 = c.cv (j + 18) →
      v' 31#5 = c.cv (j + 19) →
      v' 8#5 = c.cv (j + 20) →
      v' 9#5 = c.cv (j + 21) →
      v' 10#5 = c.cv (j + 22) →
      v' 11#5 = c.cv (j + 23) →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base +
        BitVec.ofNat 64 (if 12 ≤ c.n - (j + 12) then 5568 else 6612)) r' sp ps' m' v') Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 6288) r sp ps m v) Goal := by
  have hP := c.hP
  have hnr := c.nr
  have hm := hm0
  have hs : St c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] v j (t + 4) := fun q hq => by
    have : q < 12 := hq
    interval_cases q <;> assumption
  have hp : Pairs c 2#5 6288 [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] :=
    ⟨fun _ hCL => f1040 hP hCL, fun _ hCL => f1044 hP hCL, ⟨fun _ hCL => f1048 hP hCL, fun _ hCL => f1052 hP hCL, ⟨fun _ hCL => f1056 hP hCL, fun _ hCL => f1060 hP hCL, ⟨fun _ hCL => f1064 hP hCL, fun _ hCL => f1068 hP hCL, ⟨fun _ hCL => f1072 hP hCL, fun _ hCL => f1076 hP hCL, ⟨fun _ hCL => f1080 hP hCL, fun _ hCL => f1084 hP hCL, ⟨fun _ hCL => f1088 hP hCL, fun _ hCL => f1092 hP hCL, ⟨fun _ hCL => f1096 hP hCL, fun _ hCL => f1100 hP hCL, ⟨fun _ hCL => f1104 hP hCL, fun _ hCL => f1108 hP hCL, ⟨fun _ hCL => f1112 hP hCL, fun _ hCL => f1116 hP hCL, ⟨fun _ hCL => f1120 hP hCL, fun _ hCL => f1124 hP hCL, ⟨fun _ hCL => f1128 hP hCL, fun _ hCL => f1132 hP hCL, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  refine round_run (c := c) hp (by decide) (by decide) hCL hs w2 fun u us uk => ?_
  have u0 : u 0#5 = c.iv := by rw [uk 0#5 (by decide), w0]
  have u1 : u 1#5 = c.K (t + 6) := by rw [uk 1#5 (by decide), w1]
  have u2 : u 2#5 = c.K (t + 4) := by rw [uk 2#5 (by decide), w2]
  have u3 : u 3#5 = c.K (t + 5) := by rw [uk 3#5 (by decide), w3]
  have us24 : u 24#5 = wst c.K (c.cv (j + 0)) (t + 5) := us 0 (by decide)
  have us25 : u 25#5 = wst c.K (c.cv (j + 1)) (t + 5) := us 1 (by decide)
  have us26 : u 26#5 = wst c.K (c.cv (j + 2)) (t + 5) := us 2 (by decide)
  have us27 : u 27#5 = wst c.K (c.cv (j + 3)) (t + 5) := us 3 (by decide)
  have us28 : u 28#5 = wst c.K (c.cv (j + 4)) (t + 5) := us 4 (by decide)
  have us29 : u 29#5 = wst c.K (c.cv (j + 5)) (t + 5) := us 5 (by decide)
  have us30 : u 30#5 = wst c.K (c.cv (j + 6)) (t + 5) := us 6 (by decide)
  have us31 : u 31#5 = wst c.K (c.cv (j + 7)) (t + 5) := us 7 (by decide)
  have us8 : u 8#5 = wst c.K (c.cv (j + 8)) (t + 5) := us 8 (by decide)
  have us9 : u 9#5 = wst c.K (c.cv (j + 9)) (t + 5) := us 9 (by decide)
  have us10 : u 10#5 = wst c.K (c.cv (j + 10)) (t + 5) := us 10 (by decide)
  have us11 : u 11#5 = wst c.K (c.cv (j + 11)) (t + 5) := us 11 (by decide)
  have ud4 : u 4#5 = c.d m (j + 0) := by rw [uk 4#5 (by decide), d4]
  have ud5 : u 5#5 = c.d m (j + 1) := by rw [uk 5#5 (by decide), d5]
  have ud6 : u 6#5 = c.d m (j + 2) := by rw [uk 6#5 (by decide), d6]
  have ud7 : u 7#5 = c.d m (j + 3) := by rw [uk 7#5 (by decide), d7]
  have ud16 : u 16#5 = c.d m (j + 4) := by rw [uk 16#5 (by decide), d16]
  have ud17 : u 17#5 = c.d m (j + 5) := by rw [uk 17#5 (by decide), d17]
  have ud18 : u 18#5 = c.d m (j + 6) := by rw [uk 18#5 (by decide), d18]
  have ud19 : u 19#5 = c.d m (j + 7) := by rw [uk 19#5 (by decide), d19]
  have ud20 : u 20#5 = c.d m (j + 8) := by rw [uk 20#5 (by decide), d20]
  have ud21 : u 21#5 = c.d m (j + 9) := by rw [uk 21#5 (by decide), d21]
  have ud22 : u 22#5 = c.d m (j + 10) := by rw [uk 22#5 (by decide), d22]
  have ud23 : u 23#5 = c.d m (j + 11) := by rw [uk 23#5 (by decide), d23]
  show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 6384) _ _ _ _ _) _

  refine ldk (i := 0) (f1136 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact (BitVec.add_zero _).symm) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1140 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1144 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1148 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1152 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1156 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1160 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1164 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1168 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1172 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1176 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1180 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1184 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1188 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1192 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1196 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1200 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1204 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1208 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1212 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1216 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1220 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1224 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1228 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1232 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1236 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1240 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1244 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1248 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1252 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1256 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1260 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1264 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1268 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1272 hP hCL) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1276 hP hCL) ?_
  rw [ex_eor3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1280 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine ldk (i := 1) (f1284 hP hCL) hm0 (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]) (by omega) ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1288 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1292 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1296 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1300 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine st4 (i := j + 0) (f1304 hP hCL) hCL hm (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]) (by omega) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) fun m6552 hCL hm => ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1308 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1312 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1316 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1320 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine st4 (i := j + 4) (f1324 hP hCL) hCL hm (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]) (by omega) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) fun m6572 hCL hm => ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1328 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1332 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1336 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1340 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine st4 (i := j + 8) (f1344 hP hCL) hCL hm (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]) (by omega) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) (by simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]; exact c.ov_ok hm0 hN _ (by omega) (by omega)) fun m6592 hCL hm => ?_
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1348 hP hCL) ?_
  rw [ex_movw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, rnd_fold, wst_fold, Nat.add_assoc, Nat.reduceAdd, BitVec.reduceAdd, L_W, BitVec.reduceSetWidth, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, cw_add12, ins_cv, c.ov_fold, us24, us25, us26, us27, us28, us29, us30, us31, us8, us9, us10, us11, ud4, ud5, ud6, ud7, ud16, ud17, ud18, ud19, ud20, ud21, ud22, ud23, g9, g10, g12, g11, g13, g14, g15, g19, g20, g21, g22, g23, u0, u1, u2, u3, r1, r3, r5, r7, r8]
  refine Reach.mk c.hrun (f1352 hP hCL) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, r8, L_W, BitVec.reduceSetWidth, cw_add12,
    Nat.add_assoc, Nat.reduceAdd]
  refine Reach.mk c.hrun (f1356 hP hCL) ?_
  rw [ex_subs64 2#5 2#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk c.hrun (f1360 hP hCL) ?_
  have e12 : BitVec.zeroExtend 64 12#12 = 12#64 := rfl
  rw [ex_bcond, e12, r2]
  have hlt : c.n < 2 ^ 63 := by have := c.hn; have := c.hx; omega
  have cs : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 (c.n - (j + 12))) (~~~12#64) true).2 =
      decide (12 ≤ c.n - (j + 12)) := by
    simp only [ConditionHolds, c_eq]
    congr 1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    apply propext; omega
  have pe : (if ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 (c.n - (j + 12)))
        (~~~12#64) true).2 = true then c.pl.base + BitVec.ofNat 64 6608 + 18446744073709550576#64
      else c.pl.base + BitVec.ofNat 64 6608 + 4#64) =
      c.pl.base + BitVec.ofNat 64 (if 12 ≤ c.n - (j + 12) then 5568 else 6612) := by
    rw [cs]
    by_cases h : 12 ≤ c.n - (j + 12)
    · rw [decide_eq_true h, if_pos rfl, if_pos h, BitVec.add_assoc]; rfl
    · rw [decide_eq_false h, if_neg (by decide), if_neg h, BitVec.add_assoc]; rfl
  rw [pe]
  rw [show j + 0 + 4 + 4 + 4 = j + 12 by omega] at hm
  refine cont _ _ _ _ hCL hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 
  case refine_6 =>
    intro i hi
    repeat (rw [upd_ne _ _ (by rintro rfl; revert hi; decide)])
  all_goals
    simp (disch := decide) only [upd_ne, upd_same, upd_upd, u0, u1, r2, r5, r8, L_W, W, w1,
      Nat.add_assoc, Nat.reduceAdd]
  all_goals first | rfl | skip
end AesGcmCtAes.Ctr32U12
end

section
/-! # The twelve-block loop, offsets `0x15c0` to `0x19d4` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

/-- The callee-saved registers that the twelve-block loop does not use. -/
def Keep24 (c : Ctx) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, i.toNat ∈ [24, 25, 26, 27, 28, 30] → r i = c.s0.regs.regs i

set_option maxHeartbeats 4000000 in
/-- One pass of twelve blocks. -/
theorem body12 (c : Ctx) (j : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (S : Core c j fr r v m) (hk : Keep24 c r)
    (hs : St c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] v j 0) (hn : j + 12 ≤ c.n)
    (h2 : r 2#5 = BitVec.ofNat 64 (c.n - (j + 12))) (h8 : r 8#5 = W (c.cw (j + 11)))
    (sp : BitVec 64) (Goal : State → Prop)
    (cont : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (v' : BitVec 5 → BitVec 128) (m' : Memory),
      Core c (j + 12) fr r' v' m' → Keep24 c r' → St c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] v' (j + 12) 0 →
      r' 2#5 = BitVec.ofNat 64 (c.n - (j + 12)) - 12#64 → r' 8#5 = W (c.cw (j + 23)) →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base +
        BitVec.ofNat 64 (if 12 ≤ c.n - (j + 12) then 5568 else 6612)) r' sp ps' m' v') Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 5568) r sp ps m v) Goal := by
  have hP := c.hP
  have hm0 := S.mem
  have hCL : (P c.pl c.ex).CodeLoaded m := S.code
  have hnr := c.nr
  have C : LoopCode c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] 5568 0xffffffffffffff34#64 :=
    { p1 := ⟨fun _ hCL => f320 hP hCL, fun _ hCL => f324 hP hCL, ⟨fun _ hCL => f328 hP hCL, fun _ hCL => f332 hP hCL, ⟨fun _ hCL => f336 hP hCL, fun _ hCL => f340 hP hCL, ⟨fun _ hCL => f344 hP hCL, fun _ hCL => f348 hP hCL, ⟨fun _ hCL => f352 hP hCL, fun _ hCL => f356 hP hCL, ⟨fun _ hCL => f360 hP hCL, fun _ hCL => f364 hP hCL, ⟨fun _ hCL => f368 hP hCL, fun _ hCL => f372 hP hCL, ⟨fun _ hCL => f376 hP hCL, fun _ hCL => f380 hP hCL, ⟨fun _ hCL => f384 hP hCL, fun _ hCL => f388 hP hCL, ⟨fun _ hCL => f392 hP hCL, fun _ hCL => f396 hP hCL, ⟨fun _ hCL => f400 hP hCL, fun _ hCL => f404 hP hCL, ⟨fun _ hCL => f408 hP hCL, fun _ hCL => f412 hP hCL, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      ld2 := fun _ hCL => f416 hP hCL
      sub := fun _ hCL => f420 hP hCL
      p2 := ⟨fun _ hCL => f424 hP hCL, fun _ hCL => f428 hP hCL, ⟨fun _ hCL => f432 hP hCL, fun _ hCL => f436 hP hCL, ⟨fun _ hCL => f440 hP hCL, fun _ hCL => f444 hP hCL, ⟨fun _ hCL => f448 hP hCL, fun _ hCL => f452 hP hCL, ⟨fun _ hCL => f456 hP hCL, fun _ hCL => f460 hP hCL, ⟨fun _ hCL => f464 hP hCL, fun _ hCL => f468 hP hCL, ⟨fun _ hCL => f472 hP hCL, fun _ hCL => f476 hP hCL, ⟨fun _ hCL => f480 hP hCL, fun _ hCL => f484 hP hCL, ⟨fun _ hCL => f488 hP hCL, fun _ hCL => f492 hP hCL, ⟨fun _ hCL => f496 hP hCL, fun _ hCL => f500 hP hCL, ⟨fun _ hCL => f504 hP hCL, fun _ hCL => f508 hP hCL, ⟨fun _ hCL => f512 hP hCL, fun _ hCL => f516 hP hCL, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      ld3 := fun _ hCL => f520 hP hCL
      br := fun _ hCL => f524 hP hCL
      back := by decide
      nd := by decide
      n2 := by decide
      n3 := by decide }
  refine rounds_loop c C j j fr m hm0 hCL _ Goal 5776 rfl ((c.Nr - 6) / 2 - 1) 0 r ps v (by omega)
    hs S.v2 S.v3 S.r7 S.r6 fun r1 ps1 v1 s1 w2 w3 w7 kr kv => ?_
  obtain ⟨t, hN⟩ : ∃ t, c.Nr = t + 6 := ⟨c.Nr - 6, by omega⟩
  have et : c.Nr - 6 = t := by omega
  rw [et] at s1 w2 w3 w7
  have hp2 : Pairs c 2#5 5776 [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] :=
    ⟨fun _ hCL => f528 hP hCL, fun _ hCL => f532 hP hCL, ⟨fun _ hCL => f536 hP hCL, fun _ hCL => f540 hP hCL, ⟨fun _ hCL => f544 hP hCL, fun _ hCL => f548 hP hCL, ⟨fun _ hCL => f552 hP hCL, fun _ hCL => f556 hP hCL, ⟨fun _ hCL => f560 hP hCL, fun _ hCL => f564 hP hCL, ⟨fun _ hCL => f568 hP hCL, fun _ hCL => f572 hP hCL, ⟨fun _ hCL => f576 hP hCL, fun _ hCL => f580 hP hCL, ⟨fun _ hCL => f584 hP hCL, fun _ hCL => f588 hP hCL, ⟨fun _ hCL => f592 hP hCL, fun _ hCL => f596 hP hCL, ⟨fun _ hCL => f600 hP hCL, fun _ hCL => f604 hP hCL, ⟨fun _ hCL => f608 hP hCL, fun _ hCL => f612 hP hCL, ⟨fun _ hCL => f616 hP hCL, fun _ hCL => f620 hP hCL, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  refine round_run (c := c) hp2 (by decide) (by decide) hCL s1 w2 fun v2 s2 k2 => ?_
  show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 5872) _ _ _ _ _) _
  refine ldk (i := t + 2) (f624 hP hCL) hm0 w7 (by omega) ?_
  have s2' : St c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] (upd v2 2#5 (c.K (t + 2))) j (t + 1) := by
    intro q hq
    have n2 : 2#5 ∉ [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] := by decide
    have : ([24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5])[q] ≠ 2#5 := fun e => n2 (e ▸ List.getElem_mem hq)
    rw [upd_ne _ _ this]; exact s2 q hq
  have k3 : upd v2 2#5 (c.K (t + 2)) 3#5 = c.K (t + 1) := by
    rw [upd_ne _ _ (by decide), k2 3#5 (by decide), w3]
  have hp3 : Pairs c 3#5 5876 [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] :=
    ⟨fun _ hCL => f628 hP hCL, fun _ hCL => f632 hP hCL, ⟨fun _ hCL => f636 hP hCL, fun _ hCL => f640 hP hCL, ⟨fun _ hCL => f644 hP hCL, fun _ hCL => f648 hP hCL, ⟨fun _ hCL => f652 hP hCL, fun _ hCL => f656 hP hCL, ⟨fun _ hCL => f660 hP hCL, fun _ hCL => f664 hP hCL, ⟨fun _ hCL => f668 hP hCL, fun _ hCL => f672 hP hCL, ⟨fun _ hCL => f676 hP hCL, fun _ hCL => f680 hP hCL, ⟨fun _ hCL => f684 hP hCL, fun _ hCL => f688 hP hCL, ⟨fun _ hCL => f692 hP hCL, fun _ hCL => f696 hP hCL, ⟨fun _ hCL => f700 hP hCL, fun _ hCL => f704 hP hCL, ⟨fun _ hCL => f708 hP hCL, fun _ hCL => f712 hP hCL, ⟨fun _ hCL => f716 hP hCL, fun _ hCL => f720 hP hCL, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  refine round_run (c := c) hp3 (by decide) (by decide) hCL s2' k3 fun v3 s3 k3' => ?_
  show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 5972) _ _ _ _ _) _
  refine ldk (i := t + 3) (f724 hP hCL) hm0 (upd_same _ _ _) (by omega) ?_
  have u2 : upd v3 3#5 (c.K (t + 3)) 2#5 = c.K (t + 2) := by
    rw [upd_ne _ _ (by decide), k3' 2#5 (by decide), upd_same]
  have u3 : upd v3 3#5 (c.K (t + 3)) 3#5 = c.K (t + 3) := upd_same _ _ _
  have u0 : upd v3 3#5 (c.K (t + 3)) 0#5 = c.iv := by
    rw [upd_ne _ _ (by decide), k3' 0#5 (by decide), upd_ne _ _ (by decide), k2 0#5 (by decide),
      kv 0#5 (by decide) (by decide) (by decide), S.v0]
  have u1 : upd v3 3#5 (c.K (t + 3)) 1#5 = c.K (t + 6) := by
    rw [upd_ne _ _ (by decide), k3' 1#5 (by decide), upd_ne _ _ (by decide), k2 1#5 (by decide),
      kv 1#5 (by decide) (by decide) (by decide), S.v1, hN]
  have us : ∀ (q : Nat) (h : q < 12), upd v3 3#5 (c.K (t + 3)) (([24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5])[q]'h) =
      wst c.K (c.cv (j + q)) (t + 2) := by
    intro q hq
    have n3 : 3#5 ∉ [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] := by decide
    have : ([24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5])[q]'hq ≠ 3#5 := fun e => n3 (e ▸ List.getElem_mem (l := [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5]) hq)
    rw [upd_ne _ _ this]; exact s3 q hq
  generalize upd v3 3#5 (c.K (t + 3)) = va at u0 u1 u2 u3 us ⊢
  have ra : ∀ i : BitVec 5, i ≠ 6#5 → i ≠ 7#5 →
      upd (upd r1 7#5 (c.X3 + BitVec.ofNat 64 (16 * (t + 2 + 1)))) 7#5
        (c.X3 + BitVec.ofNat 64 (16 * (t + 3 + 1))) i = r i := by
    intro i a b
    rw [upd_ne _ _ b, upd_ne _ _ b, kr i a b]
  have a7 : upd (upd r1 7#5 (c.X3 + BitVec.ofNat 64 (16 * (t + 2 + 1)))) 7#5
        (c.X3 + BitVec.ofNat 64 (16 * (t + 3 + 1))) 7#5 = c.X3 + BitVec.ofNat 64 (16 * (t + 4)) := by
    rw [upd_same]
  generalize upd (upd r1 7#5 (c.X3 + BitVec.ofNat 64 (16 * (t + 2 + 1)))) 7#5
        (c.X3 + BitVec.ofNat 64 (16 * (t + 3 + 1))) = ra' at ra a7 ⊢
  show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 5976) _ _ _ _ _) _
  refine seg12b c j t fr ra' ps1 m va hCL hm0 hN hn
    (by rw [ra _ (by decide) (by decide), S.r0, Nat.add_zero])
    (by rw [ra _ (by decide) (by decide), S.r3]) a7
    (by rw [ra _ (by decide) (by decide), h8]) u2 u3
    (us 0 (by decide)) (us 1 (by decide)) (us 2 (by decide)) (us 3 (by decide)) (us 4 (by decide)) (us 5 (by decide)) (us 6 (by decide)) (us 7 (by decide)) (us 8 (by decide)) (us 9 (by decide)) (us 10 (by decide)) (us 11 (by decide))
    sp Goal fun rb vb b0 b7 g9 g10 g12 g11 g13 g14 g15 g19 g20 g21 g22 g23 bk b2 b3 s24 s25 s26 s27 s28 s29 s30 s31 s8 s9 s10 s11 d4 d5 d6 d7 d16 d17 d18 d19 d20 d21 d22 d23 bv0 bv1 => ?_
  have rb' : ∀ i : BitVec 5, i.toNat ∈ [1, 2, 3, 5, 8, 24, 25, 26, 27, 28, 29, 30] →
      rb i = r i := by
    intro i hi
    rw [bk i (by revert hi; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
      ra i (by rintro rfl; revert hi; decide) (by rintro rfl; revert hi; decide)]
  refine seg12c c j t fr rb ps1 m vb hCL hm0 hN hn
    (by rw [rb' _ (by decide), S.r1, Nat.add_zero]) (by rw [rb' _ (by decide), S.r3])
    (by rw [rb' _ (by decide), S.r5]) b7 (by rw [rb' _ (by decide), h8])
    (by rw [rb' _ (by decide), h2])
    g9 g10 g12 g11 g13 g14 g15 g19 g20 g21 g22 g23
    (by rw [bv0, u0]) (by rw [bv1, u1]) b2 b3 s24 s25 s26 s27 s28 s29 s30 s31 s8 s9 s10 s11 d4 d5 d6 d7 d16 d17 d18 d19 d20 d21 d22 d23
    sp Goal fun rc pc vc mc hCLc hmc c1 c2 c6 c7 c8 ck e0 e1 e2 e3 o24 o25 o26 o27 o28 o29 o30 o31 o8 o9 o10 o11 => ?_
  have rc' : ∀ i : BitVec 5, i.toNat ∈ [3, 5, 24, 25, 26, 27, 28, 30] → rc i = r i := by
    intro i hi
    rw [ck i (by revert hi; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
      rb' i (by revert hi; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
  refine cont rc pc vc mc ⟨by rw [rc' _ (by decide), S.r3], by rw [rc' _ (by decide), S.r5],
    by rw [c6, rb' _ (by decide), S.r5], c7, ?_, c1, e0, by rw [e1, bv1, u1, hN], e2, e3, hCLc, hmc,
    S.frame⟩ (fun i hi => ?_) (fun q hq => ?_) (by rw [c2, rb' _ (by decide), h2]) c8
  · rw [ck _ (by decide), b0]
  · rw [rc' i (by revert hi; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
    exact hk i hi
  · have : q < 12 := hq
    interval_cases q <;> assumption
end AesGcmCtAes.Ctr32U12
end

section
/-! # The prologue, the dispatch after the twelve-block loop, and the epilogue -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem ls_cmp (a k : Nat) (ha : a < 2 ^ 64) (hk : k < 2 ^ 64) :
    ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 k)) true).2 =
      decide (a ≤ k) := by
  have e1 : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have e2 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have e3 : (BitVec.ofNat 64 a = BitVec.ofNat 64 k) ↔ a = k :=
    ⟨fun h => by have := congrArg BitVec.toNat h; rwa [e1, e2] at this, fun h => by rw [h]⟩
  simp only [ConditionHolds, c_eq, res_eq, e1, e2, e3]
  by_cases h1 : k ≤ a <;> by_cases h2 : a = k <;> simp [h1, h2] <;> omega

theorem lo_cmp (a k : Nat) (ha : a < 2 ^ 64) (hk : k < 2 ^ 64) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 k)) true).2 =
      decide (a < k) := by
  have e1 : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have e2 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  simp only [ConditionHolds, c_eq, e1, e2]
  by_cases h1 : k ≤ a <;> simp [h1] <;> omega

theorem br_to (b : BitVec 64) (k t : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 k + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 k + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

/-- The six registers the twelve-block path pushes, in the frame. -/
def XSaved (c : Ctx) (fr : List (BitVec 8)) : Prop :=
  Has fr 96 (c.s0.regs.regs 19#5) ∧ Has fr 104 (c.s0.regs.regs 20#5) ∧
  Has fr 80 (c.s0.regs.regs 21#5) ∧ Has fr 88 (c.s0.regs.regs 22#5) ∧
  Has fr 64 (c.s0.regs.regs 23#5) ∧ Has fr 72 (c.s0.regs.regs 24#5)

set_option maxHeartbeats 4000000 in
/-- Offset `0x19d4`: pop the registers and finish with the shorter passes. -/
theorem post12 (c : Ctx) (j : Nat) (fr : List (BitVec 8)) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (S : Core c j fr r v m) (hk : Keep24 c r)
    (hx : XSaved c fr) (hal : (c.F &&& 0b1111#64) = 0#64)
    (hs : St c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5] v j 0) (hj : j ≤ c.n) (hR : c.n < j + 12)
    (h2 : r 2#5 = BitVec.ofNat 64 (c.n - j) - 12#64) (h8 : r 8#5 = W (c.cw (j + 11)))
    (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 6612) r c.F ps m v) Goal := by
  have hP := c.hP
  have hm0 := S.mem
  have hCL : (P c.pl c.ex).CodeLoaded m := S.code
  have hlt := c.n_lt
  have fl := S.frame.1
  obtain ⟨x19, x20, x21, x22, x23, x24⟩ := hx
  have sp1 : ∀ k : Nat, k % 16 = 0 → (c.F + BitVec.ofNat 64 k &&& 0b1111#64) = 0#64 := by
    intro k hk
    rw [al16_iff] at hal ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ad : ∀ a b : Nat, c.F + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      c.F + BitVec.ofNat 64 (a + b) := fun a b => add_add_ofNat _ _ _
  have F0 : c.F = c.F + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have rdm : Readable m c.F fr := by
    obtain ⟨buf, _, _, _, hs⟩ := hm0
    exact readable_of_rw (F := (c.X1 ↦ₛ buf) ∗ c.G) (Satisfies.of_eq hs (by ac_rfl))
  have cr : ∀ off, off + 8 ≤ 192 → m.canRead (c.F + BitVec.ofNat 64 off) 8 = true :=
    fun off h => canRead_slice rdm off 8 (by omega)
  have c0 : m.canRead c.F 8 = true := by rw [F0]; exact cr 0 (by omega)
  have c8 : m.canRead (c.F + 8#64) 8 = true := cr 8 (by omega)
  refine Reach.mk c.hrun (f1364 hP hCL) ?_
  rw [ex_ldpd_post_sp _ _ _ hal c0 c8, pc4,
    show c.F + 32#64 = c.F + BitVec.ofNat 64 32 from rfl]
  refine Reach.mk c.hrun (f1368 hP hCL) ?_
  rw [ex_ldpd_post_sp _ _ _ (sp1 32 (by decide)) (cr 32 (by omega))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ad]; exact cr 40 (by omega)), pc4,
    show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ad]
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have r23 := (fread S.mem 64 _ (by omega) x23).2
  have r24 := (fread S.mem 72 _ (by omega) x24).2
  have r21 := (fread S.mem 80 _ (by omega) x21).2
  have r22 := (fread S.mem 88 _ (by omega) x22).2
  have r19 := (fread S.mem 96 _ (by omega) x19).2
  have r20 := (fread S.mem 104 _ (by omega) x20).2
  have p1 : c.F + BitVec.ofNat 64 64 + 8#64 = c.F + BitVec.ofNat 64 72 := by rw [e8, ad]
  have p2 : c.F + BitVec.ofNat 64 80 + 8#64 = c.F + BitVec.ofNat 64 88 := by rw [e8, ad]
  have p3 : c.F + BitVec.ofNat 64 96 + 8#64 = c.F + BitVec.ofNat 64 104 := by rw [e8, ad]
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  refine Reach.mk c.hrun (f1372 hP hCL) ?_
  rw [show 32 + 32 = 64 from rfl, ex_ldp64_post_sp _ _ (by decide) (by decide) _
    (sp1 64 (by decide)) (cr 64 (by omega)) (by rw [p1]; exact cr 72 (by omega)), pc4, p1, r23, r24,
    e16, ad, show 64 + 16 = 80 from rfl]
  refine Reach.mk c.hrun (f1376 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _
    (sp1 80 (by decide)) (cr 80 (by omega)) (by rw [p2]; exact cr 88 (by omega)), pc4, p2, r21, r22,
    e16, ad, show 80 + 16 = 96 from rfl]
  refine Reach.mk c.hrun (f1380 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _
    (sp1 96 (by decide)) (cr 96 (by omega)) (by rw [p3]; exact cr 104 (by omega)), pc4, p3, r19, r20,
    e16, ad, show c.F + BitVec.ofNat 64 (96 + 16) = c.F + 112#64 from rfl]
  refine Reach.mk c.hrun (f1384 hP hCL) ?_
  rw [ex_add_imm 2#5 2#5 (by decide) (by decide), pc4]
  have n2 : ∀ (x : BitVec 64), x = BitVec.ofNat 64 (c.n - j) - 12#64 →
      x + BitVec.zeroExtend 64 12#12 = BitVec.ofNat 64 (c.n - j) := by
    intro x hx
    rw [hx, show BitVec.zeroExtend 64 12#12 = 12#64 from rfl, BitVec.sub_add_cancel]
  rw [n2 _ (by simp (disch := decide) only [upd_ne]; exact h2)]
  generalize hr1 : upd (upd (upd (upd (upd (upd (upd r 23#5 _) 24#5 _) 21#5 _) 22#5 _) 19#5 _)
    20#5 _) 2#5 _ = r1
  have hK : Keep c r1 := by
    refine ⟨fun i a b => ?_, ?_⟩
    · have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨
          i.toNat ∈ [24, 25, 26, 27, 28, 30] := by
        have e : ∀ k : BitVec 5, i.toNat = k.toNat → i = k := fun k h => BitVec.eq_of_toNat_eq h
        by_cases h : 25 ≤ i.toNat
        · right; right; right; right; right; right
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        · have : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
              i.toNat = 24 := by omega
          rcases this with h | h | h | h | h | h
          · exact Or.inl (e 19#5 h)
          · exact Or.inr (Or.inl (e 20#5 h))
          · exact Or.inr (Or.inr (Or.inl (e 21#5 h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (e 22#5 h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 23#5 h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 24#5 h))))))
      rw [← hr1]
      rcases this with h | h | h | h | h | h | h
      iterate 6 (subst h; simp (disch := decide) only [upd_ne, upd_same])
      have ne : ∀ k : BitVec 5, k.toNat ∈ [2, 19, 20, 21, 22, 23] → i ≠ k := by
        intro k hk e; subst e; revert hk h
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      simp only [upd_ne _ _ (ne 2#5 (by decide)), upd_ne _ _ (ne 19#5 (by decide)),
        upd_ne _ _ (ne 20#5 (by decide)), upd_ne _ _ (ne 21#5 (by decide)),
        upd_ne _ _ (ne 22#5 (by decide)), upd_ne _ _ (ne 23#5 (by decide))]
      by_cases h24 : i = 24#5
      · subst h24; rw [upd_same]
      · rw [upd_ne _ _ h24, upd_ne _ _ (ne 23#5 (by decide))]; exact hk i h
    · rw [← hr1]; simp (disch := decide) only [upd_ne]; exact hk _ (by decide)
  have o : ∀ i : BitVec 5, i.toNat ∈ [0, 1, 3, 5, 6, 7, 8] → r1 i = r i := by
    intro i hi
    rw [← hr1]
    repeat (rw [upd_ne _ _ (by rintro rfl; revert hi; decide)])
  have q2 : r1 2#5 = BitVec.ofNat 64 (c.n - j) := by rw [← hr1, upd_same]
  clear hr1
  generalize hv1 : upd (upd (upd (upd v 10#5 _) 11#5 _) 8#5 _) 9#5 _ = v1
  have ov : ∀ i : BitVec 5, i.toNat ∈ [0, 1, 2, 3, 24, 25, 26, 27, 28, 29] → v1 i = v i := by
    intro i hi
    rw [← hv1]
    repeat (rw [upd_ne _ _ (by rintro rfl; revert hi; decide)])
  clear hv1
  have s1 : St c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5] v1 j 0 := by
    intro q hq
    have : q < 6 := hq
    interval_cases q
    · exact (ov 24#5 (by decide)).trans (hs 0 (by decide))
    · exact (ov 25#5 (by decide)).trans (hs 1 (by decide))
    · exact (ov 26#5 (by decide)).trans (hs 2 (by decide))
    · exact (ov 27#5 (by decide)).trans (hs 3 (by decide))
    · exact (ov 28#5 (by decide)).trans (hs 4 (by decide))
    · exact (ov 29#5 (by decide)).trans (hs 5 (by decide))
  have q8 : r1 8#5 = W (c.cw (j + 11)) := by rw [o _ (by decide), h8]
  have core : ∀ (j' : Nat), j' = j → ∀ (r2 : BitVec 5 → BitVec 64),
      (∀ i : BitVec 5, i.toNat ∈ [0, 1, 3, 5, 6, 7] → r2 i = r1 i) →
      Core c j' fr r2 v1 m := by
    intro j' e r2 h
    subst e
    exact ⟨by rw [h _ (by decide), o _ (by decide), S.r3], by rw [h _ (by decide), o _ (by decide), S.r5],
      by rw [h _ (by decide), o _ (by decide), S.r6], by rw [h _ (by decide), o _ (by decide), S.r7],
      by rw [h _ (by decide), o _ (by decide), S.r0], by rw [h _ (by decide), o _ (by decide), S.r1],
      by rw [ov _ (by decide), S.v0], by rw [ov _ (by decide), S.v1], by rw [ov _ (by decide), S.v2],
      by rw [ov _ (by decide), S.v3], S.code, S.mem, S.frame⟩
  refine Reach.mk c.hrun (f1388 hP hCL) ?_
  rw [ex_cbz 2#5 (by decide), q2]
  have z : (BitVec.ofNat 64 (c.n - j) = 0#64) ↔ c.n = j := cbz_val j c.n hj (by omega)
  simp only [z]
  by_cases hd : c.n = j
  · rw [if_pos hd, br_to _ _ 7848 _ (by decide)]
    have hm := S.mem
    rw [← hd] at hm
    exact E _ _ _ _ _ hK hCL hm S.frame
  rw [if_neg hd, pc4]
  refine Reach.mk c.hrun (f1392 hP hCL) ?_
  rw [ex_subw 8#5 8#5 (by decide) (by decide), pc4, q8, L_W,
    show BitVec.setWidth 32 12#12 = 12#32 from rfl,
    show c.cw (j + 11) - 12#32 = c.cw (j + 11 - 12 + 0) - 0#32 + (c.cw (j + 11) - 12#32 - c.cw (j + 11 - 12 + 0)) by
      rw [BitVec.sub_zero, BitVec.add_comm, BitVec.sub_add_cancel]]
  generalize hw : c.cw (j + 11 - 12 + 0) - 0#32 + (c.cw (j + 11) - 12#32 - c.cw (j + 11 - 12 + 0)) = w8
  have hw' : w8 = c.cw (j + 11) - 12#32 := by
    rw [← hw, BitVec.sub_zero, BitVec.add_comm, BitVec.sub_add_cancel]
  clear hw
  have w3 : ∀ k : Nat, k = 3 → w8 + 3#32 = c.cw (j + 2) := by
    intro _ _
    have : c.cw (j + 11) = c.cw (j + 2) + 9#32 := (cw_add c (j + 2) 9).symm
    rw [hw', this, show (9#32 : BitVec 32) = 12#32 - 3#32 from rfl]
    generalize c.cw (j + 2) = a
    rw [show a + (12#32 - 3#32) - 12#32 + 3#32 = a by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := a.isLt; omega]
  refine Reach.mk c.hrun (f1396 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4, show BitVec.zeroExtend 64 2#12 = BitVec.ofNat 64 2 from rfl,
    upd_ne _ _ (show (2#5 : BitVec 5) ≠ 8#5 by decide), q2]
  refine Reach.mk c.hrun (f1400 hP hCL) ?_
  rw [ex_bcond, ls_cmp _ _ (by omega) (by decide)]
  by_cases h2' : c.n - j ≤ 2
  · rw [decide_eq_true h2', if_pos rfl, br_to _ _ 7564 _ (by decide)]
    refine tail c j fr _ _ m v1 (core j rfl _ (fun i hi => by
        rw [upd_ne _ _ (by rintro rfl; revert hi; decide)])) (hK.upd _ (by decide) _)
      (fun q hq => ?_) (c.n - j) (by omega) (by omega)
      (by rw [upd_ne _ _ (show (2#5 : BitVec 5) ≠ 8#5 by decide), q2]) Goal E
    have : q < 2 := hq
    interval_cases q
    · exact s1 0 (by decide)
    · exact s1 1 (by decide)
  rw [decide_eq_false h2', if_neg (by decide), pc4]
  refine Reach.mk c.hrun (f1404 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4, show BitVec.zeroExtend 64 6#12 = BitVec.ofNat 64 6 from rfl,
    upd_ne _ _ (show (2#5 : BitVec 5) ≠ 8#5 by decide), q2]
  refine Reach.mk c.hrun (f1408 hP hCL) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4,
    upd_ne _ _ (show (2#5 : BitVec 5) ≠ 8#5 by decide), q2,
    show BitVec.zeroExtend 64 3#12 = BitVec.ofNat 64 3 from rfl,
    sub_ofNat (c.n - j) 3 (c.n - (j + 3)) (by omega)]
  refine Reach.mk c.hrun (f1412 hP hCL) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4,
    upd_ne _ _ (show (8#5 : BitVec 5) ≠ 2#5 by decide), upd_same, L_W,
    show BitVec.setWidth 32 3#12 = 3#32 from rfl, w3 3 rfl]
  refine Reach.mk c.hrun (f1416 hP hCL) ?_
  rw [ex_bcond, lo_cmp _ _ (by omega) (by decide)]
  by_cases h6 : c.n - j < 6
  · rw [decide_eq_true h6, if_pos rfl, br_to _ _ 7264 _ (by decide)]
    refine pass3 c j fr _ _ m v1 (core j rfl _ (fun i hi => by
        repeat (rw [upd_ne _ _ (by rintro rfl; revert hi; decide)])))
      (((hK.upd _ (by decide) _).upd _ (by decide) _).upd _ (by decide) _)
      (fun q hq => ?_) (by omega) (by omega)
      (by simp (disch := decide) only [upd_ne, upd_same])
      (by simp (disch := decide) only [upd_same]) Goal E
    have : q < 3 := hq
    interval_cases q
    · exact s1 0 (by decide)
    · exact s1 1 (by decide)
    · exact s1 2 (by decide)
  rw [decide_eq_false h6, if_neg (by decide), pc4]
  refine Reach.mk c.hrun (f1420 hP hCL) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4,
    upd_ne _ _ (show (2#5 : BitVec 5) ≠ 8#5 by decide), upd_same,
    show BitVec.zeroExtend 64 3#12 = BitVec.ofNat 64 3 from rfl,
    sub_ofNat (c.n - (j + 3)) 3 (c.n - (j + 6)) (by omega)]
  refine Reach.mk c.hrun (f1424 hP hCL) ?_
  rw [ex_addw 8#5 8#5 (by decide) (by decide), pc4,
    upd_ne _ _ (show (8#5 : BitVec 5) ≠ 2#5 by decide), upd_same, L_W,
    show BitVec.setWidth 32 3#12 = 3#32 from rfl, cw_add3, show j + 2 + 3 = j + 5 by omega]
  refine Reach.mk c.hrun (f1428 hP hCL) ?_
  rw [ex_bcond, lo_cmp _ _ (by omega) (by decide), decide_eq_false h6, if_neg (by decide), pc4]
  refine Reach.mk c.hrun (f1432 hP hCL) ?_
  rw [ex_nop, pc4]
  refine Reach.mk c.hrun (f1436 hP hCL) ?_
  rw [ex_nop, pc4]
  refine pass6 c j fr _ _ m v1 (core j rfl _ (fun i hi => by
      repeat (rw [upd_ne _ _ (by rintro rfl; revert hi; decide)])))
    (((((hK.upd _ (by decide) _).upd _ (by decide) _).upd _ (by decide) _).upd _ (by decide) _).upd
      _ (by decide) _)
    s1 (by omega) (by omega)
    (by simp (disch := decide) only [upd_ne, upd_same])
    (by simp (disch := decide) only [upd_same]) Goal E

/-- The twelve-block loop and what follows it. -/
theorem loop12 (c : Ctx) (fr : List (BitVec 8)) (hx : XSaved c fr)
    (hal : (c.F &&& 0b1111#64) = 0#64) (Goal : State → Prop) (E : AtExit c Goal) (d : Nat) :
    ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), c.n - j = d → j + 12 ≤ c.n → Core c j fr r v m → Keep24 c r →
      St c [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5, 8#5, 9#5, 10#5, 11#5] v j 0 →
      r 2#5 = BitVec.ofNat 64 (c.n - (j + 12)) → r 8#5 = W (c.cw (j + 11)) →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 5568) r c.F ps m v) Goal := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j r ps m v hd hj S hk hs h2 h8
    refine body12 c j fr r ps m v S hk hs hj h2 h8 c.F Goal fun r' ps' v' m' S' hk' hs' h2' h8' => ?_
    by_cases h : 12 ≤ c.n - (j + 12)
    · rw [if_pos h]
      refine ih (c.n - (j + 12)) (by omega) (j + 12) r' ps' m' v' rfl (by omega) S' hk' hs' ?_
        (by rw [h8'])
      rw [h2', show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
        sub_ofNat (c.n - (j + 12)) 12 (c.n - (j + 12 + 12)) (by omega)]
    · rw [if_neg h]
      refine post12 c (j + 12) fr r' ps' m' v' S' hk' hx hal (fun q hq => ?_) hj (by omega) h2'
        (by rw [h8']) Goal E
      have : q < 6 := hq
      interval_cases q
      · exact hs' 0 (by decide)
      · exact hs' 1 (by decide)
      · exact hs' 2 (by decide)
      · exact hs' 3 (by decide)
      · exact hs' 4 (by decide)
      · exact hs' 5 (by decide)

end AesGcmCtAes.Ctr32U12
end

section
/-! # `publicOk` of `aes_v8_ctr32_encrypt_blocks_unroll12_eor3` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Ctr AesGcmDebian.Fips197 AesGcmDebian.Sp80038D AesGcmDebian.M2
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk incN ctrBytes)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)
open AesGcmDebian.Ctr (encK)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem splice_hi (fr : List (BitVec 8)) (off k : Nat) (w : BitVec 64) (h : off + 8 ≤ k)
    (hl : off + 8 ≤ fr.length) : (splice fr off (unpack64 w)).drop k = fr.drop k := by
  have l : (fr.take off ++ unpack64 w).length = off + 8 := by
    rw [List.length_append, unpack64_length, List.length_take]; omega
  unfold splice
  rw [List.drop_append, List.drop_of_length_le (by omega : (fr.take off ++ unpack64 w).length ≤ k),
    List.nil_append, l, List.drop_drop, unpack64_length]
  congr 1; omega

theorem drop8 (fr : List (BitVec 8)) (k : Nat) (w : BitVec 64) (h : Has fr k w) :
    fr.drop k = unpack64 w ++ fr.drop (k + 8) := by
  rw [← h, ← List.drop_drop, List.take_append_drop]

theorem len_splice (fr : List (BitVec 8)) (hl : fr.length = 192) (off : Nat) (w : BitVec 64)
    (h : off + 8 ≤ 192) : (splice fr off (unpack64 w)).length = 192 := by
  rw [splice_length _ _ _ (by rw [unpack64_length]; omega), hl]

/-- The frame after the five stores of the prologue. -/
theorem frame_saved (c : Ctx) (fr : List (BitVec 8)) (hl : fr.length = 192) :
    Frame c
      (splice (splice (splice (splice (splice (splice (splice (splice (splice (splice fr
        112 (unpack64 (c.s0.regs.regs 29#5))) 120 (unpack64 (c.s0.regs.regs 30#5)))
        128 (unpack64 ((c.s0.vregs.regs 8#5).truncate 64)))
        136 (unpack64 ((c.s0.vregs.regs 9#5).truncate 64)))
        144 (unpack64 ((c.s0.vregs.regs 10#5).truncate 64)))
        152 (unpack64 ((c.s0.vregs.regs 11#5).truncate 64)))
        160 (unpack64 ((c.s0.vregs.regs 12#5).truncate 64)))
        168 (unpack64 ((c.s0.vregs.regs 13#5).truncate 64)))
        176 (unpack64 ((c.s0.vregs.regs 14#5).truncate 64)))
        184 (unpack64 ((c.s0.vregs.regs 15#5).truncate 64))) := by
  generalize h29 : c.s0.regs.regs 29#5 = a0
  generalize h30 : c.s0.regs.regs 30#5 = a1
  generalize h8 : (c.s0.vregs.regs 8#5).truncate 64 = a2
  generalize h9 : (c.s0.vregs.regs 9#5).truncate 64 = a3
  generalize h10 : (c.s0.vregs.regs 10#5).truncate 64 = a4
  generalize h11 : (c.s0.vregs.regs 11#5).truncate 64 = a5
  generalize h12 : (c.s0.vregs.regs 12#5).truncate 64 = a6
  generalize h13 : (c.s0.vregs.regs 13#5).truncate 64 = a7
  generalize h14 : (c.s0.vregs.regs 14#5).truncate 64 = a8
  generalize h15 : (c.s0.vregs.regs 15#5).truncate 64 = a9
  have l1 := len_splice fr hl 112 a0 (by omega)
  have k1 := has_same fr 112 (by omega) a0
  generalize splice fr 112 (unpack64 a0) = f1 at l1 k1 ⊢
  have step : ∀ (f : List (BitVec 8)) (off : Nat) (w : BitVec 64), f.length = 192 → off + 8 ≤ 192 →
      (splice f off (unpack64 w)).length = 192 ∧ Has (splice f off (unpack64 w)) off w ∧
      ∀ k x, k + 8 ≤ off → Has f k x → Has (splice f off (unpack64 w)) k x :=
    fun f off w h1 h2 => ⟨len_splice f h1 off w h2, has_same f off (by omega) w,
      fun k x hk hx => has_other hx off w (by omega) (Or.inl hk)⟩
  obtain ⟨l2, k2, o2⟩ := step f1 120 a1 l1 (by omega)
  replace k1 := o2 _ _ (by omega) k1
  generalize splice f1 120 (unpack64 a1) = f2 at l2 k1 k2 ⊢
  obtain ⟨l3, k3, o3⟩ := step f2 128 a2 l2 (by omega)
  replace k1 := o3 _ _ (by omega) k1
  replace k2 := o3 _ _ (by omega) k2
  generalize splice f2 128 (unpack64 a2) = f3 at l3 k1 k2 k3 ⊢
  obtain ⟨l4, k4, o4⟩ := step f3 136 a3 l3 (by omega)
  replace k1 := o4 _ _ (by omega) k1
  replace k2 := o4 _ _ (by omega) k2
  replace k3 := o4 _ _ (by omega) k3
  generalize splice f3 136 (unpack64 a3) = f4 at l4 k1 k2 k3 k4 ⊢
  obtain ⟨l5, k5, o5⟩ := step f4 144 a4 l4 (by omega)
  replace k1 := o5 _ _ (by omega) k1
  replace k2 := o5 _ _ (by omega) k2
  replace k3 := o5 _ _ (by omega) k3
  replace k4 := o5 _ _ (by omega) k4
  generalize splice f4 144 (unpack64 a4) = f5 at l5 k1 k2 k3 k4 k5 ⊢
  obtain ⟨l6, k6, o6⟩ := step f5 152 a5 l5 (by omega)
  replace k1 := o6 _ _ (by omega) k1
  replace k2 := o6 _ _ (by omega) k2
  replace k3 := o6 _ _ (by omega) k3
  replace k4 := o6 _ _ (by omega) k4
  replace k5 := o6 _ _ (by omega) k5
  generalize splice f5 152 (unpack64 a5) = f6 at l6 k1 k2 k3 k4 k5 k6 ⊢
  obtain ⟨l7, k7, o7⟩ := step f6 160 a6 l6 (by omega)
  replace k1 := o7 _ _ (by omega) k1
  replace k2 := o7 _ _ (by omega) k2
  replace k3 := o7 _ _ (by omega) k3
  replace k4 := o7 _ _ (by omega) k4
  replace k5 := o7 _ _ (by omega) k5
  replace k6 := o7 _ _ (by omega) k6
  generalize splice f6 160 (unpack64 a6) = f7 at l7 k1 k2 k3 k4 k5 k6 k7 ⊢
  obtain ⟨l8, k8, o8⟩ := step f7 168 a7 l7 (by omega)
  replace k1 := o8 _ _ (by omega) k1
  replace k2 := o8 _ _ (by omega) k2
  replace k3 := o8 _ _ (by omega) k3
  replace k4 := o8 _ _ (by omega) k4
  replace k5 := o8 _ _ (by omega) k5
  replace k6 := o8 _ _ (by omega) k6
  replace k7 := o8 _ _ (by omega) k7
  generalize splice f7 168 (unpack64 a7) = f8 at l8 k1 k2 k3 k4 k5 k6 k7 k8 ⊢
  obtain ⟨l9, k9, o9⟩ := step f8 176 a8 l8 (by omega)
  replace k1 := o9 _ _ (by omega) k1
  replace k2 := o9 _ _ (by omega) k2
  replace k3 := o9 _ _ (by omega) k3
  replace k4 := o9 _ _ (by omega) k4
  replace k5 := o9 _ _ (by omega) k5
  replace k6 := o9 _ _ (by omega) k6
  replace k7 := o9 _ _ (by omega) k7
  replace k8 := o9 _ _ (by omega) k8
  generalize splice f8 176 (unpack64 a8) = f9 at l9 k1 k2 k3 k4 k5 k6 k7 k8 k9 ⊢
  obtain ⟨la, ka, oa⟩ := step f9 184 a9 l9 (by omega)
  replace k1 := oa _ _ (by omega) k1
  replace k2 := oa _ _ (by omega) k2
  replace k3 := oa _ _ (by omega) k3
  replace k4 := oa _ _ (by omega) k4
  replace k5 := oa _ _ (by omega) k5
  replace k6 := oa _ _ (by omega) k6
  replace k7 := oa _ _ (by omega) k7
  replace k8 := oa _ _ (by omega) k8
  replace k9 := oa _ _ (by omega) k9
  generalize splice f9 184 (unpack64 a9) = fa at la k1 k2 k3 k4 k5 k6 k7 k8 k9 ka ⊢
  refine ⟨la, ?_⟩
  have e : fa.drop 192 = [] := List.drop_of_length_le (by omega)
  rw [drop8 _ _ _ k1, drop8 _ _ _ k2, drop8 _ _ _ k3, drop8 _ _ _ k4, drop8 _ _ _ k5,
    drop8 _ _ _ k6, drop8 _ _ _ k7, drop8 _ _ _ k8, drop8 _ _ _ k9, drop8 _ _ _ ka, e]
  unfold saved80
  rw [h29, h30, h8, h9, h10, h11, h12, h13, h14, h15]
  simp only [List.append_assoc, List.append_nil]

/-- The six pushes of the twelve-block path. -/
theorem frame_push (c : Ctx) (fr : List (BitVec 8)) (h : Frame c fr) (d8 d9 d10 d11 : BitVec 64) :
    let f := splice (splice (splice (splice (splice (splice (splice (splice (splice (splice fr
      96 (unpack64 (c.s0.regs.regs 19#5))) 104 (unpack64 (c.s0.regs.regs 20#5)))
      80 (unpack64 (c.s0.regs.regs 21#5))) 88 (unpack64 (c.s0.regs.regs 22#5)))
      64 (unpack64 (c.s0.regs.regs 23#5))) 72 (unpack64 (c.s0.regs.regs 24#5)))
      32 (unpack64 d8)) 40 (unpack64 d9)) 0 (unpack64 d10)) 8 (unpack64 d11)
    Frame c f ∧ XSaved c f := by
  intro f
  obtain ⟨hl, hs⟩ := h
  have step : ∀ (g : List (BitVec 8)) (off : Nat) (w : BitVec 64),
      g.length = 192 ∧ g.drop 112 = saved80 c.s0 → off + 8 ≤ 112 →
      ((splice g off (unpack64 w)).length = 192 ∧
        (splice g off (unpack64 w)).drop 112 = saved80 c.s0) ∧ Has (splice g off (unpack64 w)) off w ∧
      ∀ k x, (k + 8 ≤ off ∨ off + 8 ≤ k) → Has g k x → Has (splice g off (unpack64 w)) k x :=
    fun g off w h1 h2 => ⟨⟨len_splice g h1.1 off w (by omega),
      by rw [splice_hi g off 112 w h2 (by omega)]; exact h1.2⟩, has_same g off (by omega) w,
      fun k x hk hx => has_other hx off w (by omega) hk⟩
  obtain ⟨i1, k1, _⟩ := step fr 96 (c.s0.regs.regs 19#5) ⟨hl, hs⟩ (by omega)
  obtain ⟨i2, k2, o2⟩ := step _ 104 (c.s0.regs.regs 20#5) i1 (by omega)
  replace k1 := o2 _ _ (by omega) k1
  obtain ⟨i3, k3, o3⟩ := step _ 80 (c.s0.regs.regs 21#5) i2 (by omega)
  replace k1 := o3 _ _ (by omega) k1
  replace k2 := o3 _ _ (by omega) k2
  obtain ⟨i4, k4, o4⟩ := step _ 88 (c.s0.regs.regs 22#5) i3 (by omega)
  replace k1 := o4 _ _ (by omega) k1
  replace k2 := o4 _ _ (by omega) k2
  replace k3 := o4 _ _ (by omega) k3
  obtain ⟨i5, k5, o5⟩ := step _ 64 (c.s0.regs.regs 23#5) i4 (by omega)
  replace k1 := o5 _ _ (by omega) k1
  replace k2 := o5 _ _ (by omega) k2
  replace k3 := o5 _ _ (by omega) k3
  replace k4 := o5 _ _ (by omega) k4
  obtain ⟨i6, k6, o6⟩ := step _ 72 (c.s0.regs.regs 24#5) i5 (by omega)
  replace k1 := o6 _ _ (by omega) k1
  replace k2 := o6 _ _ (by omega) k2
  replace k3 := o6 _ _ (by omega) k3
  replace k4 := o6 _ _ (by omega) k4
  replace k5 := o6 _ _ (by omega) k5
  obtain ⟨i7, _, o7⟩ := step _ 32 d8 i6 (by omega)
  replace k1 := o7 _ _ (by omega) k1
  replace k2 := o7 _ _ (by omega) k2
  replace k3 := o7 _ _ (by omega) k3
  replace k4 := o7 _ _ (by omega) k4
  replace k5 := o7 _ _ (by omega) k5
  replace k6 := o7 _ _ (by omega) k6
  obtain ⟨i8, _, o8⟩ := step _ 40 d9 i7 (by omega)
  replace k1 := o8 _ _ (by omega) k1
  replace k2 := o8 _ _ (by omega) k2
  replace k3 := o8 _ _ (by omega) k3
  replace k4 := o8 _ _ (by omega) k4
  replace k5 := o8 _ _ (by omega) k5
  replace k6 := o8 _ _ (by omega) k6
  obtain ⟨i9, _, o9⟩ := step _ 0 d10 i8 (by omega)
  replace k1 := o9 _ _ (by omega) k1
  replace k2 := o9 _ _ (by omega) k2
  replace k3 := o9 _ _ (by omega) k3
  replace k4 := o9 _ _ (by omega) k4
  replace k5 := o9 _ _ (by omega) k5
  replace k6 := o9 _ _ (by omega) k6
  obtain ⟨ia, _, oa⟩ := step _ 8 d11 i9 (by omega)
  replace k1 := oa _ _ (by omega) k1
  replace k2 := oa _ _ (by omega) k2
  replace k3 := oa _ _ (by omega) k3
  replace k4 := oa _ _ (by omega) k4
  replace k5 := oa _ _ (by omega) k5
  replace k6 := oa _ _ (by omega) k6
  exact ⟨ia, k1, k2, k3, k4, k5, k6⟩

theorem cv_zero (c : Ctx) : c.cv 0 = c.iv := by
  unfold Ctx.cv ctrReg ctr0 setTop
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero, bswap32_bswap32]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 96
  · simp [h, BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]
  · simp [h, BitVec.getLsbD_extractLsb', show i - 96 < 32 by omega, show 96 + (i - 96) = i by omega,
      -BitVec.getLsbD_eq_getElem]

theorem read32_hi (m : Memory) (a : BitVec 64) :
    m.read32 (a + 12#64) = (m.read128 a).extractLsb' 96 32 := by
  apply AesGcmPort.eq_of_bytes
  intro i hi
  have hi' : i < 4 := by omega
  rw [AesGcmPort.read32_byte _ _ _ hi']
  unfold AesGcmPort.byte
  rw [AesGcmPort.extract_extract _ _ _ _ _ (by omega),
    show 96 + 8 * i = 8 * (12 + i) by omega,
    show (m.read128 a).extractLsb' (8 * (12 + i)) 8 = AesGcmPort.byte (m.read128 a) (12 + i) from rfl,
    AesGcmPort.read128_byte _ _ _ (by omega),
    show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, add_add_ofNat]

set_option maxHeartbeats 4000000 in
/-- The epilogue at `0x1ea8`. -/
theorem exit_ok (c : Ctx) (hF : c.F = c.s0.sp - 192#64) (hal : (c.F &&& 0b1111#64) = 0#64)
    (pl : Placement) (x : Spec (Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × List (BitVec 8) × List (BitVec 8)))
    (g : Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × List (BitVec 8)) (R : SepProp)
    (hpost : ∀ (m : Memory) (fr : List (BitVec 8)) (sf : State), c.Mem m c.n fr →
      fr.length = 192 → m ⊨ x.post g c.s0 sf ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ R) :
    AtExit c (Done pl x g R c.s0) := by
  intro r ps m v fr hK hCL hm hf
  have hP := c.hP
  have hCL' : (P c.pl c.ex).CodeLoaded m := hCL
  have fl := hf.1
  have rdm : Readable m c.F fr := by
    obtain ⟨buf, _, _, _, hs⟩ := hm
    exact readable_of_rw (F := (c.X1 ↦ₛ buf) ∗ c.G) (Satisfies.of_eq hs (by ac_rfl))
  have cr : ∀ off, off + 8 ≤ 192 → m.canRead (c.F + BitVec.ofNat 64 off) 8 = true :=
    fun off h => canRead_slice rdm off 8 (by omega)
  have ad : ∀ a b : Nat, c.F + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      c.F + BitVec.ofNat 64 (a + b) := fun a b => add_add_ofNat _ _ _
  have al : (c.F + 112#64 &&& 0b1111#64) = 0#64 := by
    rw [al16_iff] at hal ⊢
    rw [BitVec.toNat_add, show (112#64).toNat = 112 from rfl]; omega
  have has : ∀ k : Nat, k + 8 ≤ 80 → ∀ w, ((saved80 c.s0).drop k).take 8 = unpack64 w →
      m.read64 (c.F + BitVec.ofNat 64 (112 + k)) = w := by
    intro k hk w h
    refine (fread hm (112 + k) w (by omega) ?_).2
    unfold Has
    rw [← List.drop_drop, hf.2]; exact h
  have sl : ∀ (k : Nat) (w : BitVec 64) (A B : List (BitVec 8)), saved80 c.s0 = A ++ unpack64 w ++ B →
      A.length = k → ((saved80 c.s0).drop k).take 8 = unpack64 w := by
    intro k w A B h hA
    rw [h, List.append_assoc, List.drop_left' hA, List.take_left' (unpack64_length _)]
  have s0 := sl 0 (c.s0.regs.regs 29#5) [] _ (by unfold saved80; simp only [List.nil_append, List.append_assoc]; rfl) rfl
  have s2 := sl 16 ((c.s0.vregs.regs 8#5).truncate 64) (unpack64 (c.s0.regs.regs 29#5) ++ unpack64 (c.s0.regs.regs 30#5)) _
    (by unfold saved80; simp only [List.append_assoc]; rfl) (by simp)
  have s3 := sl 24 ((c.s0.vregs.regs 9#5).truncate 64) (unpack64 (c.s0.regs.regs 29#5) ++ unpack64 (c.s0.regs.regs 30#5) ++ unpack64 ((c.s0.vregs.regs 8#5).truncate 64)) _
    (by unfold saved80; simp only [List.append_assoc]; rfl) (by simp)
  have s4 := sl 32 ((c.s0.vregs.regs 10#5).truncate 64) (unpack64 (c.s0.regs.regs 29#5) ++ unpack64 (c.s0.regs.regs 30#5) ++ unpack64 ((c.s0.vregs.regs 8#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 9#5).truncate 64)) _
    (by unfold saved80; simp only [List.append_assoc]; rfl) (by simp)
  have s5 := sl 40 ((c.s0.vregs.regs 11#5).truncate 64) (unpack64 (c.s0.regs.regs 29#5) ++ unpack64 (c.s0.regs.regs 30#5) ++ unpack64 ((c.s0.vregs.regs 8#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 9#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 10#5).truncate 64)) _
    (by unfold saved80; simp only [List.append_assoc]; rfl) (by simp)
  have s6 := sl 48 ((c.s0.vregs.regs 12#5).truncate 64) (unpack64 (c.s0.regs.regs 29#5) ++ unpack64 (c.s0.regs.regs 30#5) ++ unpack64 ((c.s0.vregs.regs 8#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 9#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 10#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 11#5).truncate 64)) _
    (by unfold saved80; simp only [List.append_assoc]; rfl) (by simp)
  have s7 := sl 56 ((c.s0.vregs.regs 13#5).truncate 64) (unpack64 (c.s0.regs.regs 29#5) ++ unpack64 (c.s0.regs.regs 30#5) ++ unpack64 ((c.s0.vregs.regs 8#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 9#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 10#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 11#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 12#5).truncate 64)) _
    (by unfold saved80; simp only [List.append_assoc]; rfl) (by simp)
  have s8 := sl 64 ((c.s0.vregs.regs 14#5).truncate 64) (unpack64 (c.s0.regs.regs 29#5) ++ unpack64 (c.s0.regs.regs 30#5) ++ unpack64 ((c.s0.vregs.regs 8#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 9#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 10#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 11#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 12#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 13#5).truncate 64)) _
    (by unfold saved80; simp only [List.append_assoc]; rfl) (by simp)
  have s9 := sl 72 ((c.s0.vregs.regs 15#5).truncate 64) (unpack64 (c.s0.regs.regs 29#5) ++ unpack64 (c.s0.regs.regs 30#5) ++ unpack64 ((c.s0.vregs.regs 8#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 9#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 10#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 11#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 12#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 13#5).truncate 64) ++ unpack64 ((c.s0.vregs.regs 14#5).truncate 64)) _
    (by unfold saved80; simp only [List.append_assoc]; rfl) (by simp)
  have q0 := has 0 (by omega) _ s0
  have q2 := has 16 (by omega) _ s2
  have q3 := has 24 (by omega) _ s3
  have q4 := has 32 (by omega) _ s4
  have q5 := has 40 (by omega) _ s5
  have q6 := has 48 (by omega) _ s6
  have q7 := has 56 (by omega) _ s7
  have q8 := has 64 (by omega) _ s8
  have q9 := has 72 (by omega) _ s9
  refine Reach.mk c.hrun (f2600 hP hCL) ?_
  rw [ex_ldpd_sp _ _ _ al (by rw [show c.F + 112#64 + 0x10#64 = c.F + BitVec.ofNat 64 128 by
      rw [BitVec.add_assoc]; rfl]; exact cr _ (by omega))
    (by rw [show c.F + 112#64 + 0x10#64 + 8#64 = c.F + BitVec.ofNat 64 136 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]; exact cr _ (by omega)), pc4,
    show c.F + 112#64 + 0x10#64 = c.F + BitVec.ofNat 64 (112 + 16) by
      rw [BitVec.add_assoc]; rfl,
    show c.F + BitVec.ofNat 64 (112 + 16) + 8#64 = c.F + BitVec.ofNat 64 (112 + 24) by
      rw [BitVec.add_assoc]; rfl, q2, q3]
  refine Reach.mk c.hrun (f2604 hP hCL) ?_
  rw [ex_ldpd_sp _ _ _ al (by rw [show c.F + 112#64 + 0x20#64 = c.F + BitVec.ofNat 64 144 by
      rw [BitVec.add_assoc]; rfl]; exact cr _ (by omega))
    (by rw [show c.F + 112#64 + 0x20#64 + 8#64 = c.F + BitVec.ofNat 64 152 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]; exact cr _ (by omega)), pc4,
    show c.F + 112#64 + 0x20#64 = c.F + BitVec.ofNat 64 (112 + 32) by
      rw [BitVec.add_assoc]; rfl,
    show c.F + BitVec.ofNat 64 (112 + 32) + 8#64 = c.F + BitVec.ofNat 64 (112 + 40) by
      rw [BitVec.add_assoc]; rfl, q4, q5]
  refine Reach.mk c.hrun (f2608 hP hCL) ?_
  rw [ex_ldpd_sp _ _ _ al (by rw [show c.F + 112#64 + 0x30#64 = c.F + BitVec.ofNat 64 160 by
      rw [BitVec.add_assoc]; rfl]; exact cr _ (by omega))
    (by rw [show c.F + 112#64 + 0x30#64 + 8#64 = c.F + BitVec.ofNat 64 168 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]; exact cr _ (by omega)), pc4,
    show c.F + 112#64 + 0x30#64 = c.F + BitVec.ofNat 64 (112 + 48) by
      rw [BitVec.add_assoc]; rfl,
    show c.F + BitVec.ofNat 64 (112 + 48) + 8#64 = c.F + BitVec.ofNat 64 (112 + 56) by
      rw [BitVec.add_assoc]; rfl, q6, q7]
  refine Reach.mk c.hrun (f2612 hP hCL) ?_
  rw [ex_ldpd_sp _ _ _ al (by rw [show c.F + 112#64 + 0x40#64 = c.F + BitVec.ofNat 64 176 by
      rw [BitVec.add_assoc]; rfl]; exact cr _ (by omega))
    (by rw [show c.F + 112#64 + 0x40#64 + 8#64 = c.F + BitVec.ofNat 64 184 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]; exact cr _ (by omega)), pc4,
    show c.F + 112#64 + 0x40#64 = c.F + BitVec.ofNat 64 (112 + 64) by
      rw [BitVec.add_assoc]; rfl,
    show c.F + BitVec.ofNat 64 (112 + 64) + 8#64 = c.F + BitVec.ofNat 64 (112 + 72) by
      rw [BitVec.add_assoc]; rfl, q8, q9]
  have x29 : m.read64 (c.F + 112#64) = c.s0.regs.regs 29#5 := q0
  refine Reach.mk c.hrun (f2616 hP hCL) ?_
  rw [ex_ldr_post_sp 29#5 (by decide) _ al
    (by rw [show c.F + 112#64 = c.F + BitVec.ofNat 64 112 from rfl]; exact cr _ (by omega)), pc4,
    x29, show c.F + 112#64 + 80#64 = c.s0.sp by
      rw [hF, BitVec.add_assoc, show (112#64 : BitVec 64) + 80#64 = 192#64 from rfl,
        BitVec.sub_add_cancel]]
  refine Reach.ret c.hrun (f2620 hP hCL) ?_
  rw [ex_ret, upd_ne _ _ (show (30#5 : BitVec 5) ≠ 29#5 by decide), hK.2]
  refine (done_of_mkS c.hrun rfl rfl (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
    (hpost m fr _ hm fl))
  · by_cases h : k = 29#5
    · subst h; rw [upd_same]
    · rw [upd_ne _ _ h]
      have : k.toNat ≠ 29 := fun e => h (BitVec.eq_of_toNat_eq e)
      exact hK.1 k h1 (by omega)
  · have : k = 8#5 ∨ k = 9#5 ∨ k = 10#5 ∨ k = 11#5 ∨ k = 12#5 ∨ k = 13#5 ∨ k = 14#5 ∨ k = 15#5 := by
      have e : ∀ j : BitVec 5, k.toNat = j.toNat → k = j := fun j h => BitVec.eq_of_toNat_eq h
      have : k.toNat = 8 ∨ k.toNat = 9 ∨ k.toNat = 10 ∨ k.toNat = 11 ∨ k.toNat = 12 ∨
          k.toNat = 13 ∨ k.toNat = 14 ∨ k.toNat = 15 := by omega
      rcases this with h | h | h | h | h | h | h | h
      · exact Or.inl (e 8#5 h)
      · exact Or.inr (Or.inl (e 9#5 h))
      · exact Or.inr (Or.inr (Or.inl (e 10#5 h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (e 11#5 h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 12#5 h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 13#5 h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 14#5 h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e 15#5 h)))))))
    have t : ∀ y : BitVec 64, (y.zeroExtend 128).truncate 64 = y := by
      intro y; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show i < 128 by omega]
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;>
      simp (disch := decide) only [upd_ne, upd_same, t]

theorem setTop_cv (c : Ctx) (k j : Nat) : setTop (c.cv k) (bswap32 (c.cw j)) = c.cv j := by
  rw [← ins_cv]
  unfold Ctx.cv ctrReg setTop
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    Nat.zero_add, cond_true, if_true]

set_option maxHeartbeats 4000000 in
/-- Offset `0x1540`: at least twelve blocks. -/
theorem big (c : Ctx) (fr : List (BitVec 8)) (m : Memory) (hfr : Frame c fr) (hm : c.Mem m 0 fr)
    (hCL : (P c.pl c.ex).CodeLoaded m) (hn : 12 ≤ c.n) (hF : c.F = c.s0.sp - 192#64)
    (hal : (c.F &&& 0b1111#64) = 0#64) (r : BitVec 5 → BitVec 64) (ps : PState)
    (v : BitVec 5 → BitVec 128) (r0 : r 0#5 = c.X0) (r1 : r 1#5 = c.X1)
    (r2 : r 2#5 = BitVec.ofNat 64 (c.n - 6)) (r3 : r 3#5 = c.X3)
    (r5 : r 5#5 = W (BitVec.ofNat 32 (c.Nr - 6))) (r6 : r 6#5 = W (BitVec.ofNat 32 (c.Nr - 6)))
    (r7 : r 7#5 = c.X3 + BitVec.ofNat 64 32) (r8 : r 8#5 = W (c.cw 5))
    (hk : ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 29#5 → r i = c.s0.regs.regs i)
    (v0 : v 0#5 = c.iv) (v1 : v 1#5 = c.K c.Nr) (v2 : v 2#5 = c.K 0) (v3 : v 3#5 = c.K 1)
    (v24 : v 24#5 = c.cv 0)
    (v25 : v 25#5 = c.cv 1)
    (v26 : v 26#5 = c.cv 2)
    (v27 : v 27#5 = c.cv 3)
    (v28 : v 28#5 = c.cv 4)
    (v29 : v 29#5 = c.cv 5)
    (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 5440) r (c.F + BitVec.ofNat 64 112)
      ps m v) Goal := by
  have hP := c.hP
  have al : ∀ k : Nat, k % 16 = 0 → k ≤ 192 → (c.F + BitVec.ofNat 64 k &&& 0b1111#64) = 0#64 := by
    intro k h1 h2
    rw [al16_iff] at hal ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ad : ∀ a b : Nat, c.F + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      c.F + BitVec.ofNat 64 (a + b) := fun a b => add_add_ofNat _ _ _
  have e8 : ∀ a : Nat, c.F + BitVec.ofNat 64 a + 8#64 = c.F + BitVec.ofNat 64 (a + 8) :=
    fun a => ad a 8
  have fp := frame_push c fr hfr ((v 8#5).truncate 64) ((v 9#5).truncate 64)
    ((v 10#5).truncate 64) ((v 11#5).truncate 64)
  have l0 := hfr.1
  have h19 := hk 19#5 (by decide) (by decide)
  have h20 := hk 20#5 (by decide) (by decide)
  have h21 := hk 21#5 (by decide) (by decide)
  have h22 := hk 22#5 (by decide) (by decide)
  have h23 := hk 23#5 (by decide) (by decide)
  have h24 := hk 24#5 (by decide) (by decide)
  have wa0 := fwrite hm 96 (c.s0.regs.regs 19#5) (by omega)
  have la0 := len_splice _ l0 96 (c.s0.regs.regs 19#5) (by omega)
  have wb0' := fwrite hm 104 (c.s0.regs.regs 20#5) (by omega)
  have wb0 := fwrite wa0.2 104 (c.s0.regs.regs 20#5) (by omega)
  have lb0 := len_splice _ la0 104 (c.s0.regs.regs 20#5) (by omega)
  have ad0 : c.F + BitVec.ofNat 64 112 + 0xfffffffffffffff0#64 = c.F + BitVec.ofNat 64 96 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL (f192 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp 19#5 20#5 (by decide) (by decide) _ (al 112 (by decide) (by decide))
    (by rw [ad0]; exact wa0.1) (by rw [ad0, e8]; exact wb0'.1), pc4, ad0, e8] at hCL1 ⊢
  simp (disch := decide) only [mkS_mem, Nat.reduceAdd, upd_ne, h19, h20] at hCL1 ⊢
  have hm1 := wb0.2
  generalize (m.write64 (c.F + BitVec.ofNat 64 96) (c.s0.regs.regs 19#5)).write64
    (c.F + BitVec.ofNat 64 104) (c.s0.regs.regs 20#5) = m1 at hCL1 hm1 ⊢
  have hCL := hCL1
  have wa1 := fwrite hm1 80 (c.s0.regs.regs 21#5) (by omega)
  have la1 := len_splice _ lb0 80 (c.s0.regs.regs 21#5) (by omega)
  have wb1' := fwrite hm1 88 (c.s0.regs.regs 22#5) (by omega)
  have wb1 := fwrite wa1.2 88 (c.s0.regs.regs 22#5) (by omega)
  have lb1 := len_splice _ la1 88 (c.s0.regs.regs 22#5) (by omega)
  have ad1 : c.F + BitVec.ofNat 64 96 + 0xfffffffffffffff0#64 = c.F + BitVec.ofNat 64 80 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL1 (f196 hP hCL) fun hCL2 => ?_
  rw [ex_stp64_pre_sp 21#5 22#5 (by decide) (by decide) _ (al 96 (by decide) (by decide))
    (by rw [ad1]; exact wa1.1) (by rw [ad1, e8]; exact wb1'.1), pc4, ad1, e8] at hCL2 ⊢
  simp (disch := decide) only [mkS_mem, Nat.reduceAdd, upd_ne, h21, h22] at hCL2 ⊢
  have hm2 := wb1.2
  generalize (m1.write64 (c.F + BitVec.ofNat 64 80) (c.s0.regs.regs 21#5)).write64
    (c.F + BitVec.ofNat 64 88) (c.s0.regs.regs 22#5) = m2 at hCL2 hm2 ⊢
  have hCL := hCL2
  have wa2 := fwrite hm2 64 (c.s0.regs.regs 23#5) (by omega)
  have la2 := len_splice _ lb1 64 (c.s0.regs.regs 23#5) (by omega)
  have wb2' := fwrite hm2 72 (c.s0.regs.regs 24#5) (by omega)
  have wb2 := fwrite wa2.2 72 (c.s0.regs.regs 24#5) (by omega)
  have lb2 := len_splice _ la2 72 (c.s0.regs.regs 24#5) (by omega)
  have ad2 : c.F + BitVec.ofNat 64 80 + 0xfffffffffffffff0#64 = c.F + BitVec.ofNat 64 64 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL2 (f200 hP hCL) fun hCL3 => ?_
  rw [ex_stp64_pre_sp 23#5 24#5 (by decide) (by decide) _ (al 80 (by decide) (by decide))
    (by rw [ad2]; exact wa2.1) (by rw [ad2, e8]; exact wb2'.1), pc4, ad2, e8] at hCL3 ⊢
  simp (disch := decide) only [mkS_mem, Nat.reduceAdd, upd_ne, h23, h24] at hCL3 ⊢
  have hm3 := wb2.2
  generalize (m2.write64 (c.F + BitVec.ofNat 64 64) (c.s0.regs.regs 23#5)).write64
    (c.F + BitVec.ofNat 64 72) (c.s0.regs.regs 24#5) = m3 at hCL3 hm3 ⊢
  have hCL := hCL3
  have wa3 := fwrite hm3 32 ((v 8#5).truncate 64) (by omega)
  have la3 := len_splice _ lb2 32 ((v 8#5).truncate 64) (by omega)
  have wb3' := fwrite hm3 40 ((v 9#5).truncate 64) (by omega)
  have wb3 := fwrite wa3.2 40 ((v 9#5).truncate 64) (by omega)
  have lb3 := len_splice _ la3 40 ((v 9#5).truncate 64) (by omega)
  have ad3 : c.F + BitVec.ofNat 64 64 + 0xffffffffffffffe0#64 = c.F + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL3 (f204 hP hCL) fun hCL4 => ?_
  rw [ex_stpd_pre_sp 8#5 9#5 _ (al 64 (by decide) (by decide))
    (by rw [ad3]; exact wa3.1) (by rw [ad3, e8]; exact wb3'.1), pc4, ad3, e8] at hCL4 ⊢
  simp only [mkS_mem, Nat.reduceAdd] at hCL4 ⊢
  have hm4 := wb3.2
  generalize (m3.write64 (c.F + BitVec.ofNat 64 32) ((v 8#5).truncate 64)).write64
    (c.F + BitVec.ofNat 64 40) ((v 9#5).truncate 64) = m4 at hCL4 hm4 ⊢
  have hCL := hCL4
  have wa4 := fwrite hm4 0 ((v 10#5).truncate 64) (by omega)
  have la4 := len_splice _ lb3 0 ((v 10#5).truncate 64) (by omega)
  have wb4' := fwrite hm4 8 ((v 11#5).truncate 64) (by omega)
  have wb4 := fwrite wa4.2 8 ((v 11#5).truncate 64) (by omega)
  have lb4 := len_splice _ la4 8 ((v 11#5).truncate 64) (by omega)
  have ad4 : c.F + BitVec.ofNat 64 32 + 0xffffffffffffffe0#64 = c.F + BitVec.ofNat 64 0 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL4 (f208 hP hCL) fun hCL5 => ?_
  rw [ex_stpd_pre_sp 10#5 11#5 _ (al 32 (by decide) (by decide))
    (by rw [ad4]; exact wa4.1) (by rw [ad4, e8]; exact wb4'.1), pc4, ad4, e8] at hCL5 ⊢
  simp only [mkS_mem, Nat.reduceAdd] at hCL5 ⊢
  have hm5 := wb4.2
  generalize (m4.write64 (c.F + BitVec.ofNat 64 0) ((v 10#5).truncate 64)).write64
    (c.F + BitVec.ofNat 64 8) ((v 11#5).truncate 64) = m5 at hCL5 hm5 ⊢
  have hCL := hCL5
  refine Reach.mk c.hrun (f212 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f216 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f220 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f224 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f228 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f232 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f236 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f240 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f244 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f248 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f252 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f256 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f260 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f264 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f268 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f272 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f276 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f280 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f284 hP hCL) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4,
    show BitVec.zeroExtend 64 6#12 = BitVec.ofNat 64 6 from rfl]
  simp (disch := decide) only [upd_ne, upd_same, r2, sub_ofNat (c.n - 6) 6 (c.n - 12) (by omega)]
  refine Reach.mk c.hrun (f288 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f292 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f296 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f300 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f304 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f308 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, setTop_cv, v24, r8, v0]
  refine Reach.mk c.hrun (f312 hP hCL) ?_
  rw [ex_b, br_to _ _ 5568 _ (by decide), show c.F + BitVec.ofNat 64 0 = c.F from BitVec.add_zero _]
  refine loop12 c _ fp.2 hal Goal E (c.n - 0) 0 _ _ _ _ rfl (by omega)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL5, hm5, fp.1⟩ ?_ ?_ ?_ ?_
  case refine_11 =>
    intro i hi
    have ne : ∀ k : BitVec 5, k.toNat ∈ [2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] →
        i ≠ k := by
      intro k hk e; subst e; revert hk hi
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    simp only [upd_ne _ _ (ne 2#5 (by decide)), upd_ne _ _ (ne 8#5 (by decide)),
      upd_ne _ _ (ne 15#5 (by decide)), upd_ne _ _ (ne 19#5 (by decide)),
      upd_ne _ _ (ne 20#5 (by decide)), upd_ne _ _ (ne 21#5 (by decide)),
      upd_ne _ _ (ne 22#5 (by decide)), upd_ne _ _ (ne 23#5 (by decide))]
    refine hk i ?_ (by rintro rfl; revert hi; decide)
    revert hi; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  case refine_12 =>
    intro q hq
    have : q < 12 := hq
    interval_cases q <;>
      simp (disch := decide) only [List.getElem_cons_zero, List.getElem_cons_succ, upd_ne,
        upd_same, v24, v25, v26, v27, v28, v29, Nat.add_zero, Nat.zero_add, wst]
  all_goals
    simp (disch := decide) only [upd_ne, upd_same, r0, r1, r3, r5, r6, r7, v0, v1, v2, v3,
      Nat.mul_zero, Nat.zero_add]
  all_goals exact (BitVec.add_zero _).symm

set_option maxHeartbeats 4000000 in
/-- From offset `0x1498`, with the registers saved. -/
theorem body (c : Ctx) (X4 : BitVec 64)
    (hiv : ∀ (m : Memory) (buf fr : List (BitVec 8)), (m ⊨ (c.X1 ↦ₛ buf) ∗ (c.F ↦ₛ fr) ∗ c.G) →
      Readable m X4 c.ivb)
    (hivm : c.iv = c.s0.mem.read128 X4) (m : Memory) (fr : List (BitVec 8)) (hfr : Frame c fr)
    (hm : c.Mem m 0 fr) (hn1 : 1 ≤ c.n)
    (h0 : c.s0.regs.regs 0#5 = c.X0) (h1 : c.s0.regs.regs 1#5 = c.X1)
    (h2 : c.s0.regs.regs 2#5 = BitVec.ofNat 64 c.n) (h3 : c.s0.regs.regs 3#5 = c.X3)
    (h4 : c.s0.regs.regs 4#5 = X4) (hF : c.F = c.s0.sp - 192#64)
    (hal : (c.F &&& 0b1111#64) = 0#64) (hCL : (P c.pl c.ex).CodeLoaded m)
    (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 5272) c.s0.regs.regs
      (c.F + BitVec.ofNat 64 112) c.s0.pstate m c.s0.vregs.regs) Goal := by
  have hP := c.hP
  have hlt := c.n_lt
  have hnr := c.nr
  have hm0 := hm
  -- the counter block
  have rivb : Readable m X4 c.ivb := by
    obtain ⟨buf, _, _, _, hs⟩ := hm
    exact hiv m buf fr hs
  have eiv : m.read128 X4 = c.iv := by
    apply eq_of_L16
    have := L16_read rivb 0 (by have := c.hivl; omega)
    rw [show X4 + BitVec.ofNat 64 0 = X4 from BitVec.add_zero _] at this
    rw [this, show L16 c.iv = c.ivb from c.hiv, List.drop_zero,
      List.take_of_length_le (by have := c.hivl; omega)]
  have civ : m.canRead X4 16 = true := by
    have := canRead_slice rivb 0 16 (by have := c.hivl; omega)
    rwa [show X4 + BitVec.ofNat 64 0 = X4 from BitVec.add_zero _] at this
  have civ4 : m.canRead (X4 + 12#64) 4 = true := canRead_slice rivb 12 4 (by have := c.hivl; omega)
  have w8v : m.read32 (X4 + 12#64) = c.iv.extractLsb' 96 32 := by rw [read32_hi, eiv]
  have hc0 : bswap32 (c.iv.extractLsb' 96 32) = c.cw 0 := by
    show ctr0 c.iv = ctr0 c.iv + 0#32
    rw [BitVec.add_zero]
  -- the key
  have rks : Readable m c.X3 c.ks := by
    obtain ⟨buf, _, _, _, hs⟩ := hm
    exact c.hkey m buf fr hs
  have ckl : m.canRead (c.X3 + 240#64) 4 = true :=
    canRead_slice rks 240 4 (by rw [c.hks.2.1])
  have rounds : m.read32 (c.X3 + 240#64) = BitVec.ofNat 32 c.Nr := by
    have hnr' : c.ks.drop 240 = AesGcmDebian.leBytes 4 (BitVec.ofNat 32 c.Nr) := c.hks.2.2.2
    have hl := c.hks.2.1
    apply AesGcmPort.eq_of_bytes
    intro j hj
    have hj' : j < 4 := by omega
    rw [AesGcmPort.read32_byte _ _ _ hj', show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl,
      add_add_ofNat, read8_of rks _ (by omega)]
    have e := congrArg (fun l : List (BitVec 8) => l[j]?) hnr'
    simp only [List.getElem?_drop] at e
    rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by simp [AesGcmDebian.leBytes]; omega)] at e
    rw [Option.some.inj e]
    simp [AesGcmDebian.leBytes, AesGcmPort.byte]
  have k0 := c.key_read hm 0 (by omega)
  have k1 := c.key_read hm 1 (by omega)
  have kN := c.key_read hm c.Nr (Nat.le_refl _)
  rw [show c.X3 + BitVec.ofNat 64 (16 * 0) = c.X3 from BitVec.add_zero _] at k0
  rw [show c.X3 + BitVec.ofNat 64 (16 * 1) = c.X3 + 16#64 from rfl] at k1
  have ck2 : m.canRead c.X3 32 = true := canRead_add 16 c.X3 16 k0.1 k1.1
  have sub4 : W (BitVec.ofNat 32 c.Nr - 4#32) = BitVec.ofNat 64 (c.Nr - 4) := by
    rcases hnr with h | h | h <;> rw [h] <;> rfl
  have sub2 : W (L (BitVec.ofNat 64 (c.Nr - 4)) - 2#32) = W (BitVec.ofNat 32 (c.Nr - 6)) := by
    rcases hnr with h | h | h <;> rw [h] <;> rfl
  have a7 : c.X3 + shift64 (BitVec.ofNat 64 (c.Nr - 4)) .LSL 4 + 64#64 =
      c.X3 + BitVec.ofNat 64 (16 * c.Nr) := by
    rw [BitVec.add_assoc]; congr 1
    rcases hnr with h | h | h <;> rw [h] <;> rfl
  refine Reach.mk c.hrun (f24 hP hCL) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4]
  generalize c.F + BitVec.ofNat 64 112 + BitVec.zeroExtend 64 0#12 = x29
  refine Reach.mk c.hrun (f28 hP hCL) ?_
  rw [ex_ldr32 5#5 3#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne, h3]; exact ckl), pc4]
  simp (disch := decide) only [upd_ne, h3, rounds]
  refine Reach.mk c.hrun (f32 hP hCL) ?_
  rw [ex_ldr32 8#5 4#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne, h4]; exact civ4), pc4]
  simp (disch := decide) only [upd_ne, h4, w8v]
  refine Reach.mk c.hrun (f36 hP hCL) ?_
  rw [ex_ld1_1 _ 4#5 _ 24#5 (by decide) (by simp (disch := decide) only [upd_ne, h4]; exact civ), pc4]
  simp (disch := decide) only [upd_ne, h4, eiv]
  refine Reach.mk c.hrun (f40 hP hCL) ?_
  rw [ex_ld1_2 _ 3#5 _ 2#5 (by decide) (by simp (disch := decide) only [upd_ne, h3]; exact ck2), pc4]
  simp (disch := decide) only [upd_ne, h3, k0.2, k1.2, BitVec.reduceAdd]
  refine Reach.mk c.hrun (f44 hP hCL) ?_
  rw [ex_subw 5#5 5#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, sub4]
  refine Reach.mk c.hrun (f48 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4]
  simp (disch := decide) only [upd_ne, h2]
  refine Reach.mk c.hrun (f52 hP hCL) ?_
  rw [ex_add_shift 7#5 3#5 5#5 (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, h3]
  refine Reach.mk c.hrun (f56 hP hCL) ?_
  rw [ex_subw 5#5 5#5 (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, upd_upd, BitVec.reduceSetWidth, sub2]
  refine Reach.mk c.hrun (f60 hP hCL) ?_
  rw [ex_add_imm 7#5 7#5 (by decide) (by decide), pc4,
    show BitVec.zeroExtend 64 64#12 = 64#64 from rfl]
  simp (disch := decide) only [upd_ne, upd_same, a7]
  refine Reach.mk c.hrun (f64 hP hCL) ?_
  rw [ex_ld1_1 _ 7#5 _ 1#5 (by decide) (by simp (disch := decide) only [upd_ne, upd_same]; exact kN.1), pc4]
  simp (disch := decide) only [upd_ne, upd_same, kN.2]
  refine Reach.mk c.hrun (f68 hP hCL) ?_
  rw [ex_add_imm 7#5 3#5 (by decide) (by decide), pc4,
    show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl]
  simp (disch := decide) only [upd_ne, upd_same, h3]
  refine Reach.mk c.hrun (f72 hP hCL) ?_
  rw [ex_movw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f76 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f80 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f84 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f88 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f92 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f96 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f100 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f104 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f108 hP hCL) ?_
  rw [ex_bcond, show BitVec.zeroExtend 64 2#12 = BitVec.ofNat 64 2 from rfl,
    ls_cmp _ _ (by omega) (by decide)]
  have cv0 : c.iv = c.cv 0 := (cv_zero c).symm
  by_cases n2 : c.n ≤ 2
  · rw [decide_eq_true n2, if_pos rfl, br_to _ _ 7564 _ (by decide)]
    refine tail c 0 fr _ _ m _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL, hm0, hfr⟩ ?_ ?_
      c.n (by omega) (by omega) ?_ Goal E
    case refine_11 =>
      refine ⟨fun i a b => ?_, ?_⟩
      · repeat (rw [upd_ne _ _ (by rintro rfl; simp at a b)])
      · simp (disch := decide) only [upd_ne]
    case refine_12 =>
      intro q hq
      have : q < 2 := hq
      interval_cases q <;>
        simp (disch := decide) only [List.getElem_cons_zero, List.getElem_cons_succ, upd_ne,
          upd_same, cv_zero, Nat.add_zero, Nat.zero_add, wst]
    all_goals
      simp (disch := decide) only [upd_ne, upd_same, h0, h1, h2, h3, Nat.mul_zero, cv_zero]
    all_goals exact (BitVec.add_zero _).symm
  rw [decide_eq_false n2, if_neg (by decide), pc4]
  refine Reach.mk c.hrun (f112 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4, show BitVec.zeroExtend 64 6#12 = BitVec.ofNat 64 6 from rfl]
  simp (disch := decide) only [upd_ne, h2]
  refine Reach.mk c.hrun (f116 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f120 hP hCL) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4,
    show BitVec.zeroExtend 64 3#12 = BitVec.ofNat 64 3 from rfl]
  simp (disch := decide) only [upd_ne, h2, sub_ofNat c.n 3 (c.n - 3) (by omega)]
  refine Reach.mk c.hrun (f124 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f128 hP hCL) ?_
  rw [ex_bcond, lo_cmp _ _ (by omega) (by decide)]
  by_cases n6 : c.n < 6
  · rw [decide_eq_true n6, if_pos rfl, br_to _ _ 7264 _ (by decide)]
    refine pass3 c 0 fr _ _ m _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL, hm0, hfr⟩ ?_ ?_
      (by omega) (by omega) ?_ ?_ Goal E
    case refine_11 =>
      refine ⟨fun i a b => ?_, ?_⟩
      · repeat (rw [upd_ne _ _ (by rintro rfl; simp at a b)])
      · simp (disch := decide) only [upd_ne]
    case refine_12 =>
      intro q hq
      have : q < 3 := hq
      interval_cases q <;>
        simp (disch := decide) only [List.getElem_cons_zero, List.getElem_cons_succ, upd_ne,
          upd_same, cv_zero, Nat.add_zero, Nat.zero_add, wst]
    all_goals
      simp (disch := decide) only [upd_ne, upd_same, h0, h1, h2, h3, Nat.mul_zero, Nat.zero_add,
        cv_zero]
    all_goals exact (BitVec.add_zero _).symm
  rw [decide_eq_false n6, if_neg (by decide), pc4]
  refine Reach.mk c.hrun (f132 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4, show BitVec.zeroExtend 64 9#12 = BitVec.ofNat 64 9 from rfl]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk c.hrun (f136 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f140 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f144 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f148 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f152 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f156 hP hCL) ?_
  rw [ex_vmov, pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f160 hP hCL) ?_
  rw [ex_addw _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f164 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f168 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f172 hP hCL) ?_
  rw [ex_rev32 _ _ (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f176 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f180 hP hCL) ?_
  rw [ex_ins3 _ _ (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same, upd_upd, L_W, BitVec.reduceSetWidth, BitVec.reduceAdd, Nat.reduceAdd, Nat.add_assoc, cw_add1, cw_add2, cw_add3, cw_add4, cw_add5, cw_add6, cw_add7, cw_add8, cw_add9, cw_add10, cw_add11, ins_cv, hc0]
  refine Reach.mk c.hrun (f184 hP hCL) ?_
  rw [ex_sub_imm 2#5 2#5 (by decide) (by decide), pc4,
    show BitVec.zeroExtend 64 3#12 = BitVec.ofNat 64 3 from rfl]
  simp (disch := decide) only [upd_ne, upd_same, sub_ofNat (c.n - 3) 3 (c.n - 6) (by omega)]
  refine Reach.mk c.hrun (f188 hP hCL) ?_
  rw [ex_bcond, lo_cmp _ _ (by omega) (by decide)]
  by_cases n12 : c.n - 3 < 9
  · rw [decide_eq_true n12, if_pos rfl, br_to _ _ 6688 _ (by decide)]
    refine pass6 c 0 fr _ _ m _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL, hm0, hfr⟩ ?_ ?_
      (by omega) (by omega) ?_ ?_ Goal E
    case refine_11 =>
      refine ⟨fun i a b => ?_, ?_⟩
      · repeat (rw [upd_ne _ _ (by rintro rfl; simp at a b)])
      · simp (disch := decide) only [upd_ne]
    case refine_12 =>
      intro q hq
      have : q < 6 := hq
      interval_cases q <;>
        simp (disch := decide) only [List.getElem_cons_zero, List.getElem_cons_succ, upd_ne,
          upd_same, cv_zero, Nat.add_zero, Nat.zero_add, wst]
    all_goals
      simp (disch := decide) only [upd_ne, upd_same, h0, h1, h2, h3, Nat.mul_zero, Nat.zero_add,
        cv_zero]
    all_goals exact (BitVec.add_zero _).symm
  rw [decide_eq_false n12, if_neg (by decide), pc4]
  have k : c.n - 3 - 3 = c.n - 6 := by omega
  refine big c fr m hfr hm0 hCL (by omega) hF hal _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ Goal E
  case refine_9 =>
    intro i a b
    repeat (rw [upd_ne _ _ (by rintro rfl; simp at a b)])
  all_goals
    simp (disch := decide) only [upd_ne, upd_same, h0, h1, h2, h3, cv_zero]

set_option maxHeartbeats 4000000 in
/-- From the entry to the end of the run: the prologue and the dispatch on the block count. -/
theorem run (c : Ctx) (X4 : BitVec 64)
    (hiv : ∀ (m : Memory) (buf fr : List (BitVec 8)), (m ⊨ (c.X1 ↦ₛ buf) ∗ (c.F ↦ₛ fr) ∗ c.G) →
      Readable m X4 c.ivb)
    (hivm : c.iv = c.s0.mem.read128 X4) (fr0 : List (BitVec 8)) (hfl : fr0.length = 192)
    (hm0 : c.Mem c.s0.mem 0 fr0) (hn1 : 1 ≤ c.n)
    (hpc : c.s0.pc = c.pl.base + BitVec.ofNat 64 5248)
    (h0 : c.s0.regs.regs 0#5 = c.X0) (h1 : c.s0.regs.regs 1#5 = c.X1)
    (h2 : c.s0.regs.regs 2#5 = BitVec.ofNat 64 c.n) (h3 : c.s0.regs.regs 3#5 = c.X3)
    (h4 : c.s0.regs.regs 4#5 = X4) (hF : c.F = c.s0.sp - 192#64)
    (hsp : (c.s0.sp &&& 0b1111#64) = 0#64) (hCL : (P c.pl c.ex).CodeLoaded c.s0.mem)
    (Goal : State → Prop) (E : AtExit c Goal) :
    Reach (P c.pl c.ex) c.s0 Goal := by
  have hP := c.hP
  have hlt := c.n_lt
  have hnr := c.nr
  have hal : (c.F &&& 0b1111#64) = 0#64 := by
    rw [hF]; rw [al16_iff] at hsp ⊢
    rw [BitVec.toNat_sub, show (192#64).toNat = 192 from rfl]
    have := c.s0.sp.isLt; omega
  have spF : c.s0.sp = c.F + 192#64 := by rw [hF, BitVec.sub_add_cancel]
  have a112 : c.s0.sp + 18446744073709551536#64 = c.F + BitVec.ofNat 64 112 := by
    rw [spF, BitVec.add_assoc]; rfl
  have ad : ∀ a b : Nat, c.F + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      c.F + BitVec.ofNat 64 (a + b) := fun a b => add_add_ofNat _ _ _
  have al112 : (c.F + BitVec.ofNat 64 112 &&& 0b1111#64) = 0#64 := by
    rw [al16_iff] at hal ⊢
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 112).toNat = 112 from rfl]; omega
  have hs : c.s0 = mkS c.s0 (c.pl.base + BitVec.ofNat 64 5248) c.s0.regs.regs c.s0.sp c.s0.pstate
      c.s0.mem c.s0.vregs.regs := by rw [← hpc]; exact (mkS_self c.s0).symm
  refine Reach.congr hs.symm ?_
  refine Reach.mk c.hrun (f0 hP hCL) ?_
  rw [ex_hint, pc4]
  -- the saves
  have w0 := fwrite hm0 112 (c.s0.regs.regs 29#5) (by omega)
  have l0 := len_splice fr0 hfl 112 (c.s0.regs.regs 29#5) (by omega)
  have w0' := fwrite hm0 120 (c.s0.regs.regs 30#5) (by omega)
  have w1 := fwrite w0.2 120 (c.s0.regs.regs 30#5) (by omega)
  have l1 := len_splice _ l0 120 (c.s0.regs.regs 30#5) (by omega)
  have e8 : ∀ a : Nat, c.F + BitVec.ofNat 64 a + 8#64 = c.F + BitVec.ofNat 64 (a + 8) :=
    fun a => ad a 8
  refine Reach.mkC c.hrun hCL (f4 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hsp (by rw [a112]; exact w0.1)
    (by rw [a112, e8]; exact w0'.1), pc4, a112, e8] at hCL1 ⊢
  simp only [mkS_mem, Nat.reduceAdd] at hCL1 ⊢
  have hm2 := w1.2
  generalize (c.s0.mem.write64 (c.F + BitVec.ofNat 64 112) (c.s0.regs.regs 29#5)).write64
    (c.F + BitVec.ofNat 64 120) (c.s0.regs.regs 30#5) = m2 at hCL1 hm2 ⊢
  have hCL := hCL1
  have wa0 := fwrite hm2 128 ((c.s0.vregs.regs 8#5).truncate 64) (by omega)
  have la0 := len_splice _ l1 128 ((c.s0.vregs.regs 8#5).truncate 64) (by omega)
  have wb0' := fwrite hm2 136 ((c.s0.vregs.regs 9#5).truncate 64) (by omega)
  have wb0 := fwrite wa0.2 136 ((c.s0.vregs.regs 9#5).truncate 64) (by omega)
  have lb0 := len_splice _ la0 136 ((c.s0.vregs.regs 9#5).truncate 64) (by omega)
  have ad0 : c.F + BitVec.ofNat 64 112 + 0x10#64 = c.F + BitVec.ofNat 64 128 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL1 (f8 hP hCL) fun hCL2 => ?_
  rw [ex_stpd_sp 8#5 9#5 _ al112 (by rw [ad0]; exact wa0.1)
    (by rw [ad0, e8]; exact wb0'.1), pc4, ad0, e8] at hCL2 ⊢
  simp only [mkS_mem, Nat.reduceAdd] at hCL2 ⊢
  have hm3 := wb0.2
  generalize (m2.write64 (c.F + BitVec.ofNat 64 128) ((c.s0.vregs.regs 8#5).truncate 64)).write64
    (c.F + BitVec.ofNat 64 136) ((c.s0.vregs.regs 9#5).truncate 64) = m3 at hCL2 hm3 ⊢
  have hCL := hCL2
  have wa1 := fwrite hm3 144 ((c.s0.vregs.regs 10#5).truncate 64) (by omega)
  have la1 := len_splice _ lb0 144 ((c.s0.vregs.regs 10#5).truncate 64) (by omega)
  have wb1' := fwrite hm3 152 ((c.s0.vregs.regs 11#5).truncate 64) (by omega)
  have wb1 := fwrite wa1.2 152 ((c.s0.vregs.regs 11#5).truncate 64) (by omega)
  have lb1 := len_splice _ la1 152 ((c.s0.vregs.regs 11#5).truncate 64) (by omega)
  have ad1 : c.F + BitVec.ofNat 64 112 + 0x20#64 = c.F + BitVec.ofNat 64 144 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL2 (f12 hP hCL) fun hCL3 => ?_
  rw [ex_stpd_sp 10#5 11#5 _ al112 (by rw [ad1]; exact wa1.1)
    (by rw [ad1, e8]; exact wb1'.1), pc4, ad1, e8] at hCL3 ⊢
  simp only [mkS_mem, Nat.reduceAdd] at hCL3 ⊢
  have hm4 := wb1.2
  generalize (m3.write64 (c.F + BitVec.ofNat 64 144) ((c.s0.vregs.regs 10#5).truncate 64)).write64
    (c.F + BitVec.ofNat 64 152) ((c.s0.vregs.regs 11#5).truncate 64) = m4 at hCL3 hm4 ⊢
  have hCL := hCL3
  have wa2 := fwrite hm4 160 ((c.s0.vregs.regs 12#5).truncate 64) (by omega)
  have la2 := len_splice _ lb1 160 ((c.s0.vregs.regs 12#5).truncate 64) (by omega)
  have wb2' := fwrite hm4 168 ((c.s0.vregs.regs 13#5).truncate 64) (by omega)
  have wb2 := fwrite wa2.2 168 ((c.s0.vregs.regs 13#5).truncate 64) (by omega)
  have lb2 := len_splice _ la2 168 ((c.s0.vregs.regs 13#5).truncate 64) (by omega)
  have ad2 : c.F + BitVec.ofNat 64 112 + 0x30#64 = c.F + BitVec.ofNat 64 160 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL3 (f16 hP hCL) fun hCL4 => ?_
  rw [ex_stpd_sp 12#5 13#5 _ al112 (by rw [ad2]; exact wa2.1)
    (by rw [ad2, e8]; exact wb2'.1), pc4, ad2, e8] at hCL4 ⊢
  simp only [mkS_mem, Nat.reduceAdd] at hCL4 ⊢
  have hm5 := wb2.2
  generalize (m4.write64 (c.F + BitVec.ofNat 64 160) ((c.s0.vregs.regs 12#5).truncate 64)).write64
    (c.F + BitVec.ofNat 64 168) ((c.s0.vregs.regs 13#5).truncate 64) = m5 at hCL4 hm5 ⊢
  have hCL := hCL4
  have wa3 := fwrite hm5 176 ((c.s0.vregs.regs 14#5).truncate 64) (by omega)
  have la3 := len_splice _ lb2 176 ((c.s0.vregs.regs 14#5).truncate 64) (by omega)
  have wb3' := fwrite hm5 184 ((c.s0.vregs.regs 15#5).truncate 64) (by omega)
  have wb3 := fwrite wa3.2 184 ((c.s0.vregs.regs 15#5).truncate 64) (by omega)
  have lb3 := len_splice _ la3 184 ((c.s0.vregs.regs 15#5).truncate 64) (by omega)
  have ad3 : c.F + BitVec.ofNat 64 112 + 0x40#64 = c.F + BitVec.ofNat 64 176 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mkC c.hrun hCL4 (f20 hP hCL) fun hCL5 => ?_
  rw [ex_stpd_sp 14#5 15#5 _ al112 (by rw [ad3]; exact wa3.1)
    (by rw [ad3, e8]; exact wb3'.1), pc4, ad3, e8] at hCL5 ⊢
  simp only [mkS_mem, Nat.reduceAdd] at hCL5 ⊢
  have hm6 := wb3.2
  generalize (m5.write64 (c.F + BitVec.ofNat 64 176) ((c.s0.vregs.regs 14#5).truncate 64)).write64
    (c.F + BitVec.ofNat 64 184) ((c.s0.vregs.regs 15#5).truncate 64) = m6 at hCL5 hm6 ⊢
  have hCL := hCL5
  have hfr := frame_saved c fr0 hfl
  have hm := hm6
  have hCL' := hCL5
  clear hm0 hm2 hm3 hm4 hm5 hm6
  revert hm hfr
  generalize hfr' : splice (splice (splice (splice (splice (splice (splice (splice (splice (splice fr0
        112 (unpack64 (c.s0.regs.regs 29#5))) 120 (unpack64 (c.s0.regs.regs 30#5)))
        128 (unpack64 ((c.s0.vregs.regs 8#5).truncate 64)))
        136 (unpack64 ((c.s0.vregs.regs 9#5).truncate 64)))
        144 (unpack64 ((c.s0.vregs.regs 10#5).truncate 64)))
        152 (unpack64 ((c.s0.vregs.regs 11#5).truncate 64)))
        160 (unpack64 ((c.s0.vregs.regs 12#5).truncate 64)))
        168 (unpack64 ((c.s0.vregs.regs 13#5).truncate 64)))
        176 (unpack64 ((c.s0.vregs.regs 14#5).truncate 64)))
        184 (unpack64 ((c.s0.vregs.regs 15#5).truncate 64)) = fr
  intro hfr hm
  clear hfr'
  exact body c X4 hiv hivm m6 fr hfr hm hn1 h0 h1 h2 h3 h4 hF hal hCL' Goal E

/-- The run's data for the three input/output modes. -/
theorem io_split {m : Memory} {io : Option Bool} {X0 X1 F : BitVec 64}
    {x o : List (BitVec 8)} {F0 : SepProp} (h : m ⊨ memRegion F 192 ∗ ioPre io X0 X1 x o ∗ F0)
    (hl : o.length = x.length) :
    ∃ (ip : Bool) (buf fr : List (BitVec 8)) (G : SepProp),
      (m ⊨ (X1 ↦ₛ buf) ∗ (F ↦ₛ fr) ∗ G) ∧ buf.length = x.length ∧ fr.length = 192 ∧
      (ip = true → buf = x) ∧
      (∀ (m' : Memory) (b f : List (BitVec 8)), (m' ⊨ (X1 ↦ₛ b) ∗ (F ↦ₛ f) ∗ G) →
        b.length = x.length → ∀ j, (ip = true → b.drop (16 * j) = x.drop (16 * j)) →
        ∀ i, j ≤ i → 16 * i + 16 ≤ x.length → m'.canRead (X0 + BitVec.ofNat 64 (16 * i)) 16 = true ∧
          L16 (m'.read128 (X0 + BitVec.ofNat 64 (16 * i))) = (x.drop (16 * i)).take 16) ∧
      (∃ G' : SepProp, G = G' ∗ F0 ∧ ∀ (m' : Memory) (y f : List (BitVec 8)),
        (m' ⊨ (X1 ↦ₛ y) ∗ (F ↦ₛ f) ∗ G) → m' ⊨ ioPost io X0 X1 x y ∗ (F ↦ₛ f) ∗ F0) := by
  have h' := sat_sep_mono h (memRegion_entails_bytes F 192 (by decide))
  rw [sepExists_sepConj] at h'
  obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc] at hb
  obtain ⟨hbl, hb⟩ := sat_pure_sep.mp hb
  cases io with
  | none =>
    simp only [ioPre] at hb
    have hb' : m ⊨ ⌜X0 = X1⌝ ∗ ((X0 ↦ₛ x) ∗ (F ↦ₛ bs) ∗ F0) :=
      Satisfies.of_eq hb (by ac_rfl)
    obtain ⟨e, hb2⟩ := sat_pure_sep.mp hb'
    subst e
    refine ⟨true, x, bs, emp ∗ F0, Satisfies.of_eq hb2 (by rw [emp_sepConj]), rfl, hbl,
      fun _ => rfl, ?_, emp, rfl, fun m' y f h' => ?_⟩
    · intro m' b f hm hlb j hip i hi hix
      have r : Readable m' X0 b := readable_of_rw hm
      refine ⟨canRead_slice r _ _ (by omega), ?_⟩
      rw [L16_read r _ (by omega)]
      have e := congrArg (List.drop (16 * i - 16 * j)) (hip rfl)
      rw [List.drop_drop, List.drop_drop, show 16 * j + (16 * i - 16 * j) = 16 * i by omega] at e
      rw [e]
    · rw [emp_sepConj] at h'
      simp only [ioPost]
      exact h'
  | some ro =>
    simp only [ioPre] at hb
    refine ⟨false, o, bs, bytesIn ro X0 x ∗ F0, Satisfies.of_eq hb (by ac_rfl), hl, hbl,
      (fun h => absurd h (by decide)), ?_, bytesIn ro X0 x, rfl, fun m' y f h' => ?_⟩
    · intro m' b f hm _ j _ i _ hix
      have r : Readable m' X0 x := readable_of_bytesIn (ro := ro)
        (F := (X1 ↦ₛ b) ∗ (F ↦ₛ f) ∗ F0) (Satisfies.of_eq hm (by ac_rfl))
      exact ⟨canRead_slice r _ _ hix, L16_read r _ hix⟩
    · simp only [ioPost]
      exact Satisfies.of_eq h' (by ac_rfl)

set_option maxHeartbeats 4000000 in
theorem valid (pl : Placement) (ex : String → Option (State → State)) (hE : EnvOk pl ex) :
    ∀ (g : Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
        List (BitVec 8) × List (BitVec 8)) (R : SepProp) (s0 : State),
      s0.pc = pl.base + BitVec.ofNat 64 5248 → s0.status = .Running →
      (s0.mem ⊨ (ctr32Spec 192).pre g s0 ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ R) →
      (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
      Reach (P pl ex) s0 (Done pl (ctr32Spec 192) g R s0) := by
  intro g R s0 hpc hrun hpre hal hCL
  have hP := AesGcmCtFw.placeable hE
  obtain ⟨io, roK, roV, key, ks, x, o, ivb⟩ := g
  simp only [ctr32Spec] at hpre
  set X0 := s0.readReg64 .x0 with hX0
  set X1 := s0.readReg64 .x1 with hX1
  set X3 := s0.readReg64 .x3 with hX3
  set X4 := s0.readReg64 .x4 with hX4
  set D := opensslDebianAesGcmCtLib.dataInit pl with hD
  set F := s0.sp - 192#64 with hF
  have hF' : s0.sp - BitVec.ofNat 64 192 = F := rfl
  have hpre' : s0.mem ⊨ ⌜KeySchedOk key ks ∧ 1 ≤ (s0.readReg64 .x2).toNat ∧
      x.length = 16 * (s0.readReg64 .x2).toNat ∧ x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧
      ivb.length = 16⌝ ∗ (memRegion F 192 ∗ ioPre io X0 X1 x o ∗
        (bytesIn roK X3 ks ∗ bytesIn roV X4 ivb ∗ D ∗ R)) :=
    Satisfies.of_eq hpre (by simp only [stackFrame, hF']; ac_rfl)
  obtain ⟨⟨hks, hn1, hxl, hx36, hol, hivl⟩, hm⟩ := sat_pure_sep.mp hpre'
  obtain ⟨ip, buf, fr, G, hm0, hbl, hfl, hip, hin, G', hG, hpost⟩ := io_split hm hol
  have rk : ∀ (m : Memory) (b f : List (BitVec 8)), (m ⊨ (X1 ↦ₛ b) ∗ (F ↦ₛ f) ∗ G) →
      Readable m X3 ks := by
    intro m b f h
    rw [hG] at h
    exact readable_of_bytesIn (ro := roK)
      (F := (X1 ↦ₛ b) ∗ (F ↦ₛ f) ∗ G' ∗ bytesIn roV X4 ivb ∗ D ∗ R)
      (Satisfies.of_eq h (by ac_rfl))
  have rv : ∀ (m : Memory) (b f : List (BitVec 8)), (m ⊨ (X1 ↦ₛ b) ∗ (F ↦ₛ f) ∗ G) →
      Readable m X4 ivb := by
    intro m b f h
    rw [hG] at h
    exact readable_of_bytesIn (ro := roV)
      (F := (X1 ↦ₛ b) ∗ (F ↦ₛ f) ∗ G' ∗ bytesIn roK X3 ks ∗ D ∗ R)
      (Satisfies.of_eq h (by ac_rfl))
  have hiv : leBytes 16 (s0.mem.read128 X4) = ivb := by
    have r := rv _ _ _ hm0
    have := L16_read r 0 (by omega)
    rw [show X4 + BitVec.ofNat 64 0 = X4 from BitVec.add_zero _] at this
    rw [show leBytes 16 (s0.mem.read128 X4) = L16 (s0.mem.read128 X4) from rfl, this,
      List.drop_zero, List.take_of_length_le (by omega)]
  let c : Ctx := {
    pl := pl, ex := ex, s0 := s0, hP := hP, hrun := hrun, X0 := X0, X1 := X1, X3 := X3, F := F,
    key := key, ks := ks, x := x, ivb := ivb, iv := s0.mem.read128 X4,
    n := (s0.readReg64 .x2).toNat, ip := ip, G := G, hks := hks, hx := hxl, hn := hx36,
    hiv := hiv, hivl := hivl,
    hin := fun m b f h hb j hj i hi hin' =>
      hin m b f h (by omega) j hj i hi (by omega),
    hkey := rk, hk0 := rk _ _ _ hm0 }
  have cm : c.Mem s0.mem 0 fr :=
    ⟨buf, by show buf.length = 16 * c.n; rw [hbl]; exact hxl, by simp [out],
      fun h => by rw [hip h], hm0⟩
  have E : AtExit c (Done pl (ctr32Spec 192) (io, roK, roV, key, ks, x, o, ivb) R s0) := by
    refine exit_ok c rfl ?_ pl (ctr32Spec 192) _ R fun m f sf hm hf => ?_
    · show (F &&& 0b1111#64) = 0#64
      rw [al16_iff] at hal ⊢
      rw [hF, BitVec.toNat_sub, show (192#64).toNat = 192 from rfl]
      have := s0.sp.isLt; omega
    obtain ⟨b, hb, ht, _, hs⟩ := hm
    have eb : b = out key (blockOfBytes ivb) x (x.length / 16) := by
      rw [show x.length / 16 = c.n by
        have h : x.length = 16 * c.n := hxl
        omega]
      rw [List.take_of_length_le (by omega)] at ht
      exact ht
    have ylen : (out key (blockOfBytes ivb) x (x.length / 16)).length = x.length := by
      rw [← eb, hb]
      exact hxl.symm
    have p := hpost _ _ _ hs
    rw [eb] at p
    have p' : m ⊨ (F ↦ₛ f) ∗ (ioPost io X0 X1 x (out key (blockOfBytes ivb) x (x.length / 16)) ∗
        bytesIn roK X3 ks ∗ bytesIn roV X4 ivb ∗ D ∗ R) := Satisfies.of_eq p (by ac_rfl)
    have fl := sat_sep_mono p' (bytes_entails_memRegion F f)
    rw [hf] at fl
    simp only [ctr32Spec]
    rw [sepExists_sepConj]
    refine sat_sepExists.mpr ⟨out key (blockOfBytes ivb) x (x.length / 16), ?_⟩
    have g2 := (sat_pure_sep (φ := (out key (blockOfBytes ivb) x (x.length / 16)).length = x.length)
      (m := m)).mpr ⟨ylen, fl⟩
    exact Satisfies.of_eq g2 (by
      simp only [stackFrame, hF', ← hX0, ← hX1, ← hX3, ← hX4, ← hD, sepConj_assoc]
      ac_rfl)
  have gp : ∀ i : BitVec 5, i ≠ 31#5 → s0.regs.regs i = s0.readReg64 (.gpr i) :=
    fun i h => (readGpr_eq s0 i h).symm
  exact run c X4 rv rfl fr hfl cm hn1 hpc (gp 0#5 (by decide)) (gp 1#5 (by decide))
    (by
      rw [gp 2#5 (by decide)]; show _ = BitVec.ofNat 64 (s0.readReg64 .x2).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (gp 3#5 (by decide))
    (gp 4#5 (by decide)) rfl hal hCL _ E

end AesGcmCtAes.Ctr32U12
end

section
/-! # The walk of one run, as an induction principle -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost)
open AesGcmCtAes.Ctr (KeySchedOk ctr32Spec keySched_of)

/-- What one run gives back at its return. -/
def Out1 (pl : Placement) (g : Ctr32Ghost) (c : State) (F : SepProp) (f : State) : Prop :=
  Returned c f ∧ CallingConventionPreserved c f ∧ ctr32Ret 192 pl g c F f

theorem one {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    (c : State) (g : Ctr32Ghost) (F : SepProp)
    (hpc : c.pc = pl.base + BitVec.ofNat 64 5248)
    (hrun : c.status = .Running) (hal : (c.sp &&& 0b1111#64) = 0#64)
    (hc : (P pl ex).CodeLoaded c.mem)
    (hm : c.mem ⊨ ctr32Pre 192 pl g c ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) :
    Run (P pl ex) (Out1 pl g c F) c := by
  obtain ⟨io, roK, roV, ks, x, o, ivb⟩ := g
  have pre : c.mem ⊨ (ctr32Spec 192).pre (io, roK, roV, ks, ks, x, o, ivb) c ∗
      opensslDebianAesGcmCtLib.dataInit pl ∗ F := by
    have hm' : c.mem ⊨ ⌜KsOk ks ∧ 1 ≤ (c.readReg64 .x2).toNat ∧
          x.length = 16 * (c.readReg64 .x2).toNat ∧ x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧
          ivb.length = 16⌝ ∗
        (ioPre io (c.readReg64 .x0) (c.readReg64 .x1) x o ∗ bytesIn roK (c.readReg64 .x3) ks ∗
          bytesIn roV (c.readReg64 .x4) ivb ∗ stackFrame c 192 ∗
          opensslDebianAesGcmCtLib.dataInit pl ∗ F) :=
      Satisfies.of_eq hm (by simp only [ctr32Pre, sepConj_assoc])
    obtain ⟨⟨h1, h2⟩, hm2⟩ := sat_pure_sep.mp hm'
    have g2 := (sat_pure_sep (φ := KeySchedOk ks ks ∧ 1 ≤ (c.readReg64 .x2).toNat ∧
      x.length = 16 * (c.readReg64 .x2).toNat ∧ x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧
      ivb.length = 16) (m := c.mem)).mpr ⟨⟨keySched_of h1, h2⟩, hm2⟩
    exact Satisfies.of_eq g2 (by simp only [ctr32Spec, sepConj_assoc])
  refine Run.mono_running (valid pl ex hE _ F c hpc hrun pre hal hc) (fun f h _ => ⟨h.1, h.2.1, ?_⟩)
  have p := h.2.2
  have p' : f.mem ⊨ (∃∗ y : List (BitVec 8), ⌜y.length = x.length⌝ ∗
        ioPost io (c.readReg64 .x0) (c.readReg64 .x1) x y ∗
        bytesIn roK (c.readReg64 .x3) ks ∗ bytesIn roV (c.readReg64 .x4) ivb ∗ stackFrame c 192) ∗
      (opensslDebianAesGcmCtLib.dataInit pl ∗ F) :=
    Satisfies.of_eq p (by simp only [ctr32Spec])
  rw [sepExists_sepConj] at p'
  obtain ⟨y, q⟩ := sat_sepExists.mp p'
  rw [sepConj_assoc] at q
  obtain ⟨hy, q2⟩ := sat_pure_sep.mp q
  exact ⟨y, hy, q2⟩

theorem walkR (pl : Placement)
    (ex : String → Option (State → State)) (hE : EnvOk pl ex) (g : Ctr32Ghost) (F : SepProp)
    (c : State)
    (hpc : c.pc = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")
    (hrun : c.status = .Running) (hal : (c.sp &&& 0b1111#64) = 0#64)
    (hcode : (lib.program pl ex).CodeLoaded c.mem)
    (hm : c.mem ⊨ ctr32Pre 192 pl g c ∗ lib.dataInit pl ∗ F)
    (R : State → Prop)
    (hret : ∀ (s : State) (r : Reg), s.status = .Running →
      (lib.program pl ex).fetchMem s.mem s.pc = some (.ret r) →
      Returned c ((lib.program pl ex).evalInst (.ret r) s) →
      CallingConventionPreserved c ((lib.program pl ex).evalInst (.ret r) s) →
      ctr32Ret 192 pl g c F ((lib.program pl ex).evalInst (.ret r) s) → R s)
    (hstep : ∀ (s : State) (i : Instr), s.status = .Running →
      (lib.program pl ex).fetchMem s.mem s.pc = some i → (∀ r : Reg, i ≠ .ret r) →
      R ((lib.program pl ex).evalInst i s) → R s) :
    R c := by
  have fa : opensslDebianAesGcmCtLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" =
      pl.base + BitVec.ofNat 64 5248 :=
    fnAddr_of (by unfold opensslDebianAesGcmCtText; decide +kernel)
  have h : Run (P pl ex) (Out1 pl g c F) c := one hE c g F (hpc.trans fa) hrun hal hcode hm
  clear hpc hrun hal hcode hm
  have go : ∀ s, Run (P pl ex) (Out1 pl g c F) s → R s := by
    intro s h
    induction h with
    | ret h1 h2 q => exact hret _ _ h1 h2 q.1 q.2.1 q.2.2
    | step h1 h2 n _ ih =>
      refine hstep _ _ h1 h2 (fun r e => ?_) ih
      subst e
      exact Bool.noConfusion n
  exact go c h

end AesGcmCtAes.Ctr32U12
end

open AesGcmDebianCt Arm64 Arm64.Obj in
theorem solution (pl : Placement)
    (ex : String → Option (State → State)) (hE : EnvOk pl ex) (g : Ctr32Ghost) (F : SepProp)
    (c : State)
    (hpc : c.pc = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")
    (hrun : c.status = .Running) (hal : (c.sp &&& 0b1111#64) = 0#64)
    (hcode : (lib.program pl ex).CodeLoaded c.mem)
    (hm : c.mem ⊨ ctr32Pre 192 pl g c ∗ lib.dataInit pl ∗ F)
    (R : State → Prop)
    (hret : ∀ (s : State) (r : Reg), s.status = .Running →
      (lib.program pl ex).fetchMem s.mem s.pc = some (.ret r) →
      Returned c ((lib.program pl ex).evalInst (.ret r) s) →
      CallingConventionPreserved c ((lib.program pl ex).evalInst (.ret r) s) →
      ctr32Ret 192 pl g c F ((lib.program pl ex).evalInst (.ret r) s) → R s)
    (hstep : ∀ (s : State) (i : Instr), s.status = .Running →
      (lib.program pl ex).fetchMem s.mem s.pc = some i → (∀ r : Reg, i ≠ .ret r) →
      R ((lib.program pl ex).evalInst i s) → R s) :
    R c :=
  AesGcmCtAes.Ctr32U12.walkR pl ex hE g F c hpc hrun hal hcode hm R hret hstep
